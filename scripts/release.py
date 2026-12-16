#!/usr/bin/env python3
"""Create and test a private source archive from a clean Git commit."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / 'dist'
PYTHON = [sys.executable, '-B']


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT).decode().strip()


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def check_docs(home):
    # The third-party notices preserve the original upstream layout.
    for rel in ['README.md', 'REVIEW.md', 'VERIFYING.md', 'THIRD-PARTY-NOTICES.md',
                'paper/README.md', 'paper/REVIEW.md',
                'proof/README.md', 'proof/finite/README.md']:
        doc = home / rel
        for link in re.findall(r'\]\(([^)]+)\)', doc.read_text()):
            if '://' in link or link.startswith('#'):
                continue
            dst = (doc.parent / link.split('#')[0]).resolve()
            require(dst.is_relative_to(home) and dst.exists(), f'Broken local link in {rel}: {link}')
    pdf = (home / 'paper/main.pdf').read_bytes()
    require(pdf.startswith(b'%PDF-') and pdf.rstrip().endswith(b'%%EOF'), 'Invalid PDF envelope')
    require((home / 'paper/main.typ').stat().st_size > 0, 'Empty manuscript source')


def verify(home, args):
    check_docs(home)
    subprocess.run(PYTHON + ["scripts/check_paper.py"], check=True, cwd=home)
    subprocess.run(PYTHON + ["paper/check_projection.py"], check=True, cwd=home)
    subprocess.run(PYTHON + ["paper/structural/check.py"], check=True, cwd=home)
    subprocess.run(PYTHON + ["ci/lean_ci.py", "plan"], check=True, cwd=home)
    proof = home / 'proof'
    inventory = {line.split('  ', 1)[1] for line in (proof / 'SHA256SUMS').read_text().splitlines()}
    actual = {f.relative_to(proof).as_posix() for f in proof.rglob('*') if f.is_file()}
    require(inventory | {'SHA256SUMS'} == actual, 'Proof manifest and archive differ')
    cmd = PYTHON + ['verify.py', '--check']
    if args.require_fresh_record:
        cmd.append('--require-fresh-record')
    subprocess.run(cmd, check=True, cwd=proof)
    subprocess.run(PYTHON + ['tests/test_verifier.py'], check=True, cwd=proof)
    print('Recounting the six cases from the extracted archive.', flush=True)
    result = subprocess.run(PYTHON + ['finite/recount.py'], cwd=proof,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode or result.stdout != (proof / 'finite/results.txt').read_bytes():
        sys.stderr.buffer.write(result.stdout)
        raise SystemExit('Recount failed or diverged from finite/results.txt')
    print('Arithmetic matched the entire recorded recount.', flush=True)
    if args.mathlib:
        cmd = PYTHON + ['verify.py', '--build', '--mathlib', str(args.mathlib.resolve()),
                        '--jobs', str(args.jobs)]
        if args.work:
            cmd.extend(['--work', str(args.work.resolve())])
        if args.resume:
            cmd.append('--resume')
        if args.fresh:
            cmd.append('--fresh')
        subprocess.run(cmd, check=True, cwd=proof)
    else:
        print('Lean was not run by this invocation. Supply --mathlib to include the build.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mathlib', type=Path, help='also build against this pinned Mathlib checkout')
    parser.add_argument('--work', type=Path, help='preserve the Lean build here')
    parser.add_argument('--jobs', default=2, type=int)
    parser.add_argument('--resume', action='store_true', help='reuse a trusted local --work directory')
    parser.add_argument('--fresh', action='store_true', help='also replay the entire closure from scratch')
    parser.add_argument('--require-fresh-record', action='store_true',
                        help='require an existing full replay record in the distributed evidence')
    args = parser.parse_args()
    require(args.mathlib or not (args.work or args.resume or args.fresh),
            'Supply --mathlib to run Lean.')
    require(not args.resume or args.work, 'Use --resume with --work.')
    require(not git('status', '--porcelain'), 'Commit or set aside local edits before packaging.')
    sha = git('rev-parse', 'HEAD')
    name = 'erdos-1020-eight-sets-' + sha[:12]
    DIST.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=DIST, prefix='review-') as t:
        temp = Path(t).resolve()
        archive = temp / (name + '.zip')
        env = dict(os.environ, TZ='UTC')
        subprocess.run(['git', 'archive', '--format=zip', '--prefix=' + name + '/',
                        '--output=' + str(archive), sha], cwd=ROOT, env=env, check=True)
        with zipfile.ZipFile(archive) as z:
            require(z.comment.decode() == sha, 'Unexpected source commit in archive')
            for info in z.infolist():
                path = Path(info.filename)
                require(path.parts and path.parts[0] == name and '..' not in path.parts,
                        f'Invalid path {path}')
                require(not {'.work', '.git', '.lake', '.verify', '__pycache__', '.venv'} & set(path.parts)
                        and not path.name.endswith(('.olean', '.ilean', '.pyc'))
                        and (info.external_attr >> 16) & 0o170000 != 0o120000,
                        f'Unexpected archive member {path}')
            z.extractall(temp)
        verify(temp / name, args)
        digest = hashlib.sha256(archive.read_bytes()).hexdigest()
        checksum = archive.with_suffix('.zip.sha256')
        checksum.write_text(f'{digest}  {archive.name}\n')
        archive.replace(DIST / archive.name)
        checksum.replace(DIST / checksum.name)
        print(f'Archive {DIST / archive.name}\nGit {sha}\nSHA-256 {digest}')


if __name__ == '__main__':
    os.umask(0o077)
    main()
