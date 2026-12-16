#!/usr/bin/env python3
"""Regenerate proof/SHA256SUMS from the Git index. Stage intentional changes first."""
from pathlib import Path
import hashlib
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PROOF = ROOT / 'proof'


def main():
    subprocess.run(['git', 'diff', '--quiet', '--', 'proof', ':(exclude)proof/SHA256SUMS'],
                   cwd=ROOT, check=True)
    names = subprocess.check_output(['git', 'ls-files', '-z', '--', 'proof'], cwd=ROOT)
    rows = []
    for name in sorted(p.decode() for p in names.split(b'\0') if p):
        path = ROOT / name
        rel = path.relative_to(PROOF).as_posix()
        if rel == 'SHA256SUMS':
            continue
        if not path.is_file() or path.is_symlink() or '\n' in name:
            raise SystemExit(f'Expected a regular release file at {name}')
        rows.append(f'{hashlib.sha256(path.read_bytes()).hexdigest()}  {rel}\n')
    if not rows:
        raise SystemExit('Empty proof inventory')
    (PROOF / 'SHA256SUMS').write_text(''.join(rows))
    print(f'Wrote {len(rows)} checksums to proof/SHA256SUMS.')


if __name__ == '__main__':
    main()
