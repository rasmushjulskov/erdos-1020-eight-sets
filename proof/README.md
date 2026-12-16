# Verifying the eight-set proof

Run the commands below from the `proof` directory. The scripts use Python 3.10 or later on a POSIX host. No compiled Lean objects are distributed.

## Read the statement first

[ExactStatement.lean](src/ExactStatement.lean) expresses the problem in terms of finite sets on `Fin n`. A four-member subfamily with pairwise disjoint members is forbidden. The `IsGreatest` conclusion combines an upper bound and a construction attaining it.

| Question | Lean declaration in `EightFiniteSets` |
| --- | --- |
| How large can the family be? | `maximum` |
| Which families attain the maximum? | `equality` |
| What if at least 8,030,758 members lie on 33 points? | `unique_triple_33` |
| How many labelled families occur near the maximum? | `counts` |
| What if no triple covers the family and n ≥ 36? | `restricted` and `restricted_equality` |

For the reference formulation see [EightSolution.lean](src/EightSolution.lean). Its `erdos_1020_8_4` starts at n = 31. The finite-set statement also covers smaller populations, including n < 8. Intermediate lemmas take rank hypotheses. [CertifiedSix](src/CertifiedSix.lean), [CertifiedSeven](src/CertifiedSeven.lean) and [CertifiedRanks](src/CertifiedRanks.lean) supply the proofs.

## Inspect the records offline

```sh
python3 -B verify.py --sources
python3 -B verify.py --check
python3 -B tests/test_verifier.py
```

The first command checks source hashes, imports and dependency closure. The second also checks [the manifest](SHA256SUMS), [module records](evidence/results.json) and [logs](evidence/logs.zip), including the exact dependency object hashes, compiler output and individual replay receipts. The last command tests the verifier, including rejection of altered inputs and unexpected axioms.

The [final transcript](evidence/ExactStatement.txt), [rank transcript](evidence/CertifiedRanks.txt) and [declaration audit](evidence/declarations.txt) are readable separately. The audit checks axiom summaries throughout the compiled development and traverses the proof terms from the final module. It permits only `propext`, `Classical.choice` and `Quot.sound`. The original [Celdas](src/Celdas.lean) has a deprecation warning about the name `if_true`.

An individual replay checks a module against its imported environment. A fresh replay checks the root together with its imports from an empty Lean environment. Both use the same kernel. The offline check reports whether the latter record is present. Use `python3 -B verify.py --check --require-fresh-record` to fail if the archive lacks it. Reading logs and comparing hashes do not execute Lean.

## Rebuild the proof

Install Lean 4.34.1 including Lake and leanchecker. The supplied [toolchain file](lean-toolchain) selects that version with Elan. The Lean commit is `5045d0056413266e57c625dcd7c365b10e377c52`. Fetch the pinned Mathlib revision and its compiled dependencies in a new directory outside the repository.

```sh
lean --version
proof_root="$PWD"
mathlib="$PWD/../../emc-mathlib4"
git clone --filter=blob:none https://github.com/leanprover-community/mathlib4.git "$mathlib"
git -C "$mathlib" checkout --detach d13f23b723b8a846827a245b89c10fc7d3f11612
(
  cd "$mathlib" || exit 1
  xargs lake exe cache get < "$proof_root/MathlibModules.txt"
)
```

The driver checks the compiler version, the Mathlib revision, tracked changes and the 23 directly imported Mathlib modules. It clears inherited Lean paths. It relies on the selected Lean installation and Mathlib cache.

A short installation test exercises one module and its Mathlib imports.

```sh
python3 -B verify.py --build --mathlib "$mathlib" --target FCDefinitions --work .verify/smoke
```

The following command starts a full source build in an unused directory, replays every module individually, runs the declaration audit and [five standalone claim tests](tests/Claims.lean), and requests the additional full replay from an empty environment. Allow many hours and several gigabytes of storage beyond Lean and Mathlib. Set `--jobs 1` for lower peak memory.

```sh
python3 -B verify.py --build --mathlib "$mathlib" --work .verify/full --jobs 2 --fresh
```

To resume, repeat the same command with `--resume`. Reuse only your own trusted build directory. The verifier checks the source, compiler, Mathlib commit, local dependency hashes, logs and compiled objects before resuming. It reruns the declaration audit, claim tests and requested fresh replay.

## Recount the six cases

```sh
python3 -B finite/recount.py
```

The [arithmetic check](finite/README.md) needs Python and a C++17 compiler. It shares the coefficient lists with the Lean argument and recomputes the counts and signed sums in a temporary directory. This check takes the lower-rank bounds as inputs. The Lean proof establishes them separately.

## Sources and licenses

[MODULES.json](MODULES.json) records source hashes, origins and imports. The graph contains 1,058 eight-set modules, 153 modules combining the results and 895 modules drawn from [Javi López’s repository](https://github.com/Javilop/erdos-1020-six-sets/tree/cecc1105fd6f865d55176f30244e2793e35e76ed). Of the latter, 18 use revised names for four conditional lemmas for compatibility with Lean 4.34.1. The check below reconstructs the port from a checkout at `cecc1105fd6f865d55176f30244e2793e35e76ed`.

```sh
python3 -B verify.py --sources --upstream /path/to/erdos-1020-six-sets
```

The [Formal Conjectures excerpt](src/FCDefinitions.lean) includes three definitions only. The optional [source comparison](tools/reference.py) checks their hashes and the proposed formula against revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. With no argument it fetches two public source files. A local checkout also works.

```sh
python3 -B tools/reference.py /path/to/formal-conjectures
```

The [original notices](licenses/THIRD-PARTY-NOTICES.md) refer to upstream paths. They include credit for Daniel-Antoniu Bence-Muk’s compression work. The [MIT license](licenses/LICENSE), [CC BY 4.0 notice](licenses/LICENSE-DATA), [compression license](licenses/formal/LICENCIA-Bence-Muk.txt) and [Formal Conjectures license](licenses/formal/LICENCIA-Formal-Conjectures.txt) apply to the respective third-party materials. Original software and Lean proofs in this repository are licensed under [MIT](../LICENSE) and original manuscripts and certificate data under [CC BY 4.0](../LICENSE-DATA); see [THIRD-PARTY-NOTICES.md](../THIRD-PARTY-NOTICES.md).
