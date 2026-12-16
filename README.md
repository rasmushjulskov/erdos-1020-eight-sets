# Eight-sets without four pairwise disjoint members

**Private research draft · Erdős matching conjecture, r = 8 and k = 4**

[Read the paper](paper/main.pdf) · [Lean statements](proof/src/ExactStatement.lean) · [Verification guide](proof/README.md) · [Release checks](REVIEW.md)

Let a family consist of distinct eight-element subsets of an n-element set. Suppose it contains no four pairwise disjoint members. The table gives its largest possible size and every family attaining that size. Here C(n,r) is the binomial coefficient.

| Points | Maximum | All maximizing families |
| --- | --- | --- |
| n ≤ 31 | C(n,8) | All eight-sets |
| n = 32 | C(31,8) | All eight-sets avoiding one fixed point |
| n ≥ 33 | C(n,8) − C(n−3,8) | All eight-sets meeting a fixed triple |

At **33 points** the maximum is **8,031,231**. If no triple meets every member, the family has at most **8,030,757** members. The proof gives a gap of at least 474 in that case. It does not assert that 474 is the exact gap.

At **36 points and above**, the exact maximum under the additional restriction that no triple meets every member is C(n,8) − C(n−3,8) + 1 − C(n−11,7). The [formal classification](proof/src/ExactStatement.lean) also describes the maximizing families under this restriction.

## Check the result

On a POSIX host with Python 3.10 or later, run these commands from the repository root.

```sh
python3 -B proof/verify.py --check
python3 -B proof/tests/test_verifier.py
python3 -B scripts/check_paper.py
```

These commands check sources, recorded evidence, the verifier and numerical tables in the manuscript. To recompute the finite bounds separately, run `python3 -B proof/finite/recount.py` with a C++17 compiler installed. To compile and replay the mathematical proof, follow the [Lean instructions](proof/README.md#rebuild-the-proof).

## Scope and credit

This paper covers the eight-set case of [Erdős problem 1020](https://www.erdosproblems.com/1020). The complete import graph includes supporting results at other set sizes. The general conjecture remains outside the scope of this release.

The proof uses [Javi López’s work](https://github.com/Javilop/erdos-1020-six-sets/tree/cecc1105fd6f865d55176f30244e2793e35e76ed) for six- and seven-sets. The [two rank bounds](proof/src/CertifiedRanks.lean) are proved in this source tree. [The concluding theorem](proof/src/EightSolution.lean) applies them and uses the [Formal Conjectures convention](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/1020.lean). See [provenance and licenses](proof/README.md#sources-and-licenses).

OpenAI Codex was used for proof development, computations, formalization, testing and manuscript preparation. This is a local review copy. No priority claim, external peer review or permission to publish is implied.
