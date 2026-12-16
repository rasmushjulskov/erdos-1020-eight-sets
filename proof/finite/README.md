# Independent arithmetic check at 33 points

From the top of the package, run the following command with Python 3.10 or later and a C++17 compiler supporting the Clang or GCC bit operations. The default compiler is `c++`. To select one, set `CXX` to the path of a compiler executable.

```sh
python3 -B finite/recount.py
```

This optional check reads only the six raw coefficient lists and the small table of local distributions. It needs no Lean installation, network access or numerical optimizer. It writes the binary and intermediate tables into a temporary directory. The checked output is in [results.txt](results.txt).

The [proof guide](../guide/Proof.pdf) explains why the rows of these lists give valid inequalities. The recount assumes the stated lower-rank bounds. The formal proof in the parent directory supplies those bounds and verifies the argument applying them.

## What gets counted

1. [profiles.py](profiles.py) enumerates 18,729 profiles and indexes the distinct lifts and restricted queries used in the six lists. Point labels here run from 1 to 33. Profile indices start at zero.
2. [recount.cpp](recount.cpp) enumerates every eight-set on 33 points to count its profile and the forced regions. For every distinct lift it walks through the actual input sets and counts the output profiles. It checks both orders of the scheduled deletions. The 1,012 lifts use 515,459,440 inputs in total.
3. [sums.py](sums.py) checks the finite couplings and the shadow inequalities, including all 3,800 ideals and 3,800 filters in the 23 small spaces. It recomputes the signed coefficient balances for all 512,826 rows. All rounding uses integers and exact fractions.

| Branch | Upper bound on members | Deficit from 8,031,231 |
| --- | ---: | ---: |
| P present, low | 8,021,356 | 9,875 |
| P present, high | 8,019,394 | 11,837 |
| P absent, Q present, low | 8,030,757 | 474 |
| P absent, Q present, high | 8,018,766 | 12,465 |
| P and Q absent, low | 8,028,320 | 2,911 |
| P and Q absent, high | 8,029,762 | 1,469 |

The calculation concerns shifted families with an exterior member. The formal proof transfers the resulting bound back to families with no covering triple. This second implementation checks the finite arithmetic only. It shares the coefficient lists with the Lean argument and supplies no inputs to Lean.
