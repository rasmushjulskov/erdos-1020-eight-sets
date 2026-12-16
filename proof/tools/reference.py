"""Compare, without importing, the exact definitions and formula at the reference revision."""

from pathlib import Path
import hashlib
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
revision = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"


def load(rel, sha):
    if len(sys.argv) > 1:
        path = Path(sys.argv[1]) / rel
        if not path.is_file():
            path = Path(sys.argv[1]) / Path(rel).name
        data = path.read_bytes()
    else:
        import urllib.request

        data = urllib.request.urlopen(
            "https://raw.githubusercontent.com/google-deepmind/formal-conjectures/"
            + revision
            + "/"
            + rel,
            timeout=60,
        ).read()
    assert hashlib.sha256(data).hexdigest() == sha
    return data.decode()


f = load(
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean",
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
)
s = load(
    "FormalConjectures/ErdosProblems/1020.lean",
    "477ea4a01b6644e5927875c802603c8d18bbb6b0571790a03b8e3f3d0ef32957",
)


def term(text, start):
    return start + text.split("\n" + start, 1)[1].split("\n\n", 1)[0]


assert "variable {V : Type*} [DecidableEq V]" in f
assert (
    "f n r k = max ((r * k - 1).choose r)\n      (n.choose r - (n - k + 1).choose r)"
    in s
)
text = (
    s.split("\nmodule\n")[0]
    + f"""
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.EquivFin

/-! Three definitions excerpted from Formal Conjectures at
{revision}. Imports and namespace
wrappers adapted for standalone checking. No conjecture is imported. -/
namespace Finset
variable {{V : Type*}} [DecidableEq V]
{term(f, "def HasHypergraphMatching ")}
end Finset

namespace Hypergraph
open scoped Classical in
{term(f, "noncomputable def extremalNumber ")}
end Hypergraph

namespace Erdos1020
{term(s, "noncomputable def f ")}
end Erdos1020
"""
)
src = Path(__file__).resolve().parents[1] / "src"
assert (src / "FCDefinitions.lean").read_text() == text
assert (
    "f n 8 4 = max ((8 * 4 - 1 : ℕ).choose 8) (n.choose 8 - (n - 4 + 1).choose 8)"
    in (src / "EightSolution.lean").read_text()
)
print(
    "Matched the three definitions and the formula for r = 8, k = 4 at revision",
    revision,
)
