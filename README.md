# Erdős problem 635(i): an exact reformulation as a signed floor expansion (partial result)

For `t ≥ 1` let `M(t,N)` be the largest size of a set `A ⊆ {1,…,N}` in which no two elements
`a < b` with `b − a ≥ t` have `(b − a) | b`. Erdős problem 635(i) asks how large `M(t,N)` is.

**Status: partial result. This repository does not solve the problem and gives no closed form.**

## What is proved

A Lean 4 file, `Erdos635.lean`, proves the statement of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/635.lean`) exactly as it is stated there,

```lean
theorem erdos_635.parts.i : (fun (t : ℕ+) (N : ℕ) ↦ maxCard t N) = erdos_635.parts.i.answer
```

with

    answer t N = N + Σ_{b=2}^{N} Σ_{a=1}^{⌊b/2⌋} c(a,b) · (⌊N/b⌋ − ⌊(t−1)/a⌋)₊

where the integers `c(a,b)` do not depend on `t` or `N`. No `sorry`, no `native_decide`; the
axioms are `propext`, `Classical.choice`, `Quot.sound`.

Read this before drawing conclusions:

* `c(a,b)` is computed by a branching recursion that is an exact algorithm for the same
  optimisation (the Lean file proves that the recursion computes increments of independence
  numbers). Evaluating it takes exponential time. It is not a closed form.
* The shape of the formula carries no information: every function with the same boundary values
  has such an expansion, with a unique coefficient array. The Lean file proves that `c` is that
  canonical array of `maxCard` (`c_eq_maxCard`).
* The Formal Conjectures statement can also be closed by a trivial `answer` (the exhaustive
  search itself), so a proof of it is not, by itself, evidence of a solution.
* What is specific here: the recursion is compatible with dilations (`sub_dil`), which is why one
  array serves every `(t,N)`; the closed form of J. Soriano for `N < 6t` is exactly the 11
  coefficients with `b/a < 6`; some structural properties and tables; one conjecture.

`PROOF.md` has the statement, the proof, the properties, the tables, the exact scope of every
claim (tagged Lean / paper / numerical / cited), the relation to prior work and the references.

## Files

| file | content |
|---|---|
| `Erdos635.lean` | the Lean proof (single file) |
| `lean_output.txt` | output of compiling it: `#print axioms` and the `#eval` tables |
| `PROOF.md` | the mathematics, the tables, the limitations, the references |
| `verify_all.py`, `verify_all.log` | main numerical verification |
| `check_brute.py`, `check_brute_24.log` | exhaustive search over all subsets, literal trees |
| `mis.py`, `mis_selftest.log` | exact independent-set solver used by the other scripts |
| `jbits.py`, `jbits_256.log`, `ctable_256.txt` | exact `M(t,N)` for all `t`, `N ≤ 256`; coefficient table |
| `cone.py`, `cone_*.log` | coefficient tables in cones `b/a < K` |
| `cone_checks.py`, `cone_checks.log` | checks and derived numbers for the cone tables |
| `scan8.py`, `scan8_*.log` | search for exceptions to Conjecture A of `PROOF.md` |
| `reproduce.sh` | regenerates every log |

## How to compile the Lean file

It needs Lean 4.36.0 and Mathlib. The simplest way is a checkout of Formal Conjectures (tested
at commit `39b095d9`) with its dependencies built:

    cd <checkout of formal-conjectures>
    lake env lean <this repository>/Erdos635.lean

It takes about 40 seconds and prints the content of `lean_output.txt`, with no error or warning.

To paste the proof into Formal Conjectures' own `635.lean`: delete the block between `BEGIN COPY`
and `END COPY` (the two definitions already exist there) and the final section "Replay", and put
the rest in place of the two `sorry`s of `erdos_635.parts.i.answer` and `erdos_635.parts.i`. No
other name clashes. This was tested: the resulting file compiles, and the only warnings are the
two `sorry`s that Formal Conjectures has in other statements.

## How to rerun the numerical checks

Python 3.10 or later, standard library only, from the repository root:

    python3 verify_all.py quick      # 10 seconds
    python3 verify_all.py            # 1 minute, about 1.7 GB of memory
    sh reproduce.sh                  # every log: about 15 minutes with 4 processes

Every script states its range in its output and stops on the first mismatch.

## Author, license, disclosure

Author: Víctor Uceda Uceda (victoruceda2@gmail.com).

Produced with AI assistance (Claude and GPT models) under the direction of Víctor Uceda Uceda; the Lean proof is machine-checked.

License: MIT (see `LICENSE`). The definitions `IsAdmissible` and `maxCard` and the proof of the
case `t = 1` (`maxCard_one`) in `Erdos635.lean` are taken from Formal Conjectures, © 2026 The
Formal Conjectures Authors, [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0).

No priority claim is made; see `PROOF.md`, Section 9, for prior work and for the searches made.
