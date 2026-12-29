# Erdős 635(i): an exact reformulation as a signed floor expansion with canonical coefficients (partial result)

## Status

**This is a partial result. It is not a closed form and it does not solve Erdős 635(i).**

* What is proved is an exact, machine-checked *reformulation* of the extremal function `M(t,N)`,
  with some structural properties of the coefficients that appear in it.
* The coefficients are computed by a branching recursion which is an exact algorithm for the same
  optimisation (it computes increments of independence numbers, Step 2). Evaluating it takes
  exponential time; standard exact solvers reach much further (Section 10).
* The shape of the formula carries no information: every function with the same boundary values
  has such an expansion, with a unique coefficient array (Remark 1).
* No new value of `M`, no new bound, no new asymptotic and no new closed form is obtained.
* The Lean file proves the Formal Conjectures statement `erdos_635.parts.i` exactly as stated. That
  is not evidence of a solution: the statement has the form `(fun t N ↦ maxCard t N) = answer`
  and can also be closed by taking `answer` to be the exhaustive search itself. Formal Conjectures
  says so (`CONTRIBUTING.md`, "Problems that require answers"; `AGENTS.md`: "A tautological value
  is not a mathematical solution").

Tags used below. **[Lean]**: proved in `Erdos635.lean` (Lean 4.36.0 + Mathlib, no `sorry`, no
`native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`). **[paper]**: proved in this
note, not formalised. **[numerical]**: a computation, in the stated range only. **[cited]**: a
result of others, used as stated by its authors (references at the end).

## 1. Statement

For integers `t ≥ 1`, `N ≥ 0` let `M(t,N)` be the largest size of a set `A ⊆ {1,…,N}` such that
no `a < b` in `A` have `b − a ≥ t` and `(b − a) | b`. This is `maxCard t N` of Formal
Conjectures [FC]. Since `(b−a) | b` iff `(b−a) | a`, the forbidden pairs are exactly
`{kd, (k+1)d}` with `k ≥ 1`, `d ≥ t`; `d` is the *length* of the pair. So `M(t,N)` is the
independence number of the graph `G_t(N)` of forbidden pairs on `{1,…,N}`.

**Theorem 1 [Lean: `erdos_635.parts.i`, `exact_formula`, for `c` defined by the recursion of
Section 2.1; that this recursion counts the subtrees of Section 2.2 is Lemma 2, paper].** There
is an array of integers `c(a,b)`, `b ≥ 2`, `1 ≤ a ≤ b/2`, defined in Section 2 without reference
to `t` or `N`, by a branching recursion that computes increments of independence numbers
(Step 2), such that for all `t ≥ 1`, `N ≥ 0`

    M(t,N) = N + Σ_{b=2}^{N} Σ_{a=1}^{⌊b/2⌋} c(a,b) · ( ⌊N/b⌋ − ⌊(t−1)/a⌋ )₊ ,        (x)₊ = max(x,0).

The factor `(⌊N/b⌋ − ⌊(t−1)/a⌋)₊` is the number of integers `q ≥ 1` with `qb ≤ N` and `qa ≥ t`.
It vanishes unless `b/a ≤ N/t`. It is the count `C(a,b)` of integers in `[t/a, N/b]` in which
Soriano [S1] and Ibáñez Sánchez [I1] write their formulas; the shape of Theorem 1 is theirs.

**Remark 1 (the expansion is free) [paper].** Let `F(t,N)` be *any* integer function with
`F(t,0) = 0` and `F(t,N) − F(t,N−1) = 1` whenever `2t > N`. Put
`D_F(a,b) = [F(a,b) − F(a,b−1)] − [F(a+1,b) − F(a+1,b−1)]` and
`c_F(a,b) = Σ_{g | gcd(a,b)} μ(g) · D_F(a/g, b/g)`. Then `c_F(a,b) = 0` unless `a ≤ b/2`, and
`F(t,N) = N + Σ_{b ≤ N} Σ_{a ≤ b/2} c_F(a,b)(⌊N/b⌋ − ⌊(t−1)/a⌋)₊` for all `t, N`.
Proof: `D_F(a,n) = 0` for `2a > n`, so telescoping in `a` gives
`F(t,n) − F(t,n−1) = 1 + Σ_{a ≥ t} D_F(a,n)`; Möbius inversion gives
`D_F(a,n) = Σ_{q | gcd(a,n)} c_F(a/q, n/q)`; summing over `n ≤ N` and collecting the pairs
`(a,n) = q·(a',b')` gives the count of `q` with `qb' ≤ N`, `qa' ≥ t`. ∎

By P1 below the array of Theorem 1 is `c_M`. So Theorem 1 has content only through the
description of `c` in Section 2, which does not mention `M`.

## 2. The coefficients

### 2.1 The recursion (this is what Lean defines)

Lean defines no tree. It defines the following recursion on a positive integer `v` (the *label*)
and a finite set `U` of positive integers (the *unused list*).

* The neighbours of `v` in `U` are the `w ∈ U` with `d = |v − w| > 0` and `d | v` (`nexts`).
* The first neighbour is the one with the largest `|v − w|`, and the smaller label on a tie
  (`first`).
* For integers `g ≥ 1`, `r ≥ 0` (`sub`):

      sub_{g,r}(v,U) = 0                                           if g ∤ v,
                     = 1                                           if v has no neighbour in U, or the
                                                                   first neighbour w has |v−w| ≤ r,
                     = (1 − sub_{g,r}(w, U∖{w})) · sub_{g,r}(v, U∖{w})   otherwise (w = first neighbour).

* `prim(b,r) := Σ_{g | b} μ(g) · sub_{g,r}(b, {1,…,b−1})` and `c(a,b) := prim(b,a−1) − prim(b,a)`
  (`prim`, `c`; `μ` is the Möbius function).

`erdos_635.parts.i.answer t N` is the right-hand side of Theorem 1 (as `Int.toNat` of an integer
expression, `formula`). These are plain `def`s; none is `noncomputable`, the compiler accepts
them and `#eval` runs them. (`#print axioms` on these definitions lists `Classical.choice`: it
enters through proofs stored inside Mathlib definitions and instances, and says nothing about
computability.) For `g = 1` the recursion is the neighbour-deletion rule for an independence
number (Step 2): it is a search, of exponential size.

### 2.2 Reading as a signed count of subtrees [paper]

**Divisor tree.** A node is a pair `(v,U)`. The children of `(v,U)` are the neighbours of `v` in
`U`, listed by **decreasing `|v−w|`, then increasing `w`**: `w_1, …, w_s`. The `i`-th child is the
node `(w_i, U∖{w_1,…,w_i})`. The tree of `b` has root `(b, {1,…,b−1})`; it is finite because the
unused list shrinks. A *rooted subtree* contains the root and, with each node, its parent. For a
rooted subtree `S` let `sign(S) = (−1)^{#edges}`, `content(S)` = gcd of its labels and, if `S` has
an edge, `minedge(S)` = the smallest `|v − w|` over its edges.

**Lemma 2 [paper].** `sub_{g,r}(v,U)` is the sum of `sign(S)` over the rooted subtrees `S` of the
tree at `(v,U)` (the one-vertex tree included) all of whose labels are multiples of `g` and all of
whose edges are longer than `r`. Consequently

    c(a,b) = Σ { sign(S) : S rooted subtree of the tree of b, content(S) = 1, minedge(S) = a }.

Proof. A rooted subtree at `(v,U)` is a choice of a set of children together with a rooted
subtree at each chosen child, so the signed sum is `0` if `g ∤ v` and otherwise
`∏_i (1 − Σ(w_i, U∖{w_1..w_i}))` over the children with `|v − w_i| > r`. Children are listed by
decreasing length, so these are an initial segment `w_1..w_j`. Deleting `w_1` from `U` leaves the
other children in the same order with the same unused lists, so the product equals
`(1 − Σ(w_1, U∖{w_1})) · Σ(v, U∖{w_1})`, which is the recursion; induct on `#U`. Then
`Σ_{g | b} μ(g)·[g | content(S)] = [content(S) = 1]` gives `prim(b,r)` = signed number of subtrees
with content 1 and all edges longer than `r`, and the difference `prim(b,a−1) − prim(b,a)` keeps
those whose shortest edge is exactly `a`. ∎

Every edge joins `kd` and `(k±1)d`, and the root's neighbours are `b − d` with `d | b`, `d < b`,
so `a ≤ b/2`.

## 3. Proof of Theorem 1

Join two distinct positive integers when they form a forbidden pair of length `≥ t`. For a finite
set `U` let `m(U)` be the largest size of a subset of `U` with no joined pair (`rank` in Lean),
and for `v ∉ U` put `J(v,U) = m(U ∪ {v}) − m(U) ∈ {0,1}`.

**Step 1 (one neighbour) [Lean: `split_neighbor`, `separated`].** If `w ∈ U` is joined to `v` and
`V = U∖{w}`, then an admissible subset of `U ∪ {v}` misses `v` or misses `w`, so
`m(U∪{v}) = max(m(U), m(V∪{v}))`. Subtracting `m(V)`:
`J(v,U) = max(0, J(v,V) − J(w,V)) = (1 − J(w,V))·J(v,V)` because both numbers are bits. If no
element of `U` is joined to `v` then `J(v,U) = 1`. This is the textbook branching rule.

**Step 2 (the recursion is the optimisation) [Lean: `sub_one_spec`].** For `v ∉ U`,
`sub_{1,t−1}(v,U) = J(v,U)`. Induction on `#U`: if `v` has no neighbour in `U` at distance `≥ t`
(no neighbour at all, or the first one is closer than `t`), no element of `U` is joined to `v`
and both sides are 1; otherwise the first neighbour `w` is joined to `v`, and Step 1 is the
recursion. (For a fixed `t` any neighbour would do. Taking the
farthest one makes the recursion for threshold `t` a truncation of the recursion for threshold 1,
and makes it compatible with dilations, Step 4.)

**Step 3 (telescoping) [Lean: `maxCard_eq_sum_bits`, `maxCard_eq_sum_bit`].** With
`bit(b,r) := sub_{1,r}(b,{1,…,b−1})`, `M(t,N) = Σ_{b=1}^{N} bit(b,t−1)`.

**Step 4 (dilation) [Lean: `sub_dil`, `sub_root_dil`].** For `g ≥ 1`,
`sub_{g,r}(gv, U) = sub_{1,⌊r/g⌋}(v, {x : gx ∈ U})`; in particular
`sub_{g,r}(b,{1,…,b−1}) = bit(b/g, ⌊r/g⌋)` for `g | b`. Induction on `#U`. If `gv` has no
neighbour in `U` farther than `r`, then `v` has none in `{x : gx ∈ U}` farther than `⌊r/g⌋`, and
both sides are 1. Otherwise let `w` be the first neighbour of `gv` in `U`. If `g ∤ w`, then
`sub_{g,r}(w,·) = 0` and deleting `w` does not change `{x : gx ∈ U}`. If `w = gw'`, then `w'` is the first neighbour of `v` in `{x : gx ∈ U}`
(`|gv − gx| = g|v − x|` divides `gv` iff `|v − x|` divides `v`, and the order by distance and label
is preserved), and `|gv − w| > r` iff `|v − w'| > ⌊r/g⌋`. (In the language of Section 2.2: the
subtrees of the tree of `gv` whose labels are all multiples of `g` are the `g`-fold dilations of
the subtrees of the tree of `v`.)

**Step 5 (grouping by content) [Lean: `prim_eq`, `bit_eq_sum_prim`].** By Step 4,
`prim(b,r) = Σ_{g|b} μ(g) bit(b/g, ⌊r/g⌋)`, and Möbius inversion gives

    bit(n,r) = Σ_{d | n} prim(n/d, ⌊r/d⌋).

**Step 6 (floor counts) [Lean: `regroup`, `prim_eq_zero`, `prim_one`, `c_sum`, `floor_count`,
`row`].** Summing over `n ≤ N` and writing `n = bd`,
`M(t,N) = Σ_{b=1}^{N} Σ_{d=1}^{⌊N/b⌋} prim(b, ⌊(t−1)/d⌋)`. Here `prim(1,·) = 1` gives the term `N`.
For `b ≥ 2` the root has no neighbour farther than `b/2`, so `sub_{g,r}(b,…) = 1` for `r ≥ ⌊b/2⌋`
and `prim(b,r) = Σ_{g|b} μ(g) = 0`; hence `prim(b,s) = Σ_{a > s} c(a,b)` over `1 ≤ a ≤ b/2`, and

    Σ_{d ≤ N/b} prim(b, ⌊(t−1)/d⌋) = Σ_a c(a,b) · #{d ≤ N/b : ⌊(t−1)/d⌋ < a}
                                   = Σ_a c(a,b) · (⌊N/b⌋ − ⌊(t−1)/a⌋)₊ .   ∎

## 4. Properties of the array

**P1 (canonical form and uniqueness) [formula: Lean, `c_eq_maxCard`, for all `a, b ≥ 1`;
uniqueness: paper].** With `D(a,b) := [M(a,b) − M(a,b−1)] − [M(a+1,b) − M(a+1,b−1)]`,

    c(a,b) = Σ_{g | gcd(a,b)} μ(g) · D(a/g, b/g).

So `c` is the array `c_M` of Remark 1: it is determined by `M`. Conversely, let `K ≥ 2` be real.
If integers `c'(a,b)` satisfy the identity of Theorem 1 for all `(t,N)` with `N ≤ Kt`, then
`c' = c` on `b ≤ Ka`; the same holds with `N < Kt` and `b < Ka`. Proof: take the backward
difference in `N` at `N = b`, then the difference between `t = a` and `t = a+1`; the term of
`(a',b')` survives iff `(a,b) = q(a',b')`, so `D(a,b) = Σ_{q | gcd(a,b)} c'(a/q, b/q)`, and one
inverts by induction on `b`. The four evaluation points `(a,b), (a,b−1), (a+1,b), (a+1,b−1)` lie
in the cone when `b ≤ Ka` (resp. `b < Ka`), and so do all pairs `(a/q, b/q)`.

**P2 (bounded coefficients) [Lean: `abs_c_le`, `bit_mem`].** `|c(a,b)|` is at most the number of
squarefree `g` dividing both `a` and `b`, that is `2^{ω(gcd(a,b))}` (this last identification is
standard and not formalised). This uses P1 only: `|D| ≤ 1` because increments are bits.

**P3 (smooth support in cones) [paper; tested for every `b` in the ranges of the last column of
the cone table, Section 6].** If
`c(a,b) ≠ 0` and `b ≤ Ka`, then every prime factor of `a` and of `b` is `≤ ⌊K⌋`; if `b < Ka`,
every prime factor is `< K`. Proof (with Lemma 2): a subtree with shortest edge `a` has all
labels `≤ b`, so each edge joins `kd, (k+1)d` with `d ≥ a` and `k+1 ≤ b/a`; the ratio of adjacent
labels involves only primes `≤ k+1`, so for a larger prime `p` the valuation `v_p` is constant on
the subtree, hence `0` because the content is 1. Edge lengths divide labels. This is, through
Möbius inversion, the decomposition by the rough part ("block decomposition") of Soriano's
Note II [S2], used again in [I2], [I4]; no novelty is claimed for it.

**P4 (row sums) [paper; uses the case `t = 1`, due to Erdős, in Lean in [FC]].**
`Σ_a c(a,b) = −[b = 2]`. Indeed `Σ_a c(a,b) = prim(b,0) = Σ_{g|b} μ(g)·bit(b/g,0)` and
`bit(n,0) = M(1,n) − M(1,n−1) = [n odd]`. Consequence, for `t = 2`:
`M(2,N) = ⌈N/2⌉ − Σ_{b ≤ N} c(1,b)`.

**P5 (the limiting density as a series) [paper; the limit itself is prior work].** For every real
`0 < λ ≤ 1`

    lim_{N→∞} M(⌈λN⌉, N)/N = 1 + Σ_{b≥2} Σ_{a≤b/2} c(a,b) · (1/b − λ/a)₊ ,

an absolutely convergent series in which only pairs with `b/a < 1/λ` occur. Proof: divide
Theorem 1 by `N`; each term tends to `c(a,b)(1/b − λ/a)₊` and is at most `2^{π(K)}/b` with
`K = ⌊1/λ⌋` (P2, P3); the number of `K`-smooth `a ≤ b` is at most `(1+log₂ b)^{π(K)}` and
`Σ_{b K-smooth} (1+log₂ b)^{π(K)}/b < ∞`; dominated convergence. The existence of the limit
`m(λ)`, uniformly in `λ` and with error `O(N/log 2N)`, is Theorem 1 of Soriano's Note II [S2];
Ibáñez Sánchez [I2] sharpens the error. P5 has no rate; it only rewrites the limit as a series
in `c`. The limit function is Lipschitz and is a sum of hinge functions `λ ↦ (1/b − λ/a)₊`; it is
piecewise linear on every interval `[λ₀,1]` for which only finitely many `c(a,b)` with
`b/a < 1/λ₀` are nonzero (known unconditionally for `1/λ₀ ≤ 6`, see Section 6). In general the
breakpoints `a/b` could accumulate.

**P6 (no finite list, already for `t = 2`) [paper + cited].** If only finitely many `c(a,b)` were
nonzero, Theorem 1 at `t = 2` would give `M(2,N) = αN + O(1)`. The half-density theorem (part
(ii) of the problem, recorded as solved in [FC]; see also [S2], [A]) forces `α = 1/2`, and then
`M(2,N) − N/2` would be bounded, contradicting Erdős's lower bound `N/2 + c log N` (odd numbers
and `2^k`, `k` odd). So the formula at `t = 2` alone uses infinitely many coefficients. Volokitin
[V] proves much more: `M(t,N) − ⌈N/2⌉ = Θ_t(log N)` for every fixed
`t > 1`.

## 5. A conjecture

**Conjecture A ("8 | b") [numerical; not proved].** Every nonzero coefficient other than
`c(1,2) = −1` has `8 | b`. Equivalently (by P1 and Möbius inversion): for all `t ≥ 1`,

    M(t,b) − M(t,b−1) = 1          if b is odd,
    M(t,b) − M(t,b−1) = [2t > b]   if b ≡ 2, 4, 6 (mod 8).

Tested ranges, exactly:

* all `1 ≤ t ≤ b ≤ 256` (28,672 pairs `(t,b)` with `8 ∤ b`), `jbits_256.log`;
* all `b ≤ 6000` with `8 ∤ b` (5,249 values) and all `t ≥ b/12`, `scan8_le12_6000.log`;
* all `b ≤ 1600` with `8 ∤ b` (1,399 values) and all `t ≥ b/16`, `scan8_le16_1600.log`;
* every entry of the cone tables of Section 6.

Related results of others. (i) In the range `N < 6t`, Soriano's first-failure supplement [S1]
proves in Lean that the first length at which the first line of his formula overcounts is always
a multiple of eight; this is a different statement about the same phenomenon. (ii) For `t = 2`
the conjecture is implied by the conjectured formula for `M(2,N)` (Section 10), hence it holds
for `a = 1`, `b ≤ 65,535` by the certificates of [M] (`b ≤ 100,000` by [T]). (iii) If
`M(t,N) = ⌈N/2⌉ + α(F_t(N))` for `N = b−1, b`, where `F_t(N)` is the set of even `e ≤ N` with odd
part `< t` and `α` is the independence number in `G_t`, then the two displayed equalities hold
at `b` for `b` odd and for `b ≡ 2 (mod 4)`. Ibáñez Sánchez [I5] states that this "free-set
formula" holds for all `t` and all `N ≤ 5095` (computer-assisted, not externally reviewed), which
would give these two cases for `b ≤ 5095`. The case `b ≡ 4 (mod 8)` is not covered by this
argument, and nothing is known to us for `b > 5096` outside the ranges above; in particular the
conjecture is untested, apart from those ranges, in the regime `N ≥ 5096` where keeping all odd
numbers stops being optimal [I5]. The two exceptional lengths reported there, `5096 = 8·637` and
`8184 = 8·1023` [I4], are multiples of 8.

## 6. Tables [numerical]

**All nonzero `c(a,b)` with `b ≤ 256`** (83 entries; file `ctable_256.txt`, written by
`jbits.py`):

| b | nonzero coefficients |
|---|---|
| 2 | c(1,2)=-1 |
| 8 | c(1,8)=-1, c(2,8)=+1 |
| 24 | c(3,24)=+1, c(4,24)=-1 |
| 32 | c(1,32)=-1, c(2,32)=+1, c(4,32)=+1, c(6,32)=-1 |
| 40 | c(6,40)=+1, c(8,40)=-1 |
| 48 | c(3,48)=-1, c(4,48)=+1 |
| 64 | c(3,64)=+1, c(4,64)=-2, c(7,64)=+1 |
| 72 | c(9,72)=-1, c(12,72)=+1 |
| 80 | c(7,80)=-1, c(8,80)=+1, c(10,80)=+1, c(12,80)=-1 |
| 96 | c(3,96)=+1, c(8,96)=-1, c(12,96)=-1, c(16,96)=+1 |
| 120 | c(15,120)=-1, c(16,120)=+1, c(18,120)=-1, c(20,120)=+1 |
| 128 | c(1,128)=-1, c(2,128)=+1, c(3,128)=-1, c(4,128)=+2, c(6,128)=-2, c(8,128)=+1, c(9,128)=+1, c(10,128)=-1, c(16,128)=-1, c(18,128)=+1, c(20,128)=-1, c(24,128)=+1 |
| 144 | c(9,144)=+1, c(12,144)=-1, c(20,144)=+1, c(24,144)=-1 |
| 160 | c(6,160)=+1, c(9,160)=-1, c(15,160)=+1, c(16,160)=-1, c(20,160)=-1, c(30,160)=+1 |
| 192 | c(4,192)=-1, c(5,192)=+1, c(9,192)=-1, c(12,192)=+2, c(15,192)=-1, c(16,192)=+1, c(21,192)=-1 |
| 200 | c(30,200)=-1, c(32,200)=+1 |
| 216 | c(27,216)=+1, c(32,216)=-1 |
| 240 | c(15,240)=+1, c(16,240)=-1, c(20,240)=-1, c(21,240)=+1, c(32,240)=-1, c(36,240)=+1 |
| 256 | c(3,256)=+1, c(4,256)=-1, c(5,256)=-1, c(6,256)=+1, c(7,256)=+1, c(8,256)=-1, c(12,256)=+1, c(14,256)=-1, c(15,256)=+1, c(18,256)=-1, c(20,256)=+1, c(28,256)=-1, c(32,256)=+1, c(36,256)=-1 |

Provenance: this table is built from exact independence numbers through P1, so the coefficients
are obtained *from* `M`, not `M` from the coefficients. It agrees with the literal tree
definition of Section 2.2 for `b ≤ 48` (13 entries; `verify_all.log`, step 3) and with Lean's
`#eval` for `b ≤ 24`.

**Cones.** Nonzero `c(a,b)` with `b/a` below a bound, computed by `cone.py` from P1 with an exact
solver on the component of `b` (again: from independence numbers). The long searches scan only
the smooth `b` allowed by P3, which is a paper statement; the last column gives the range in
which **every** `b` was scanned, with no non-smooth entry found.

| cone | smooth `b` scanned up to | nonzero entries found | largest `b` found | every `b` scanned up to |
|---|---|---|---|---|
| `b/a < 6` | `4·10^6` | 11 | 10,240 | `2·10^4` |
| `b/a < 7` | `4·10^6` | 139 | 2,457,600 | `2·10^4` |
| `b/a < 15/2` | `4·10^6` | 193 | 2,764,800 | `2·10^4` |
| `b/a < 8` | `4·10^6` | 289 | 3,936,600 | 8,000 |
| `b/a ≤ 8` | `3·10^5` | 301 | — | 8,000 |
| `b/a ≤ 12` | 3,000 | 227 | — | 3,000 |

How the counts grow with the search bound (`cone_checks.log`):

| cone | `b ≤ 10^4` | `10^5` | `3·10^5` | `10^6` | `2·10^6` | `3·10^6` | `4·10^6` | distinct ratios `a/b` |
|---|---|---|---|---|---|---|---|---|
| `b/a < 6` | 10 | 11 | 11 | 11 | 11 | 11 | 11 | 5 |
| `b/a < 7` | 63 | 101 | 119 | 133 | 137 | 139 | 139 | 14 |
| `b/a < 15/2` | 93 | 147 | 167 | 185 | 189 | 193 | 193 | 17 |
| `b/a < 8` | 112 | 199 | 237 | 271 | 281 | 288 | 289 | 23 |

The cone `b/a < 7` was still gaining entries at `b = 2,457,600` and the search stops a factor 1.6
later, so **these searches do not show that any of the lists beyond `b/a < 6` is complete.** All
entries found with `b/a < 8` have `|c| = 1` and are 5-smooth (7 is allowed by P3 but does not
occur); with `b/a ≤ 12` the primes 7 and 11 occur.

*The cone `b/a < 6`.* The 11 entries are
`c(1,2)=−1, c(2,8)=+1, c(6,32)=−1, c(8,40)=−1, c(24,128)=+1, c(30,160)=+1, c(90,512)=−1,
c(120,640)=−1, c(360,2048)=+1, c(450,2560)=+1, c(1800,10240)=−1`.
Theorem 1 restricted to these 11 terms is, identically in `(t,N)`, Soriano's closed form [S1]
`⌈N/2⌉ + min(⌊N/2⌋,t−1) + C(2,8) − C(8,40) − Q(6,32) − Q(90,512)` (expand `Q`, the count of
integers divisible by neither 4 nor 5, by inclusion–exclusion; checked numerically on 1,142,226
pairs, `cone_checks.log`). Hence **[paper + cited]**: by Soriano's theorem for `N < 6t`
(Lean-verified by its author, rebuilt by a public review) and the uniqueness in P1 (open cone
`K = 6`), these 11 are *all* the nonzero coefficients with `b/a < 6`. This completeness is not
shown by our search.

*The cone `b/a < 15/2`.* Ibáñez Sánchez [I1] states, for `2N < 15t`, the formula
`M = N − C(1,2) + Σ c·C(a,b)` over 192 signed triples (computer-assisted; by its author's
statement not externally reviewed or formally verified; a public review reproduced the table and
tested it against an exact solver in small ranges). **If** that theorem holds as stated, with
192 distinct pairs `(a,b)`, then by P1 the nonzero coefficients with `b/a < 15/2` are exactly
`(1,2)` and those 192 pairs, and our list of 193 is complete. Our 193 entries are consistent with
that statement in number and in largest `b` (about `2.8·10^6`), and the formula with our 193
entries reproduces the three values quoted from [I1] in its public review
(`M(4096,27000) = 18609`, `M(4096,26999) = 18608`, `M(100000,749999) = 505674`). **We have not
compared the two lists entry by entry** (we did not download the archive of [I1]).

*The cones `b/a < 8` and wider.* Finiteness is undecided; the list for `b/a < 8` is still growing
at `b = 3.9·10^6`. In the closed cone `b/a ≤ 8` entries on the boundary ray `b = 8a` keep
appearing (64 of the 301 entries, the last one found at `b = 294,912`) and `|c| = 2` occurs.

**Values reproduced.** `M(t,N)` for `t = 1..6`, `N = 0..24` (Lean `#eval`, i.e. compiled code
outside the kernel; equal to exhaustive search over all subsets):

    t=1: 0 1 1 2 2 3 3 4 4 5 5 6 6 7 7 8 8 9 9 10 10 11 11 12 12
    t=2: 0 1 2 3 3 4 4 5 6 7 7 8 8 9 9 10 10 11 11 12 12 13 13 14 14
    t=3: 0 1 2 3 4 5 5 6 6 7 7 8 8 9 9 10 11 12 12 13 13 14 14 15 15
    t=4: 0 1 2 3 4 5 6 7 7 8 8 9 9 10 10 11 12 13 13 14 14 15 15 16 16
    t=5: 0 1 2 3 4 5 6 7 8 9 9 10 10 11 11 12 12 13 13 14 14 15 15 16 17
    t=6: 0 1 2 3 4 5 6 7 8 9 10 11 11 12 12 13 13 14 14 15 15 16 16 17 18

The only numerical values that are theorems in the Lean file are `answer 1 N = ⌊(N+1)/2⌋` for all
`N` (`answer_one`), `answer t N = N` for `N < 2t` (`answer_small`), and the kernel-checked
`M(2,8) = 6`, `M(2,16) = 10`, `M(6,24) = 18` (`maxCard_two_eight`, `maxCard_two_sixteen`,
`maxCard_six_twenty_four`, by `decide` on the sum of bits).

Also, with the coefficients of the cone `b/a ≤ 8`: `M(90,512) = 363`, `M(64,512) = 341`,
`M(65,512) = 342`, `M(128,512) = 384`, `M(200,512) = 455`, equal to the exact solver
(`M(90,512) = 363` is the example of [S1]).

**Limiting densities (P5).** With the coefficients found:
`m(1/3) = 5/6`, `m(1/4) = 3/4`, `m(1/5) = 29/40`, `m(1/6) = 80873/115200 ≈ 0.702023`. These four
are exact, because the list for `b/a < 6` is complete (above). With the 139 entries found in
`b/a < 7`,

    m(1/7) = 9501381191/13934592000 ≈ 0.681856   **if** no coefficient with b/a < 7 exists beyond
    b = 2,457,600 (searched to 4·10^6; implied by the unreviewed formula of [I1] via P1, not
    established here).

The value lies inside the enclosure `[0.680051402, 0.682470991]` computed for `m(1/7)` in [S2],
and the exact solver gives `M(⌈N/7⌉,N)/N = 0.681429, 0.682143, 0.681905` at `N = 700, 1400, 2100`.

## 7. Numerical checks (own code, Python standard library only)

| script → log | what is compared | range | cases |
|---|---|---|---|
| `verify_all.py` → `verify_all.log`, step 1 | all `2^24` subsets with the literal condition of [FC], against the formula with **literal tree** coefficients (Section 2.2) | `N ≤ 24`, `1 ≤ t ≤ N+1` | 325 |
| step 2 | a Python transcription of the Lean definitions `sub`/`prim`/`c`, against the literal tree coefficients | `b ≤ 36`, all `a` | 9 nonzero |
| step 3 | exact independent-set solver (`mis.py`), against the formula with literal tree coefficients | `N ≤ 48`, `1 ≤ t ≤ N+1` | 1,225 |
| step 3 | the array of P1 computed from the solver's values alone, against the literal tree coefficients | `1 ≤ a ≤ b ≤ 48` | 1,176 pairs, 13 nonzero |
| step 4 | literal trees pruned to edges `≥ b/K`, for **every** `b`, against the tree-free coefficients of `cone.py`; then the formula against the exact solver | `N ≤ 6t`, `N ≤ 700` | 82,716 |
| step 4 | same | `N ≤ 8t`, `N ≤ 400` | 30,600 |
| step 4 | same | `N ≤ 12t`, `N ≤ 160` | 5,572 |
| step 5 | P2, P4, `a ≤ b/2` on the literal tree table | `b ≤ 48` | — |
| `check_brute.py 24 24` → `check_brute_24.log` | step 1 on its own, with the table of `M(t,N)` and the number of distinct tree nodes per `b` | `N ≤ 24` | 325 |
| `mis.py` → `mis_selftest.log` | the solver's graph against the literal condition (`N < 40`); the solver against enumeration of all subsets | `N ≤ 14`, `1 ≤ t ≤ N+1` | 120 |
| `jbits.py 256` → `jbits_256.log`, `ctable_256.txt` | exact `M(t,N)` for all `t`; P1 table; identity of Theorem 1 with that table (a consistency check of P1, not a test of the tree); P2, P4; Conjecture A; the `t = 2` and `t = 3` formulas; literal trees for `b ≤ 32` | `1 ≤ t`, `N ≤ 256` | 33,153 |
| `cone.py …` → `cone_*.log` | coefficient tables in cones (Section 6); `all` = every `b` scanned (tests P3) | see Section 6 | — |
| `cone_checks.py` → `cone_checks.log` | growth table; Soriano's closed form against the 11 terms | `N < 6t`, `t ≤ 400` and `t = 1700, 1707, …, 2100` | 1,142,226 |
| same | formula with the 193 coefficients against the exact solver | `2N < 15t`, `N ≤ 300` | 39,570 |
| same | spot values, three values quoted from [I1], densities | Section 6 | — |
| `scan8.py …` → `scan8_*.log` | search for exceptions to Conjecture A | Section 5 | 0 found |

No mismatch was found. Not tested: Theorem 1 with coefficients generated by the **full** literal
tree beyond `N = 48` (the tree has `2.3·10^6` distinct nodes at `b = 48`); beyond that the
evidence is indirect (pruned trees in cones, and the Lean proof).

## 8. Commands

Lean 4.36.0 with Mathlib, through a checkout of Formal Conjectures [FC] (commit `39b095d9`) whose
dependencies are built; about 40 s:

    cd <checkout of formal-conjectures>
    lake env lean <this repository>/Erdos635.lean

Expected output: `lean_output.txt` (the `#print axioms` lines, then the `#eval` tables). Numerics
(Python 3.10+, standard library only), from the repository root:

    sh reproduce.sh                              # everything, about 15 minutes, up to 2 GB
    python3 verify_all.py quick                  # a 10-second version of the main verification

`reproduce.sh` lists the individual commands; each log names its range and ends with a summary.

## 9. Relation to prior work, and what is new

We know the following items through their abstracts, READMEs and public reviews, not through a
full reading.

* **Exact formulas in cones.** Erdős Problem a Day's working report [EPaD] has `N < 3t`; a pull
  request to Foundation-0/math0 [F0] goes through `N = 5t`; Soriano [S1] proves the closed form for `N < 6t`
  in Lean (accepted as verified by [EPaD]); Ibáñez Sánchez [I1] states a computer-assisted formula
  with 192 signed floor counts for `2N < 15t`, and a block reduction for `N < 16t` [I4]. The term
  shape `C(a,b)` and the signed-floor-count form of Theorem 1 come from [S1] and [I1].
* **Asymptotics.** Half density is part (ii), solved [FC]. Soriano's Note II [S2] gives the limit
  `m(λ)` with a uniform error term; [I2] sharpens it; [A] gives an explicit upper bound
  `⌈N/2⌉ + o(N)`;
  Volokitin [V] proves `M(t,N) − ⌈N/2⌉ = Θ_t(log N)` with a Lean formalisation.
* **Exact algorithms with proved running times.** [I1]: `exp(O_t((log N)^2))` for each fixed `t`;
  [I2]: `2^{O(N exp(−cA))}`, `A = (log N (log log N)^2)^{1/3}`, uniformly in `t`, in polynomial
  space; see also [I3]. The recursion of this note has no proved bound better than exhaustive
  search.
* **Fixed thresholds.** `t = 2`: the formula `M(2,N) = ⌈N/2⌉ + ⌈⌊log₂N⌋/2⌉` is conjectured in
  OEIS [O] (data to `N = 10^4`) and certified for `N ≤ 65,535` [M] and `N ≤ 100,000` [T] (both
  verified by [EPaD]); [I6] reports a verification to `N = 10^8`; see also [Bk]. `t = 3`: Balsa [B]
  (`N ≤ 1023`), [M] (`N ≤ 65,535`). `t = 4`: [M]. `t = 5, 6` at dyadic `N`: [B].
* **Where keeping all odd numbers stops being optimal.** [I5] (least length 5096), [I4]; the
  earlier disproof of a conjecture of M. Lopez by wwwwwwwoooo is credited there and in [S1].

**What is new here, to our knowledge.**

1. The remark that the signed-floor-count shape of the formulas of Soriano and Ibáñez Sánchez
   extends to all `(t,N)` with a unique coefficient array, the Möbius transform of the mixed
   second difference of `M` (Remark 1, P1). This identity is available for any function with the
   same boundary values and by itself says nothing about `M`.
2. The description of this array by a `t`-independent branching recursion, and the dilation
   identity (Step 4), formalised in Lean as identities between values of a recursion (not as
   statements about trees); with it, a Lean proof of the Formal Conjectures statement
   `erdos_635.parts.i` in the sense, and with the caveats, of the Status section.
3. The proof, from [S1] and P1, that Soriano's formula for `N < 6t` is the set of the 11
   coefficients with `b/a < 6`; and numerical evidence that the formula of [I1] is the set with
   `b/a < 15/2`.
4. Conjecture A as a statement about all `(t,b)`, with the tested ranges of Section 5.

**Not new.** The branching recursion (Steps 1–2) is classical. The limit `m(λ)` and its rate are
[S2], [I2]; P5 only rewrites the limit. P3 is the block structure of [S2] in other clothes. P2 is
one line from P1; P4 is the case `t = 1`; P6 is weaker than [V]. Every value of `M` reproduced
here was known or is within easy reach of a standard exact solver.

**Searches made** (27–29 December 2026, by the tools used to prepare this note and by an
independent internal review): the problem page, working report and submissions list of [EPaD];
OEIS A403639; the arXiv API (queries on "Erdős problem 635", "Erdős 635", "difference does not
divide", "divisor-difference"); DataCite and Zenodo (the same queries and "difference
divisibility"); GitHub repository and code search (`erdos_635.parts.i.answer` occurs only in
Formal Conjectures; no hit for a formula, Möbius transform, "divisor tree" or signed floor
expansion for this problem); the Left to Solve registry (its Lean entries for this problem
concern part (ii) and the logarithmic lower bound). No earlier publication of the all-`(t,N)`
array, of its recursion, or of a Lean proof of `parts.i` was found. Not consulted:
erdosproblems.com and its forum thread (the site excludes automated agents), where such remarks
often appear first, and the full texts of [I1]–[I6]; we cannot exclude that one of them contains
the canonical-array remark. **We make no priority claim.**

## 10. Scope and limitations

* **An evaluation scheme, not a closed form.** `sub` is an exact branching algorithm for the same
  optimisation, written as a signed count; what is specific to this problem is only its
  compatibility with dilations, which makes it readable as a signed count of primitive subtrees.
  A signed-subtree expansion of independence-number increments exists for every graph with an
  ordering.
* **Cost.** The number of distinct nodes of the memoised tree of `b` grows by a factor of about
  1.3 per unit of `b`: 2,691 at `b = 24`, 99,489 at `b = 36`, 2,332,765 at `b = 48` (1.6 GB in our
  implementation). Lean's `#eval`, which does not memoise, is practical for `N ≲ 24`, the range
  that exhaustive enumeration also reaches. A plain exact solver gives all `t` for `N ≤ 256` in
  two minutes (`jbits.py`). All our tables beyond `b = 48` are computed from exact independence
  numbers through P1, not from the recursion.
* **What Lean covers.** Theorem 1 for the recursion of Section 2.1; Steps 1–6; the formula of P1;
  P2; the special values listed in Section 6. **Not in Lean:** trees and subtrees (Lemma 2), the
  uniqueness in P1, P3, P4, P5, P6, Remark 1, and every table. `#eval` output is not a theorem.
* **No simplification at `t = 2`.** By P4, `M(2,N) = ⌈N/2⌉ − Σ_{b ≤ N} c(1,b)`, so the conjecture
  `M(2,N) = ⌈N/2⌉ + ⌈⌊log₂N⌋/2⌉` is equivalent to `c(1,b) = −[b = 2^k, k odd]`. We verified this
  for `b ≤ 256`; by the equivalence, the certified ranges of the `t = 2` formula give it for
  `b ≤ 65,535` [M] and `b ≤ 100,000` [T]. Nothing here proves it.
* **No new closed form in a cone.** A closed form for `N < Kt` would follow from Theorem 1 and a
  proof that only finitely many `c(a,b)` with `b/a < K` are nonzero. We have no such proof for any
  `K`. For `K = 6` finiteness follows from Soriano's Lean-verified theorem and P1; for `K = 15/2`
  it would follow from the formula of [I1], which is unreviewed and which we have not compared
  term by term; for `K = 8` the list is still growing at `b = 3.9·10^6`.
* **Conditional numerical statements.** The value of `m(1/7)`, the completeness of the list of 193
  and the tables of Section 6 beyond `b/a < 6` are conditional as stated there. The long cone
  searches scan smooth `b` only, relying on P3 (paper); every `b` was scanned only in the ranges
  of the last column of the cone table.
* **What would upgrade the result:** a proof that some cone beyond `15/2` has finitely many
  nonzero coefficients; a proof of `c(1,b) = −[b = 2^k, k odd]`; a proof of Conjecture A; or a
  provably sub-exponential evaluation.

## References

* [FC] Formal Conjectures, `FormalConjectures/ErdosProblems/635.lean`,
  https://github.com/google-deepmind/formal-conjectures (Apache-2.0).
* [EP] T. F. Bloom, Erdős Problem 635, https://www.erdosproblems.com/635 (not consulted by the
  automated tools used for this note).
* [EPaD] Erdős Problem a Day: https://erdosproblemaday.com/problem/635, working report
  https://erdosproblemaday.com/report/635 (July 2026, `N < 3t`).
* [F0] GitHub user `ahrazzle`, Foundation-0/math0, pull request 271, https://github.com/Foundation-0/math0/pull/271
  (as cited in [S1]).
* [S1] J. Soriano (with OpenAI Codex), *An exact formula below six times the threshold* (Note I,
  Lean) and the first-failure supplement, https://github.com/juankysoriano/erdos-635-thresholds ;
  public review https://erdosproblemaday.com/submission/mpmst4 (verified).
* [S2] J. Soriano (with OpenAI Codex), *Uniform asymptotic* (Note II), same repository; public
  review https://erdosproblemaday.com/submission/ge6wqj (partial).
* [I1] C. Ibáñez Sánchez, *Exact values below 7.5 times the threshold and a quasipolynomial
  fixed-threshold algorithm for Erdős problem 635*, https://doi.org/10.5281/zenodo.25497161 ;
  public review https://erdosproblemaday.com/submission/nrtz6k (partial).
* [I2] C. Ibáñez Sánchez, *Uniform bounds and exact search in Erdős problem 635*,
  https://doi.org/10.5281/zenodo.25499675 ; public review
  https://erdosproblemaday.com/submission/dpjkec (unverified).
* [I3] C. Ibáñez Sánchez, *Pinned distances, difference divisibility and convex equilateral
  polygons in rectangular lattices* (contains an exact algorithm for problem 635),
  https://doi.org/10.5281/zenodo.25494828 .
* [I4] C. Ibáñez Sánchez, *Small exchanges and a block reduction for Erdős problem 635(i)*,
  https://doi.org/10.5281/zenodo.25510358 .
* [I5] C. Ibáñez Sánchez, *The least length where the free-set formula fails for Erdős problem
  635(i)*, https://doi.org/10.5281/zenodo.25513697 .
* [I6] C. Ibáñez Sánchez, *Prescribed areas, difference divisibility and further bounds for Erdős
  problems 352, 635, 654, 657, 786 and 838*, https://doi.org/10.5281/zenodo.25490913 .
* [V] E. Volokitin, *The Logarithmic Order of the Excess in Erdős Problem 635* (preprint and
  Lean 4), https://github.com/jeckside/erdos-635/releases/tag/v1.0.0 ,
  https://doi.org/10.5281/zenodo.25157055 .
* [A] R. Arun, an elementary upper bound with Lean formalisation,
  https://github.com/rohanarun/erdos-635-sharper-bound ; public review
  https://erdosproblemaday.com/submission/5tr6m7 (verified).
* [M] N. F. Martini, clique-cover certificates for `t = 2, 3` (`N ≤ 65,535`) and `t = 4`
  (`N ≤ 16,383`), https://github.com/rolottr/erdos-635-clique-cover-exact ; public review
  https://erdosproblemaday.com/submission/n3bx2y (verified).
* [T] thealex9817, the `t = 2` formula for `2 ≤ N ≤ 100,000`; public review
  https://erdosproblemaday.com/submission/hupfc2 (verified).
* [B] D. Balsa, `t = 3` for `N ≤ 1023`, https://github.com/davidbp87-droid/erdos-635-t3-exact ,
  public review https://erdosproblemaday.com/submission/g26eir (verified); and, from the same
  GitHub account, `t = 5, 6` at dyadic `N ≤ 8191`,
  https://github.com/davidbp87-droid/erdos-635-exact-t5-t6-dyadic .
* [Bk] S. Bendkule, `t = 2` reduction in Lean, https://doi.org/10.5281/zenodo.25680218 .
* [O] OEIS A403639 (S. Manyama), https://oeis.org/A403639 .
