/-
Copyright (c) 2026 Víctor Uceda Uceda. Released under the MIT license (see LICENSE).
The definitions `IsAdmissible` and `maxCard` and the proof of `maxCard_one` are taken from
Formal Conjectures (Copyright 2026 The Formal Conjectures Authors, Apache-2.0),
`FormalConjectures/ErdosProblems/635.lean`.

# Erdős problem 635, part (i): an exact reformulation as a signed floor expansion

**Status: partial result. This file does not solve Erdős 635 (i).**

It proves the Formal Conjectures statement `erdos_635.parts.i` exactly as stated, with

  answer t N = N + ∑_{b=2}^{N} ∑_{a=1}^{⌊b/2⌋} c(a,b) · (⌊N/b⌋ - ⌊(t-1)/a⌋)₊ ,

where `c a b : ℤ` does not depend on `t` or `N`.  What this is and what it is not:

* `c` is defined through `sub`, which is the standard branching (neighbour-deletion) recursion
  for the independence number of the conflict graph, written as a signed count: `sub_one_spec`
  proves that `sub 1 r` *is* the increment of the independence number.  So `answer` is an exact
  evaluation scheme for the same optimisation, of exponential cost, not a closed form.
* The floor expansion carries no information by itself: `c_eq_maxCard` shows that `c` is the
  Möbius transform of the mixed second difference of `maxCard`, and any function with the same
  boundary values has such an expansion.  The statement `erdos_635.parts.i` can also be closed by
  taking `answer` to be the exhaustive search itself, so a proof of it is not evidence of a
  solution.
* What the file adds to the bare recursion is the dilation identity `sub_dil` (the recursion on
  the multiples of `g` inside `g * v` is the recursion for `v`), which is why a single array
  `c(a,b)`, independent of `t` and `N`, can be defined without mentioning `maxCard`.

Lean defines no tree object.  `PROOF.md` describes `sub` as a signed count of rooted subtrees of
a "divisor tree"; that reading is proved on paper only.  What is proved here are identities
between values of the recursion `sub`.
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.PNat.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Ring

namespace Erdos635

open Finset

/-! ## Definitions copied verbatim from Formal Conjectures

BEGIN COPY.  To paste this file into `FormalConjectures/ErdosProblems/635.lean`, delete everything
between BEGIN COPY and END COPY (the two definitions are already there), and delete the final
section "Replay".  No other declaration of this file has a name used in that file, except
`erdos_635.parts.i.answer` and `erdos_635.parts.i`, which replace the two `sorry`s. -/

/-- No difference of size at least `t` between elements of `A` divides its larger endpoint. -/
def IsAdmissible (t : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

open scoped Classical in
/-- The largest size of an admissible subset of $\{1,\ldots,N\}$. -/
noncomputable def maxCard (t N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (IsAdmissible t)).sup Finset.card

/-! END COPY. -/

/-! ## The evaluation scheme

Plain recursive definitions on natural numbers and finite sets.  None is `noncomputable`: the
compiler accepts them and `#eval` runs them (see "Replay" at the end).  They do not mention
`maxCard`, `IsAdmissible` or a maximum over subsets, but they are not a shortcut around the
optimisation: `sub` explores a branching tree of exponential size (see `sub_one_spec`). -/

/-- `|v - w|`. -/
def dist (v w : ℕ) : ℕ := (v - w) + (w - v)

/-- The neighbours of `v` inside the unused list `U`: all `w ∈ U`, `w ≠ v`, with `|v - w| ∣ v`. -/
def nexts (v : ℕ) (U : Finset ℕ) : Finset ℕ :=
  U.filter fun w => 0 < dist v w ∧ dist v w ∣ v

/-- The first child of `v` among `S`: largest distance to `v`, and the smaller label on a tie. -/
def first (v : ℕ) (S : Finset ℕ) (h : S.Nonempty) : ℕ :=
  (S.filter fun w => dist v w = S.sup (dist v)).min' (by
    obtain ⟨w, hw, eq⟩ := exists_mem_eq_sup S h (dist v)
    exact ⟨w, mem_filter.mpr ⟨hw, eq.symm⟩⟩)

/-- The branching recursion.  `sub g r n v U` is `0` if `g ∤ v`; otherwise let `w` be the first
neighbour of `v` in `U` (largest distance, then smallest label): if there is none, or its
distance is at most `r`, the value is `1`; else it is
`(1 - sub g r (w, U \ {w})) * sub g r (v, U \ {w})`.  The argument `n` is fuel; it is used
with `n ≥ #U`.

For `g = 1` this is the neighbour-deletion rule for the independence number of the graph whose
edges are the pairs at distance `> r` dividing an endpoint (`sub_one_spec`).

Reading (paper only, see `PROOF.md` §2): the signed number `∑ (-1)^{#edges}` of rooted subtrees
of the "divisor tree" at the node `(v, U)`, all of whose labels are multiples of `g` and all of
whose edges are longer than `r`. -/
def sub (g r : ℕ) : ℕ → ℕ → Finset ℕ → ℤ
  | 0, v, _ => if g ∣ v then 1 else 0
  | n + 1, v, U =>
    if g ∣ v then
      if h : (nexts v U).Nonempty then
        if r < dist v (first v (nexts v U) h) then
          (1 - sub g r n (first v (nexts v U) h) (U.erase (first v (nexts v U) h))) *
            sub g r n v (U.erase (first v (nexts v U) h))
        else 1
      else 1
    else 0

open scoped ArithmeticFunction.Moebius in
/-- `prim b r = ∑_{g ∣ b} μ(g) · sub g r (b, {1, …, b-1})`.

Reading (paper only): inclusion–exclusion over the gcd of the labels, i.e. the signed number of
rooted subtrees of the tree of `b` with gcd of labels `1` and all edges longer than `r`. -/
def prim (b r : ℕ) : ℤ :=
  ∑ g ∈ b.divisors, μ g * sub g r b b (Ico 1 b)

/-- The coefficient `c(a,b) = prim b (a-1) - prim b a`; it depends on neither `t` nor `N`.
By `c_eq_maxCard` it is the Möbius transform of the mixed second difference of `maxCard`.

Reading (paper only): the signed number of rooted subtrees of the tree of `b` with gcd of labels
`1` and shortest edge exactly `a`. -/
def c (a b : ℕ) : ℤ := prim b (a - 1) - prim b a

/-- The signed floor expansion. Natural subtraction `N / b - (t - 1) / a` is the positive part. -/
def formula (t N : ℕ) : ℤ :=
  N + ∑ b ∈ Icc 2 N, ∑ a ∈ Icc 1 (b / 2), c a b * ((N / b - (t - 1) / a : ℕ) : ℤ)

/-- The term used to close the Formal Conjectures statement: the signed floor expansion with the
coefficients `c`.  It is an exact evaluation scheme of exponential cost (a branching recursion),
not a closed form, and it is not claimed to be a solution of Erdős 635 (i). -/
def erdos_635.parts.i.answer : ℕ+ → ℕ → ℕ := fun t N => (formula t N).toNat

/-! ## Proofs -/

variable {U A V : Finset ℕ} {t v w n r b g s : ℕ}

theorem sub_fuel_zero (g r v : ℕ) (U : Finset ℕ) : sub g r 0 v U = if g ∣ v then 1 else 0 := rfl

theorem sub_fuel_succ (g r n v : ℕ) (U : Finset ℕ) :
    sub g r (n + 1) v U =
      if g ∣ v then
        if h : (nexts v U).Nonempty then
          if r < dist v (first v (nexts v U) h) then
            (1 - sub g r n (first v (nexts v U) h) (U.erase (first v (nexts v U) h))) *
              sub g r n v (U.erase (first v (nexts v U) h))
          else 1
        else 1
      else 0 := rfl

/-! ### The selection rule -/

theorem first_mem' (v : ℕ) (S : Finset ℕ) (h : S.Nonempty) :
    first v S h ∈ S ∧ dist v (first v S h) = S.sup (dist v) :=
  mem_filter.mp (min'_mem _ _)

theorem first_mem (v : ℕ) (S : Finset ℕ) (h : S.Nonempty) : first v S h ∈ S :=
  (first_mem' v S h).1

theorem first_max (v : ℕ) (S : Finset ℕ) (h : S.Nonempty) {x : ℕ} (hx : x ∈ S) :
    dist v x ≤ dist v (first v S h) :=
  (first_mem' v S h).2.symm ▸ le_sup (f := dist v) hx

theorem first_min (v : ℕ) (S : Finset ℕ) (h : S.Nonempty) {x : ℕ} (hx : x ∈ S)
    (e : dist v x = dist v (first v S h)) : first v S h ≤ x := by
  have hx' : x ∈ S.filter fun w => dist v w = S.sup (dist v) :=
    mem_filter.mpr ⟨hx, e.trans (first_mem' v S h).2⟩
  exact min'_le _ x hx'

theorem first_unique (v : ℕ) (S : Finset ℕ) (h : S.Nonempty) {x : ℕ} (hx : x ∈ S)
    (hmax : ∀ y ∈ S, dist v y ≤ dist v x) (hmin : ∀ y ∈ S, dist v y = dist v x → x ≤ y) :
    first v S h = x := by
  have h1 := first_mem v S h
  have e : dist v (first v S h) = dist v x := le_antisymm (hmax _ h1) (first_max v S h hx)
  exact le_antisymm (first_min v S h hx e.symm) (hmin _ h1 e)

/-! ### The independence number of a finite set of integers -/

open scoped Classical in
/-- The largest size of a `t`-admissible subset of `U`. -/
noncomputable def rank (t : ℕ) (U : Finset ℕ) : ℕ :=
  (U.powerset.filter (IsAdmissible t)).sup Finset.card

theorem lower (hs : A ⊆ U) (ha : IsAdmissible t A) : A.card ≤ rank t U := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hs, ha⟩)

theorem witness (t : ℕ) (U : Finset ℕ) :
    ∃ A ⊆ U, IsAdmissible t A ∧ A.card = rank t U := by
  classical
  have h : (U.powerset.filter (IsAdmissible t)).Nonempty :=
    ⟨∅, by simp [IsAdmissible]⟩
  obtain ⟨A, hA, hv⟩ := exists_mem_eq_sup _ h Finset.card
  exact ⟨A, mem_powerset.mp (mem_filter.mp hA).1, (mem_filter.mp hA).2, hv.symm⟩

theorem mono (h : U ⊆ V) : rank t U ≤ rank t V := by
  obtain ⟨A, hA, ha, e⟩ := witness t U
  rw [← e]
  exact lower (hA.trans h) ha

theorem sub_rank (ha : IsAdmissible t A) (hs : V ⊆ A) : IsAdmissible t V :=
  fun x hx y hy => ha x (hs hx) y (hs hy)

theorem plus_one (t v : ℕ) (U : Finset ℕ) :
    rank t (insert v U) ≤ rank t U + 1 := by
  obtain ⟨A, hA, ha, e⟩ := witness t (insert v U)
  have he : A.erase v ⊆ U := by
    intro x hx
    exact (mem_insert.mp (hA (mem_of_mem_erase hx))).resolve_left (mem_erase.mp hx).1
  have hh := lower he (sub_rank ha (erase_subset v A))
  by_cases hv : v ∈ A
  · rw [card_erase_of_mem hv] at hh
    omega
  · rw [erase_eq_of_notMem hv] at hh
    omega

/-- If no neighbour of `v` in `U` is farther than `r`, then `v` can be added for free. -/
theorem separated (hv : v ∉ U) (h : ∀ w ∈ nexts v U, dist v w ≤ r) :
    rank (r + 1) (insert v U) = rank (r + 1) U + 1 := by
  refine le_antisymm (plus_one _ _ _) ?_
  obtain ⟨A, hA, ha, e⟩ := witness (r + 1) U
  have hne : v ∉ A := fun m => hv (hA m)
  rw [← e, ← card_insert_of_notMem hne]
  refine lower (insert_subset_insert v hA) ?_
  intro x hx0 y hy0 hd hdv
  rcases mem_insert.mp hx0 with rfl | hx
  · rcases mem_insert.mp hy0 with rfl | hy
    · omega
    · have eq : dist x y = y - x := by unfold dist; omega
      have hvd : y - x ∣ x := by
        have := Nat.dvd_sub hdv (dvd_refl (y - x))
        rwa [show y - (y - x) = x by omega] at this
      have := h y (mem_filter.mpr ⟨hA hy, by rw [eq]; exact ⟨by omega, hvd⟩⟩)
      omega
  · rcases mem_insert.mp hy0 with rfl | hy
    · have eq : dist y x = y - x := by unfold dist; omega
      have := h x (mem_filter.mpr ⟨hA hx, by rw [eq]; exact ⟨by omega, hdv⟩⟩)
      omega
    · exact ha x hx y hy hd hdv

/-- A neighbour `w` of `v` at distance more than `r`: one of the two must be left out. -/
theorem split_neighbor (hw : w ∈ nexts v U) (hd : r < dist v w) :
    rank (r + 1) (insert v U) =
      max (rank (r + 1) U) (rank (r + 1) (insert v (U.erase w))) := by
  refine le_antisymm ?_ (max_le (mono (subset_insert _ _))
    (mono (insert_subset_insert v (erase_subset _ _))))
  obtain ⟨A, hA, ha, e⟩ := witness (r + 1) (insert v U)
  rw [← e]
  by_cases hv : v ∈ A
  · have hn : w ∉ A := by
      intro hm
      have hdiv := (mem_filter.mp hw).2.2
      unfold dist at hdiv hd
      by_cases vv : v ≤ w
      · rw [Nat.sub_eq_zero_of_le vv, zero_add] at hdiv
        apply ha v hv w hm (by omega)
        simpa [Nat.sub_add_cancel vv] using Nat.dvd_add (dvd_refl (w - v)) hdiv
      · rw [Nat.sub_eq_zero_of_le (by omega : w ≤ v), add_zero] at hdiv
        exact ha w hm v hv (by omega) hdiv
    apply le_max_of_le_right
    refine lower ?_ ha
    intro x hx
    rcases mem_insert.mp (hA hx) with eq | hh
    · exact mem_insert.mpr (.inl eq)
    · exact mem_insert.mpr (.inr (mem_erase.mpr ⟨fun eq => hn (eq ▸ hx), hh⟩))
  · apply le_max_of_le_left
    refine lower ?_ ha
    intro x hx
    exact (mem_insert.mp (hA hx)).resolve_left (fun eq => hv (eq ▸ hx))

/-- **The recursion is the optimisation.**  For `g = 1` the value of `sub` is the increment of
the independence number: `sub 1 r (v, U) = rank (r+1) (U ∪ {v}) - rank (r+1) U`. -/
theorem sub_one_spec (hn : U.card ≤ n) (hv : v ∉ U) :
    sub 1 r n v U = (rank (r + 1) (insert v U) : ℤ) - rank (r + 1) U := by
  induction n generalizing U v with
  | zero =>
    have hu : U = ∅ := card_eq_zero.mp (by omega)
    rw [sub_fuel_zero, ite_eq_left (one_dvd v), separated hv (by simp [nexts, hu])]
    omega
  | succ n ih =>
    rw [sub_fuel_succ, ite_eq_left (one_dvd v)]
    split
    next h =>
      have hw : first v (nexts v U) h ∈ nexts v U := first_mem v _ h
      have hmx : ∀ x ∈ nexts v U, dist v x ≤ dist v (first v (nexts v U) h) :=
        fun x hx => first_max v _ h hx
      generalize first v (nexts v U) h = w at hw hmx ⊢
      have hm : w ∈ U := (mem_filter.mp hw).1
      have hsz : (U.erase w).card ≤ n := by rw [card_erase_of_mem hm]; omega
      split
      next hd =>
        have hw' := ih hsz (notMem_erase w U)
        rw [insert_erase hm] at hw'
        have hv' := ih hsz (v := v) (fun m => hv (mem_of_mem_erase m))
        rw [hw', hv', split_neighbor hw hd]
        have h1 : rank (r + 1) (U.erase w) ≤ rank (r + 1) U := mono (erase_subset _ _)
        have h2 := plus_one (r + 1) w (U.erase w)
        rw [insert_erase hm] at h2
        have h3 : rank (r + 1) (U.erase w) ≤ rank (r + 1) (insert v (U.erase w)) :=
          mono (subset_insert _ _)
        have h4 := plus_one (r + 1) v (U.erase w)
        by_cases he : rank (r + 1) U = rank (r + 1) (U.erase w)
        · rw [he, sub_self, sub_zero, one_mul]
          omega
        · rw [show (1 : ℤ) - ((rank (r + 1) U : ℤ) - rank (r + 1) (U.erase w)) = 0 by omega,
            zero_mul]
          omega
      next hd =>
        rw [separated hv (fun x hx => (hmx x hx).trans (not_lt.mp hd))]
        omega
    next h =>
      rw [separated hv (fun x hx => False.elim (h ⟨x, hx⟩))]
      omega

/-! ### From the bits to `maxCard` -/

/-- The bit of `b` at threshold `r + 1`. -/
theorem bit_spec (n r : ℕ) :
    sub 1 r (n + 1) (n + 1) (Ico 1 (n + 1)) =
      (maxCard (r + 1) (n + 1) : ℤ) - maxCard (r + 1) n := by
  have he : Ico 1 (n + 1) = Icc 1 n := by
    ext x
    simp only [mem_Ico, mem_Icc]
    omega
  have hi : insert (n + 1) (Icc 1 n) = Icc 1 (n + 1) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  rw [he, sub_one_spec (by rw [Nat.card_Icc]; omega) (by simp), hi]
  rfl

/-- `maxCard` is the sum of the tree bits. -/
theorem maxCard_eq_sum_bits (N r : ℕ) :
    (maxCard (r + 1) N : ℤ) = ∑ b ∈ Icc 1 N, sub 1 r b b (Ico 1 b) := by
  induction N with
  | zero => simp [maxCard]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), bit_spec, ← ih]
    ring

/-! ### Dilations -/

theorem dist_mul (g v w : ℕ) : dist (g * v) (g * w) = g * dist v w := by
  unfold dist
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub]

/-- The multiples of `g` in `U`, divided by `g`. -/
def dil (g : ℕ) (U : Finset ℕ) : Finset ℕ := (U.filter (g ∣ ·)).image (· / g)

theorem mem_dil (hg : 0 < g) {x : ℕ} : x ∈ dil g U ↔ g * x ∈ U := by
  unfold dil
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, k, rfl⟩, rfl⟩
    rwa [Nat.mul_div_cancel_left k hg]
  · intro h
    exact ⟨g * x, ⟨h, dvd_mul_right g x⟩, Nat.mul_div_cancel_left x hg⟩

theorem mem_nexts_dil (hg : 0 < g) {x : ℕ} :
    x ∈ nexts v (dil g U) ↔ g * x ∈ nexts (g * v) U := by
  unfold nexts
  have key : 0 < g * dist v x ↔ 0 < dist v x :=
    ⟨fun h => Nat.pos_of_ne_zero (fun e => by simp [e] at h), fun h => Nat.mul_pos hg h⟩
  simp only [mem_filter, mem_dil hg, dist_mul, Nat.mul_dvd_mul_iff_left hg, key]

theorem dil_erase_mul (hg : 0 < g) (x : ℕ) : dil g (U.erase (g * x)) = (dil g U).erase x := by
  ext y
  simp only [mem_dil hg, mem_erase, ne_eq, Nat.mul_left_cancel_iff hg]

theorem dil_erase_of_not_dvd (hg : 0 < g) (hw : ¬ g ∣ w) : dil g (U.erase w) = dil g U := by
  ext y
  simp only [mem_dil hg, mem_erase, ne_eq, and_iff_right_iff_imp]
  rintro - rfl
  exact hw (dvd_mul_right g y)

theorem dil_Ico (hg : 0 < g) (hb : g ∣ b) : dil g (Ico 1 b) = Ico 1 (b / g) := by
  obtain ⟨k, rfl⟩ := hb
  ext y
  rw [mem_dil hg, Nat.mul_div_cancel_left k hg, mem_Ico, mem_Ico, Nat.mul_lt_mul_left hg]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Nat.pos_of_ne_zero (fun e => by simp [e] at h1), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Nat.mul_pos hg h1, h2⟩

theorem sub_of_not_dvd (h : ¬ g ∣ v) : sub g r n v U = 0 := by
  cases n with
  | zero => rw [sub_fuel_zero, ite_eq_right h]
  | succ n => rw [sub_fuel_succ, ite_eq_right h]

/-- With no child farther than `r` the only admissible subtree is the root alone. -/
theorem sub_eq_one (hgv : g ∣ v) (h : ∀ x ∈ nexts v U, dist v x ≤ r) : sub g r n v U = 1 := by
  cases n with
  | zero => rw [sub_fuel_zero, ite_eq_left hgv]
  | succ n =>
    rw [sub_fuel_succ, ite_eq_left hgv]
    split
    next hne => rw [ite_eq_right (not_lt.mpr (h _ (first_mem v _ hne)))]
    next => rfl

/-- **Dilation identity** (an identity between values of the recursion):
`sub g r (g * v, U) = sub 1 ⌊r/g⌋ (v, {x : g * x ∈ U})`.

Reading (paper only): inside the tree of `g * v`, the subtrees all of whose labels are multiples
of `g` are exactly the `g`-fold dilations of the subtrees of the tree of `v`. -/
theorem sub_dil (hg : 0 < g) (r : ℕ) : ∀ (n n' v : ℕ) (U : Finset ℕ), U.card ≤ n →
    (dil g U).card ≤ n' → sub g r n (g * v) U = sub 1 (r / g) n' v (dil g U) := by
  intro n
  induction n with
  | zero =>
    intro n' v U hU _
    have hu : U = ∅ := card_eq_zero.mp (by omega)
    subst hu
    rw [sub_fuel_zero, ite_eq_left (dvd_mul_right g v)]
    exact (sub_eq_one (one_dvd v) (by simp [dil, nexts])).symm
  | succ n ih =>
    intro n' v U hU hU'
    rw [sub_fuel_succ, ite_eq_left (dvd_mul_right g v)]
    split
    next h =>
      have hwm : first (g * v) (nexts (g * v) U) h ∈ nexts (g * v) U := first_mem _ _ h
      have hmx : ∀ x ∈ nexts (g * v) U,
          dist (g * v) x ≤ dist (g * v) (first (g * v) (nexts (g * v) U) h) :=
        fun x hx => first_max _ _ h hx
      have hmn : ∀ x ∈ nexts (g * v) U,
          dist (g * v) x = dist (g * v) (first (g * v) (nexts (g * v) U) h) →
            first (g * v) (nexts (g * v) U) h ≤ x :=
        fun x hx e => first_min _ _ h hx e
      generalize first (g * v) (nexts (g * v) U) h = w at hwm hmx hmn ⊢
      have hwU : w ∈ U := (mem_filter.mp hwm).1
      have hcard : (U.erase w).card ≤ n := by rw [card_erase_of_mem hwU]; omega
      split
      next hd =>
        by_cases hgw : g ∣ w
        · obtain ⟨w', rfl⟩ := hgw
          have hmem : w' ∈ nexts v (dil g U) := (mem_nexts_dil hg).mpr hwm
          have hne : (nexts v (dil g U)).Nonempty := ⟨w', hmem⟩
          have hfirst : first v (nexts v (dil g U)) hne = w' := by
            apply first_unique _ _ _ hmem
            · intro y hy
              have h1 := hmx (g * y) ((mem_nexts_dil hg).mp hy)
              rw [dist_mul, dist_mul] at h1
              exact Nat.le_of_mul_le_mul_left h1 hg
            · intro y hy e
              have h1 := hmn (g * y) ((mem_nexts_dil hg).mp hy) (by rw [dist_mul, dist_mul, e])
              exact Nat.le_of_mul_le_mul_left h1 hg
          have hw'U : w' ∈ dil g U := (mem_filter.mp hmem).1
          obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 :=
            ⟨n' - 1, by have := card_pos.mpr ⟨w', hw'U⟩; omega⟩
          have hlt : r / g < dist v w' := by
            rw [Nat.div_lt_iff_lt_mul hg, Nat.mul_comm, ← dist_mul]
            exact hd
          have hc' : ((dil g U).erase w').card ≤ m := by
            rw [card_erase_of_mem hw'U]; omega
          rw [sub_fuel_succ, ite_eq_left (one_dvd v), dite_eq_left hne, hfirst, ite_eq_left hlt,
            ih m w' (U.erase (g * w')) hcard (by rw [dil_erase_mul hg]; exact hc'),
            ih m v (U.erase (g * w')) hcard (by rw [dil_erase_mul hg]; exact hc'),
            dil_erase_mul hg]
        · rw [sub_of_not_dvd hgw, sub_zero, one_mul,
            ih n' v (U.erase w) hcard (by rw [dil_erase_of_not_dvd hg hgw]; exact hU'),
            dil_erase_of_not_dvd hg hgw]
      next hd =>
        symm
        apply sub_eq_one (one_dvd v)
        intro y hy
        have h1 := hmx (g * y) ((mem_nexts_dil hg).mp hy)
        rw [dist_mul] at h1
        rw [Nat.le_div_iff_mul_le hg, Nat.mul_comm]
        omega
    next h =>
      symm
      apply sub_eq_one (one_dvd v)
      intro y hy
      exact False.elim (h ⟨g * y, (mem_nexts_dil hg).mp hy⟩)

/-- The bit of `n` above the cutoff `s`: `sub 1 s` at the root `(n, {1, …, n-1})`.  It is the
increment `maxCard (s+1) n - maxCard (s+1) (n-1)` (`bit_eq_maxCard`). -/
def bit (n s : ℕ) : ℤ := sub 1 s n n (Ico 1 n)

theorem sub_root_dil (hg : 0 < g) (hb : g ∣ b) (r : ℕ) :
    sub g r b b (Ico 1 b) = bit (b / g) (r / g) := by
  have h := sub_dil hg r b (b / g) (b / g) (Ico 1 b) (by simp)
    (by rw [dil_Ico hg hb]; simp)
  rwa [Nat.mul_div_cancel' hb, dil_Ico hg hb] at h

open scoped ArithmeticFunction.Moebius in
theorem prim_eq (b r : ℕ) :
    prim b r = ∑ g ∈ b.divisors, (μ g : ℤ) * bit (b / g) (r / g) := by
  unfold prim
  refine sum_congr rfl fun g hg => ?_
  rw [sub_root_dil (Nat.pos_of_mem_divisors hg) (Nat.dvd_of_mem_divisors hg)]

open scoped ArithmeticFunction.Moebius in
theorem sum_moebius (n : ℕ) : ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

open scoped ArithmeticFunction.Moebius in
/-- Möbius inversion of `prim_eq`.  (Reading: every rooted subtree is the dilation of a unique
one with gcd `1`.) -/
theorem bit_eq_sum_prim (hn : 0 < n) (r : ℕ) :
    bit n r = ∑ d ∈ n.divisors, prim (n / d) (r / d) := by
  have h1 : ∑ d ∈ n.divisors, prim (n / d) (r / d) =
      ∑ m ∈ n.divisors, ∑ g ∈ m.divisors, (μ g : ℤ) * bit (n / m) (r / m) := by
    simp only [prim_eq]
    rw [sum_sigma', sum_sigma']
    refine sum_bij' (fun p _ => ⟨p.1 * p.2, p.2⟩) (fun q _ => ⟨q.1 / q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, g⟩ hp
      simp only [mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hd, hn0⟩, hg, hq⟩ := hp
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0)
      have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hq)
      refine ⟨⟨?_, hn0⟩, dvd_mul_left g d, (Nat.mul_pos hd0 hg0).ne'⟩
      obtain ⟨k, hk⟩ := hg
      have : n = d * (g * k) := by rw [← hk, Nat.mul_div_cancel' hd]
      exact ⟨k, by rw [this]; ring⟩
    · rintro ⟨m, g⟩ hp
      simp only [mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hm, hn0⟩, hg, hm0⟩ := hp
      obtain ⟨k, rfl⟩ := hg
      have hg0 : 0 < g := Nat.pos_of_ne_zero (fun e => by simp [e] at hm0)
      have hk0 : 0 < k := Nat.pos_of_ne_zero (fun e => by simp [e] at hm0)
      rw [Nat.mul_div_cancel_left k hg0]
      obtain ⟨j, rfl⟩ := hm
      refine ⟨⟨⟨g * j, by ring⟩, hn0⟩, ?_, ?_⟩
      · rw [show g * k * j = k * (g * j) by ring, Nat.mul_div_cancel_left _ hk0]
        exact dvd_mul_right g j
      · rw [show g * k * j = k * (g * j) by ring, Nat.mul_div_cancel_left _ hk0]
        intro e
        rcases Nat.mul_eq_zero.mp e with e | e
        · omega
        · subst e; simp at hn0
    · rintro ⟨d, g⟩ hp
      simp only [mem_sigma, Nat.mem_divisors] at hp
      obtain ⟨-, hg, hnd⟩ := hp
      have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hnd)
      simp only [Nat.mul_div_cancel d hg0]
    · rintro ⟨m, g⟩ hp
      simp only [mem_sigma, Nat.mem_divisors] at hp
      simp only [Nat.div_mul_cancel hp.2.1]
    · rintro ⟨d, g⟩ hp
      simp only [Nat.div_div_eq_div_mul]
  rw [h1]
  have h2 : ∀ m ∈ n.divisors, ∑ g ∈ m.divisors, (μ g : ℤ) * bit (n / m) (r / m) =
      if m = 1 then bit (n / m) (r / m) else 0 := by
    intro m _
    rw [← sum_mul, sum_moebius]
    split <;> simp
  rw [sum_congr rfl h2, sum_ite_eq' n.divisors 1 fun m => bit (n / m) (r / m),
    ite_eq_left (Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩), Nat.div_one, Nat.div_one]

/-! ### Regrouping into floor counts -/

theorem regroup (N r : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, f (n / d) (r / d)) =
      ∑ b ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / b), f b (r / d) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨p.1 / p.2, p.2⟩) (fun q _ => ⟨q.1 * q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [mem_sigma, Nat.mem_divisors, mem_Icc] at hp ⊢
    obtain ⟨⟨hn1, hnN⟩, hd, -⟩ := hp
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have hmin : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hd0
    refine ⟨⟨hmin, (Nat.div_le_self _ _).trans hnN⟩, hd0, ?_⟩
    rw [Nat.le_div_iff_mul_le hmin, Nat.mul_div_cancel' hd]
    exact hnN
  · rintro ⟨b, d⟩ hp
    simp only [mem_sigma, Nat.mem_divisors, mem_Icc] at hp ⊢
    obtain ⟨⟨hb, -⟩, hd, hdN⟩ := hp
    have hmax := (Nat.le_div_iff_mul_le hb).1 hdN
    rw [Nat.mul_comm d b] at hmax
    have hpos : 0 < b * d := Nat.mul_pos hb hd
    exact ⟨⟨hpos, hmax⟩, dvd_mul_left d b, by omega⟩
  · rintro ⟨n, d⟩ hp
    simp only [mem_sigma, Nat.mem_divisors, mem_Icc] at hp
    simp only [Nat.div_mul_cancel hp.2.1]
  · rintro ⟨b, d⟩ hp
    simp only [mem_sigma, mem_Icc] at hp
    simp only [Nat.mul_div_cancel b hp.2.1]
  · intro p _
    rfl

/-- A neighbour of the root `b ≥ 2` is at distance at most `b / 2`, so `prim b s = 0` beyond. -/
theorem prim_eq_zero (hb : 2 ≤ b) (hs : b / 2 ≤ s) : prim b s = 0 := by
  unfold prim
  have h1 : ∀ g ∈ b.divisors, sub g s b b (Ico 1 b) = 1 := by
    intro g hg
    apply sub_eq_one (Nat.dvd_of_mem_divisors hg)
    intro x hx
    obtain ⟨hxI, -, hdvd⟩ := mem_filter.mp hx
    obtain ⟨hx1, hxb⟩ := mem_Ico.mp hxI
    have eq : dist b x = b - x := by unfold dist; omega
    rw [eq] at hdvd ⊢
    obtain ⟨k, hk⟩ := hdvd
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · omega
      · omega
      · omega
    have : (b - x) * 2 ≤ b := by
      calc (b - x) * 2 ≤ (b - x) * k := Nat.mul_le_mul_left _ hk2
        _ = b := hk.symm
    omega
  rw [sum_congr rfl fun g hg => by rw [h1 g hg, mul_one], sum_moebius, ite_eq_right (by omega)]

theorem prim_one (s : ℕ) : prim 1 s = 1 := by
  simp [prim, sub_fuel_succ, nexts]

/-- `prim b s` is the sum of the coefficients `c a b` with `a > s`. -/
theorem c_sum (hb : 2 ≤ b) (s : ℕ) :
    (∑ a ∈ Icc 1 (b / 2), if s < a then c a b else 0) = prim b s := by
  rw [← sum_filter]
  have he : (Icc 1 (b / 2)).filter (fun a => s < a) = Icc (s + 1) (b / 2) := by
    ext a
    simp only [mem_filter, mem_Icc]
    omega
  rw [he]
  by_cases hs : s ≤ b / 2
  · have eq := sum_Ico_sub (fun j => -prim b j) hs
    rw [prim_eq_zero hb (le_refl _), neg_zero, zero_sub, neg_neg] at eq
    rw [← eq, ← Ico_add_one_right_eq_Icc, ← sum_Ico_add (c · b) s (b / 2) 1]
    refine sum_congr rfl fun i _ => ?_
    rw [c, Nat.add_comm 1 i, Nat.add_sub_cancel]
    ring
  · rw [prim_eq_zero hb (by omega : b / 2 ≤ s), Icc_eq_empty (by omega), sum_empty]

theorem floor_count (r m a : ℕ) (ha : 0 < a) (z : ℤ) :
    (∑ d ∈ Icc 1 m, if r / d < a then z else 0) = z * ((m - r / a : ℕ) : ℤ) := by
  have he : (Icc 1 m).filter (fun d => r / d < a) = Ioc (r / a) m := by
    ext d
    simp only [mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨hd, hdm⟩, h⟩
      refine ⟨?_, hdm⟩
      rw [Nat.div_lt_iff_lt_mul hd] at h
      rw [Nat.div_lt_iff_lt_mul ha, Nat.mul_comm]
      exact h
    · rintro ⟨h, hdm⟩
      have hd : 0 < d := Nat.pos_of_ne_zero (fun e => by subst e; exact Nat.not_lt_zero _ h)
      refine ⟨⟨hd, hdm⟩, ?_⟩
      rw [Nat.div_lt_iff_lt_mul ha] at h
      rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm]
      exact h
  rw [← sum_filter, he, sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_comm]

theorem row (hb : 2 ≤ b) (r N : ℕ) :
    (∑ d ∈ Icc 1 (N / b), prim b (r / d)) =
      ∑ a ∈ Icc 1 (b / 2), c a b * ((N / b - r / a : ℕ) : ℤ) := by
  have h1 : (∑ d ∈ Icc 1 (N / b), prim b (r / d)) =
      ∑ d ∈ Icc 1 (N / b), ∑ a ∈ Icc 1 (b / 2), if r / d < a then c a b else 0 :=
    sum_congr rfl fun d _ => (c_sum hb (r / d)).symm
  rw [h1, sum_comm]
  exact sum_congr rfl fun a ha => floor_count r _ a (mem_Icc.mp ha).1 _

/-- **Exact reformulation as a signed floor expansion.** -/
theorem exact_formula (t N : ℕ) (ht : 0 < t) : (maxCard t N : ℤ) = formula t N := by
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  rw [maxCard_eq_sum_bits]
  have h1 : ∑ b ∈ Icc 1 N, sub 1 r b b (Ico 1 b) =
      ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, prim (n / d) (r / d) :=
    sum_congr rfl fun n hn => bit_eq_sum_prim (mem_Icc.mp hn).1 r
  rw [h1, regroup N r prim]
  unfold formula
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hI : Icc 1 N = insert 1 (Icc 2 N) := by
      ext x
      simp only [mem_insert, mem_Icc]
      omega
    rw [hI, sum_insert (by simp), Nat.div_one]
    congr 1
    · simp [prim_one]
    · exact sum_congr rfl fun b hb => row (mem_Icc.mp hb).1 r N

-- The statement below is the one of Formal Conjectures, character for character.  Closing it
-- with the evaluation scheme `answer` is a partial result, not a solution (see the header).
/--
Let $t\geq 1$ and $A\subseteq \{1,\ldots,N\}$ be such that whenever $a,b\in A$ with
$b-a\geq t$ we have $b-a\nmid b$. How large can $\lvert A\rvert$ be?
-/
theorem erdos_635.parts.i : (fun (t : ℕ+) (N : ℕ) ↦ maxCard t N) = erdos_635.parts.i.answer := by
  funext t N
  unfold erdos_635.parts.i.answer
  rw [← exact_formula t N t.pos, Int.toNat_natCast]

/-! ## Complements -/

/-- `maxCard` as the plain sum of the bits (the form before grouping dilations). -/
theorem maxCard_eq_sum_bit (t N : ℕ) (ht : 0 < t) :
    (maxCard t N : ℤ) = ∑ b ∈ Icc 1 N, bit b (t - 1) := by
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
  rw [maxCard_eq_sum_bits, Nat.add_sub_cancel]
  rfl

/-- Every bit is `0` or `1`. -/
theorem bit_mem (n s : ℕ) : bit n s = 0 ∨ bit n s = 1 := by
  unfold bit
  rw [sub_one_spec (by simp) (by simp)]
  have h1 : rank (s + 1) (Ico 1 n) ≤ rank (s + 1) (insert n (Ico 1 n)) :=
    mono (subset_insert _ _)
  have h2 := plus_one (s + 1) n (Ico 1 n)
  omega

open scoped ArithmeticFunction.Moebius in
/-- The coefficients are bounded: `|c(a,b)|` is at most the number of squarefree `g` dividing
both `a` and `b`.  (That this number is `2 ^ ω(gcd(a,b))` is standard and not formalised here.) -/
theorem abs_c_le (a b : ℕ) (ha : 0 < a) :
    |c a b| ≤ ((b.divisors.filter fun g => g ∣ a ∧ Squarefree g).card : ℤ) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  unfold c
  rw [Nat.add_sub_cancel, prim_eq, prim_eq, ← sum_sub_distrib, card_filter, Nat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun g hg => ?_)
  rw [← mul_sub, abs_mul, Nat.succ_div]
  by_cases hsq : Squarefree g
  · by_cases hga : g ∣ a + 1
    · rw [ite_eq_left hga, ite_eq_left ⟨hga, hsq⟩]
      have h1 := ArithmeticFunction.abs_moebius_le_one (n := g)
      have h2 : |bit (b / g) (a / g) - bit (b / g) (a / g + 1)| ≤ 1 := by
        rcases bit_mem (b / g) (a / g) with e1 | e1 <;>
          rcases bit_mem (b / g) (a / g + 1) with e2 | e2 <;> rw [e1, e2] <;> norm_num
      calc |(μ g : ℤ)| * |bit (b / g) (a / g) - bit (b / g) (a / g + 1)| ≤ 1 * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = ((1 : ℕ) : ℤ) := by norm_num
    · rw [ite_eq_right hga, ite_eq_right (fun h => hga h.1), Nat.add_zero, sub_self, abs_zero, mul_zero]
      norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, abs_zero, zero_mul]
    exact Int.natCast_nonneg _

/-- For `n ≥ 1` the bit is the increment of `maxCard` in its second argument. -/
theorem bit_eq_maxCard (n s : ℕ) :
    bit (n + 1) s = (maxCard (s + 1) (n + 1) : ℤ) - maxCard (s + 1) n :=
  bit_spec n s

open scoped ArithmeticFunction.Moebius in
/-- The coefficients in terms of the bits: a sum over `g ∣ b` with floors.  The terms with
`g ∤ a` vanish; see `c_eq_maxCard` for the form with `g ∣ gcd(a,b)`. -/
theorem c_eq (a b : ℕ) :
    c a b = ∑ g ∈ b.divisors,
      (μ g : ℤ) * (bit (b / g) ((a - 1) / g) - bit (b / g) (a / g)) := by
  unfold c
  rw [prim_eq, prim_eq, ← sum_sub_distrib]
  exact sum_congr rfl fun g _ => by ring

open scoped ArithmeticFunction.Moebius in
/-- **Canonical form: the expansion is the one every such function has.**  For `a, b ≥ 1`,
`c(a,b) = ∑_{g ∣ gcd(a,b)} μ(g) · D(a/g, b/g)`, where
`D(a,b) = [M(a,b) - M(a,b-1)] - [M(a+1,b) - M(a+1,b-1)]` is the mixed second difference of
`M = maxCard`.  So the coefficients are determined by `maxCard`; the content of the file is that
they can also be computed by the recursion `sub` without mentioning `maxCard`. -/
theorem c_eq_maxCard (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    c a b = ∑ g ∈ (Nat.gcd a b).divisors, (μ g : ℤ) *
      (((maxCard (a / g) (b / g) : ℤ) - maxCard (a / g) (b / g - 1)) -
        ((maxCard (a / g + 1) (b / g) : ℤ) - maxCard (a / g + 1) (b / g - 1))) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rw [c_eq, Nat.add_sub_cancel]
  have hsub : (Nat.gcd (a + 1) b).divisors ⊆ b.divisors :=
    Nat.divisors_subset_of_dvd hb.ne' (Nat.gcd_dvd_right _ _)
  have h0 : ∀ g ∈ b.divisors, g ∉ (Nat.gcd (a + 1) b).divisors →
      (μ g : ℤ) * (bit (b / g) (a / g) - bit (b / g) ((a + 1) / g)) = 0 := by
    intro g hg hng
    have hna : ¬ g ∣ a + 1 := fun h => hng (Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd h (Nat.dvd_of_mem_divisors hg), (Nat.gcd_pos_of_pos_right _ hb).ne'⟩)
    rw [Nat.succ_div, ite_eq_right hna, Nat.add_zero, sub_self, mul_zero]
  rw [← sum_subset hsub h0]
  refine sum_congr rfl fun g hg => ?_
  have hgd := Nat.dvd_of_mem_divisors hg
  have hga : g ∣ a + 1 := hgd.trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := hgd.trans (Nat.gcd_dvd_right _ _)
  have hg0 : 0 < g := Nat.pos_of_mem_divisors hg
  have hbg : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb hgb) hg0
  obtain ⟨n, hn⟩ : ∃ n, b / g = n + 1 := ⟨b / g - 1, by omega⟩
  rw [Nat.succ_div, ite_eq_left hga, hn, Nat.add_sub_cancel, bit_eq_maxCard, bit_eq_maxCard]

/-- The known case `t = 1`.  This is `erdos_635.variants.t_eq_one` of Formal Conjectures with its
proof (Apache-2.0), reproduced under another name so that this file can be pasted into
Formal Conjectures without a name clash; there, use the original lemma. -/
theorem maxCard_one (N : ℕ) : maxCard 1 N = (N + 1) / 2 := by
  classical
  refine le_antisymm (Finset.sup_le fun A hA => ?_) ?_
  · -- `A` has no two consecutive elements, so `a ↦ (a + 1) / 2` is injective on it.
    obtain ⟨hA, h⟩ := Finset.mem_filter.mp hA
    have hA := Finset.mem_powerset.mp hA
    calc A.card = (A.image fun a => (a + 1) / 2).card := by
          refine (Finset.card_image_of_injOn fun a ha b hb hab => ?_).symm
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact h a ha b hb (by omega) (by rw [show b - a = 1 by omega]; simp)
          · exact h b hb a ha (by omega) (by rw [show a - b = 1 by omega]; simp)
      _ ≤ (Finset.Icc 1 ((N + 1) / 2)).card := by
          refine Finset.card_le_card fun x hx => ?_
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          have := Finset.mem_Icc.mp (hA ha)
          simp only [Finset.mem_Icc]; omega
      _ = (N + 1) / 2 := by simp
  · -- The odd numbers: an even difference never divides an odd number.
    have hinj : Function.Injective fun k : ℕ => 2 * k + 1 := fun a b h => by simpa using h
    calc (N + 1) / 2 = ((Finset.range ((N + 1) / 2)).image fun k => 2 * k + 1).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      _ ≤ maxCard 1 N := by
          refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr fun x hx => ?_, ?_⟩)
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
            simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
          · simp only [IsAdmissible, Finset.mem_image]
            rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ h hd
            rw [show 2 * j + 1 - (2 * i + 1) = 2 * (j - i) by omega] at hd
            have := (dvd_mul_right 2 (j - i)).trans hd
            omega

/-- Sanity check: at `t = 1` the answer is Erdős's value `⌊(N+1)/2⌋`, for every `N`.  (Obtained
from the main theorem and the known case, not by evaluating the recursion.) -/
theorem answer_one (N : ℕ) : erdos_635.parts.i.answer 1 N = (N + 1) / 2 := by
  rw [← maxCard_one]
  exact (congrFun (congrFun erdos_635.parts.i 1) N).symm

/-- Sanity check: with no forbidden difference available (`N < 2t`) the formula gives `N`. -/
theorem formula_small (t N : ℕ) (h : N < 2 * t) : formula t N = N := by
  unfold formula
  rw [add_eq_left]
  refine sum_eq_zero fun b hb => sum_eq_zero fun a ha => ?_
  obtain ⟨hb2, hbN⟩ := mem_Icc.mp hb
  obtain ⟨ha1, hab⟩ := mem_Icc.mp ha
  have h1 : N / b ≤ (t - 1) / a := by
    rw [Nat.le_div_iff_mul_le ha1]
    have h2 : a * 2 ≤ b := by omega
    have h3 : N / b * b ≤ N := Nat.div_mul_le_self N b
    have h4 : N / b * (a * 2) ≤ N / b * b := Nat.mul_le_mul_left _ h2
    have h5 : N / b * a * 2 ≤ N := by rw [Nat.mul_assoc]; exact h4.trans h3
    omega
  rw [Nat.sub_eq_zero_of_le h1]
  simp

/-- Sanity check: with no forbidden difference available (`N < 2t`) the answer is `N`. -/
theorem answer_small (t : ℕ+) (N : ℕ) (h : N < 2 * (t : ℕ)) :
    erdos_635.parts.i.answer t N = N := by
  show (formula t N).toNat = N
  rw [formula_small t N h, Int.toNat_natCast]

/-! ### A few kernel-checked values

`decide` evaluates the bits inside the kernel (no `native_decide`), so the following are theorems.
They go through the sum of bits (`maxCard_eq_sum_bit`): the coefficients `c` involve Mathlib's
`μ`, which the kernel does not unfold, so `c` and `formula` are evaluated only by `#eval`. -/

theorem maxCard_two_eight : maxCard 2 8 = 6 := by
  have h := maxCard_eq_sum_bit 2 8 (by norm_num)
  rw [show (∑ b ∈ Icc 1 8, bit b (2 - 1)) = 6 by decide] at h
  exact_mod_cast h

theorem maxCard_two_sixteen : maxCard 2 16 = 10 := by
  have h := maxCard_eq_sum_bit 2 16 (by norm_num)
  rw [show (∑ b ∈ Icc 1 16, bit b (2 - 1)) = 10 by decide] at h
  exact_mod_cast h

theorem maxCard_six_twenty_four : maxCard 6 24 = 18 := by
  have h := maxCard_eq_sum_bit 6 24 (by norm_num)
  rw [show (∑ b ∈ Icc 1 24, bit b (6 - 1)) = 18 by decide] at h
  exact_mod_cast h

theorem answer_two_sixteen : erdos_635.parts.i.answer 2 16 = 10 :=
  (congrFun (congrFun erdos_635.parts.i 2) 16).symm.trans maxCard_two_sixteen

end Erdos635

/-! ## Replay (not part of the proof; delete this section in a pull request)

`#print axioms` for the main statements, then `#eval` of small values.  The `#eval`s run the
branching recursion in compiled code, outside the kernel: their output is a computation, not a
theorem (the only numerical values that are theorems are those of "A few kernel-checked values"
above), and the recursion is exponential (practical for `N ≲ 24`).

Note on "computable": `#print axioms` for the *definitions* `first`, `sub`, `prim`, `c`,
`formula`, `answer` also lists `Classical.choice` (last line of the output below).  It enters
through proofs stored inside Mathlib definitions and instances (`Finset.sup`, `Finset.min'`, `μ`)
and through proof arguments; the axiom list therefore says nothing about computability.  The
evidence for computability is that none of these definitions is `noncomputable`: Lean's compiler
generates code for them, which it refuses to do when `Classical.choice` is used computationally,
and `#eval` runs that code. -/

#print axioms Erdos635.erdos_635.parts.i
#print axioms Erdos635.exact_formula
#print axioms Erdos635.sub_one_spec
#print axioms Erdos635.sub_dil
#print axioms Erdos635.c_eq_maxCard
#print axioms Erdos635.abs_c_le
#print axioms Erdos635.answer_one
#print axioms Erdos635.answer_small
#print axioms Erdos635.answer_two_sixteen
#print axioms Erdos635.maxCard_six_twenty_four
#print axioms Erdos635.erdos_635.parts.i.answer

-- Nonzero coefficients `(a, b, c a b)` with `b ≤ 24`.
open Erdos635 in
#eval (List.range 25).flatMap fun b => (List.range (b + 1)).filterMap fun a =>
  if c a b ≠ 0 then some (a, b, c a b) else none

-- `answer t N` for `t = 1, …, 6` and `N = 0, …, 24`.
open Erdos635 in
#eval [1, 2, 3, 4, 5, 6].map fun t : ℕ+ =>
  (List.range 25).map fun N => erdos_635.parts.i.answer t N

-- At `t = 1` the evaluated recursion gives `⌊(N+1)/2⌋` for `N ≤ 24`.
open Erdos635 in
#eval (List.range 25).all fun N => erdos_635.parts.i.answer 1 N == (N + 1) / 2
