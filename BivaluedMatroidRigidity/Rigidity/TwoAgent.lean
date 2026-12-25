/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedMatroidRigidity.Prices

/-!
# Two agents: truthfulness and efficiency force fixed quotas

For `0 < q < p`, a two-agent mechanism that is truthful and Pareto optimal gives each agent the
same number of goods at every profile. No fairness or symmetry assumption is used. Adding EF1
forces balance, and below `q / p = 1/3` a solution at one price pair is a solution at all.
-/

@[expose] public section

open Finset

namespace BivaluedMatroidRigidity

variable {m : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}
  {M : Profile 2 m → Alloc 2 m}

/-- The report with no high goods. -/
def blank (m : ℕ) : Report m := fun _ => false

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem utility_blank (q p : K) (S : Finset (Fin m)) :
    utility q p (blank m) S = q * S.card := by
  have z : highCount (blank m) S = 0 := by simp [highCount, highSet, blank]
  rw [utility_eq, z, Nat.cast_zero, mul_zero, add_zero]

/-- At a profile where agent `i` gets its maximal number of goods, reporting exactly those
goods returns the same allocation. -/
private theorem mark_max (hq : 0 < q) (hp : q < p) (tr : Truthful q p M)
    (i : Fin 2) (P) (mx : ∀ R, (share (M R) i).card ≤ (share (M P) i).card) :
    M (Function.update P i (bundleReport (M P) i)) = M P := by
  let Q := Function.update P i (bundleReport (M P) i)
  have a := tr Q i (P i)
  rw [show Function.update Q i (P i) = P by simp [Q],
    show Q i = bundleReport (M P) i by simp [Q], utility_bundleReport, utility_eq,
    highCount_eq_hits, highSet_bundleReport] at a
  have sz := mx Q
  have h : (share (M P) i).card ≤ hits (share (M P) i) (share (M Q) i) := by
    by_contra! bad
    have p₁ := mul_lt_mul_of_pos_left (Nat.cast_lt (α := K) |>.mpr bad) (sub_pos.mpr hp)
    have p₂ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := K) |>.mpr sz) hq.le
    linarith only [a, p₁, p₂]
  have sub : share (M P) i ⊆ share (M Q) i := by
    rw [← inter_eq_left]
    exact eq_of_subset_of_card_le inter_subset_left h
  exact share_injective (eq_of_subset_of_card_le sub sz).symm

/-- With a blank opponent, a reporter that gets at most as many goods as it marks gets only
marked goods. -/
private theorem blank_subset (hp : q < p) {P : Profile 2 m} {T V : Alloc 2 m}
    {i j : Fin 2} (ne : i ≠ j) (a : P i = bundleReport T i) (b : P j = blank m)
    (opt : ParetoOptimal q p P V) (le : (share V i).card ≤ (share T i).card) :
    share V i ⊆ share T i := by
  obtain ⟨X, sub, card⟩ := exists_subset_card_eq le
  let W : Alloc 2 m := fun g => if g ∈ X then i else j
  have wi : share W i = X := by
    ext g
    by_cases h : g ∈ X <;> simp [W, h, ne.symm]
  have eq : (share W i).card = (share V i).card := by rw [wi, card]
  have eq' : (share W j).card = (share V j).card := by
    have := total_two W i j ne
    have := total_two V i j ne
    omega
  by_contra h
  have diff : hits (share T i) (share V i) < (share V i).card :=
    lt_of_le_of_ne (hits_le _ _) fun w => h (hits_eq.mp w)
  have gain : utility q p (P i) (share V i) < utility q p (P i) (share W i) := by
    rw [a, utility_eq, utility_eq, eq, add_lt_add_iff_left, highCount_eq_hits,
      highCount_eq_hits, highSet_bundleReport, wi, hits_eq.mpr sub, card]
    exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr diff) (sub_pos.mpr hp)
  refine opt ⟨W, fun t => ?_, i, gain⟩
  by_cases ht : t = i
  · subst t
    exact gain.le
  rw [show t = j by omega, b, utility_blank, utility_blank, eq']

private theorem blank_preserves (hq : 0 < q) (hp : q < p) (tr : Truthful q p M)
    (opt : ∀ R, ParetoOptimal q p R (M R)) (i j : Fin 2) (ne : i ≠ j) (P)
    (mx : ∀ R, (share (M R) i).card ≤ (share (M P) i).card) :
    M (Function.update (Function.update P i (bundleReport (M P) i)) j (blank m)) = M P := by
  let Q := Function.update P i (bundleReport (M P) i)
  let R := Function.update Q j (blank m)
  have lock : M Q = M P := mark_max hq hp tr _ _ mx
  have sub : share (M R) i ⊆ share (M P) i :=
    blank_subset hp ne (by simp [R, Q, ne]) (by simp [R]) (opt R) (mx R)
  have opp : share (M P) j ⊆ share (M R) j := by
    intro g hg
    rw [mem_share] at hg ⊢
    by_contra t
    have e := sub (show g ∈ share (M R) i from mem_share.mpr (by omega))
    rw [mem_share, hg] at e
    exact ne e.symm
  have t := tr Q j (blank m)
  rw [lock] at t
  change utility q p (Q j) (share (M R) j) ≤ utility q p (Q j) (share (M P) j) at t
  rw [utility_eq, utility_eq] at t
  have hit : highCount (Q j) (share (M P) j) ≤ highCount (Q j) (share (M R) j) :=
    card_le_card (inter_subset_inter (Subset.refl (highSet (Q j))) opp)
  have sz : (share (M R) j).card ≤ (share (M P) j).card := by
    by_contra! bad
    linarith only [t, mul_lt_mul_of_pos_left (Nat.cast_lt (α := K) |>.mpr bad) hq,
      mul_le_mul_of_nonneg_left (Nat.cast_le (α := K) |>.mpr hit) (sub_nonneg.mpr hp.le)]
  exact share_injective (eq_of_subset_of_card_le opp sz).symm

private theorem blank_largest (hq : 0 < q) (hp : q < p) (tr : Truthful q p M)
    (opt : ∀ R, ParetoOptimal q p R (M R)) (i j : Fin 2) (ne : i ≠ j) (A) :
    (share (M A) i).card ≤ (share (M fun _ => blank m) i).card := by
  classical
  obtain ⟨P, _, mx⟩ := exists_max_image univ (fun P => (share (M P) i).card) ⟨A, mem_univ _⟩
  have top (Q) := mx Q (mem_univ _)
  have keep := blank_preserves hq hp tr opt i j ne P top
  let O : Profile 2 m := fun _ => blank m
  have g : Function.update O i (bundleReport (M P) i) =
      Function.update (Function.update P i (bundleReport (M P) i)) j (blank m) := by
    funext f
    by_cases e : f = i
    · subst f
      simp [ne]
    rw [show f = j by omega]
    simp [O, ne.symm]
  have t := tr O i (bundleReport (M P) i)
  rw [g, keep, show O i = blank m from rfl, utility_blank, utility_blank,
    mul_le_mul_iff_right₀ hq, Nat.cast_le] at t
  exact (top _).trans t

/-- Two-agent quota rigidity. No symmetry, balance or EF1 assumption; the efficiency
competitors are all complete allocations. -/
theorem quota_rigidity (hq : 0 < q) (hp : q < p) (tr : Truthful q p M)
    (opt : ∀ P, ParetoOptimal q p P (M P)) :
    ∀ P Q i, (share (M P) i).card = (share (M Q) i).card := by
  have k (P) (i : Fin 2) : (share (M P) i).card = (share (M fun _ => blank m) i).card := by
    obtain ⟨j, ne⟩ : ∃ j : Fin 2, i ≠ j := by
      by_cases h : i = 0
      · exact ⟨1, by omega⟩
      exact ⟨0, h⟩
    have := blank_largest hq hp tr opt i j ne P
    have := blank_largest hq hp tr opt j i ne.symm P
    have := total_two (M P) i j ne
    have := total_two (M fun _ => blank m) i j ne
    omega
  exact fun P Q i => (k P i).trans (k Q i).symm

theorem forced_balance (hq : 0 < q) (hp : q < p) (ok : Admissible q p M) : Balanced M := by
  let O : Profile 2 m := fun _ => blank m
  have k := quota_rigidity hq hp ok.1 ok.2.2
  intro P i j
  rw [k P O j, k P O i]
  obtain ⟨S, sub, small, h⟩ := ok.2.1 O i j
  rw [show O i = blank m from rfl, utility_blank, utility_blank,
    mul_le_mul_iff_right₀ hq, Nat.cast_le] at h
  have := card_sdiff_add_card_eq_card sub
  omega

theorem two_price_free (hq : 0 < q) (low : 3 * q < p) (ok : Admissible q p M) :
    ∀ a b : K, 0 < a → a < b → Admissible a b M := by
  have hp : q < p := by linarith
  exact admissible_of_low (forced_balance hq hp ok)
    (fun P i t => quota_rigidity hq hp ok.1 ok.2.2 (Function.update P i t) P i) hq low ok

end BivaluedMatroidRigidity
