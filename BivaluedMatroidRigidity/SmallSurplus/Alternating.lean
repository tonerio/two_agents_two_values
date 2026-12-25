/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedMatroidRigidity.Prices

/-!
# Two agents at low value zero, any number of goods

`alternatingRule` reads the goods once and remembers only who received the previous one. It is
truthful, EF1 and Pareto optimal at low value `0` for every high value `p > 0`.
-/

@[expose] public section

open Finset

namespace BivaluedMatroidRigidity

namespace Alternating

variable {m : ℕ}

/-- `1` if good `j` exists, is high for the report `v`, and goes to agent `i`. -/
def hit (v : Report m) (i : Fin 2) (P : Profile 2 m) (j : ℕ) : ℕ :=
  if h : j < m then (if v ⟨j, h⟩ = true ∧ ownerAfter P (j + 1) = i then 1 else 0) else 0

/-- High goods of `v` received by agent `i` among the first `k` goods. -/
def score (v : Report m) (i : Fin 2) (P : Profile 2 m) (k : ℕ) : ℕ :=
  ∑ j ∈ range k, hit v i P j

theorem highCount_share (v : Report m) (i : Fin 2) (P : Profile 2 m) :
    highCount v (share (alternatingRule P) i) = score v i P m := by
  unfold score
  rw [← Fin.sum_univ_eq_sum_range, highCount_eq_sum_nat]
  unfold share
  rw [sum_filter]
  refine sum_congr rfl fun g _ => ?_
  unfold hit alternatingRule
  rw [dite_eq_left g.isLt]
  by_cases a : ownerAfter P (g.val + 1) = i <;> simp [a]

theorem ownerAfter_succ (P : Profile 2 m) {k : ℕ} (h : k < m) :
    ownerAfter P (k + 1) = nextOwner (ownerAfter P k) (P 0 ⟨k, h⟩) (P 1 ⟨k, h⟩) := by
  rw [ownerAfter, dite_eq_left h]

/-- One scan step, for a deviation of agent `i`. The last term records that the truthful state
favoured `i` while the deviating state did not. -/
theorem incentive_step : ∀ (i a b : Fin 2) (u v w : Bool),
    let x := nextOwner a u v
    let y := if i = 0 then nextOwner b w v else nextOwner b u w
    let h := if i = 0 then u else v
    (if h = true ∧ y = i then 1 else 0) + (if x = i ∧ y ≠ i then 1 else 0) ≤
      (if h = true ∧ x = i then 1 else 0) + (if a = i ∧ b ≠ i then 1 else (0 : ℕ)) := by
  decide

/-- One scan step, for the envy of agent `i` towards agent `j`. -/
theorem fair_step : ∀ (i j a : Fin 2) (u v : Bool),
    let x := nextOwner a u v
    let h := if i = 0 then u else v
    i ≠ j → (if h = true ∧ x = j then 1 else 0) + (if x = i then 1 else 0) ≤
      (if h = true ∧ x = i then 1 else 0) + (if a = i then 1 else (0 : ℕ)) := by
  decide

theorem truthful_score (P : Profile 2 m) (i : Fin 2) (t : Report m) (k : ℕ) (hk : k ≤ m) :
    score (P i) i (Function.update P i t) k +
        (if ownerAfter P k = i ∧ ownerAfter (Function.update P i t) k ≠ i then 1 else 0) ≤
      score (P i) i P k := by
  induction k with
  | zero =>
    have z : ¬ (ownerAfter P 0 = i ∧ ownerAfter (Function.update P i t) 0 ≠ i) := fun h =>
      h.2 h.1
    rw [ite_eq_right z]
    simp [score]
  | succ k ih =>
    have h : k < m := hk
    have old := ih (by omega)
    have step := incentive_step i (ownerAfter P k) (ownerAfter (Function.update P i t) k)
      (P 0 ⟨k, h⟩) (P 1 ⟨k, h⟩) (t ⟨k, h⟩)
    have dev : ownerAfter (Function.update P i t) (k + 1) =
        if i = 0 then nextOwner (ownerAfter (Function.update P i t) k) (t ⟨k, h⟩) (P 1 ⟨k, h⟩)
        else nextOwner (ownerAfter (Function.update P i t) k) (P 0 ⟨k, h⟩) (t ⟨k, h⟩) := by
      rw [ownerAfter_succ _ h]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
    have own : P i ⟨k, h⟩ = if i = 0 then P 0 ⟨k, h⟩ else P 1 ⟨k, h⟩ := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
    dsimp only at step
    rw [← dev, ← own, ← ownerAfter_succ P h] at step
    have a : hit (P i) i (Function.update P i t) k =
        if P i ⟨k, h⟩ = true ∧ ownerAfter (Function.update P i t) (k + 1) = i then 1 else 0 := by
      rw [hit, dite_eq_left h]
    have b : hit (P i) i P k =
        if P i ⟨k, h⟩ = true ∧ ownerAfter P (k + 1) = i then 1 else 0 := by
      rw [hit, dite_eq_left h]
    unfold score at old ⊢
    rw [sum_range_succ, sum_range_succ, a, b]
    omega

theorem fair_score (P : Profile 2 m) (i j : Fin 2) (ne : i ≠ j) (k : ℕ) (hk : k ≤ m) :
    score (P i) j P k + (if ownerAfter P k = i then 1 else 0) ≤
      score (P i) i P k + (if (1 : Fin 2) = i then 1 else 0) := by
  induction k with
  | zero =>
    have z : ownerAfter P 0 = 1 := rfl
    simp [score, z]
  | succ k ih =>
    have h : k < m := hk
    have old := ih (by omega)
    have step := fair_step i j (ownerAfter P k) (P 0 ⟨k, h⟩) (P 1 ⟨k, h⟩) ne
    have own : P i ⟨k, h⟩ = if i = 0 then P 0 ⟨k, h⟩ else P 1 ⟨k, h⟩ := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp
    rw [← own, ← ownerAfter_succ P h] at step
    have a : hit (P i) j P k =
        if P i ⟨k, h⟩ = true ∧ ownerAfter P (k + 1) = j then 1 else 0 := by
      rw [hit, dite_eq_left h]
    have b : hit (P i) i P k =
        if P i ⟨k, h⟩ = true ∧ ownerAfter P (k + 1) = i then 1 else 0 := by
      rw [hit, dite_eq_left h]
    unfold score at old ⊢
    rw [sum_range_succ, sum_range_succ, a, b]
    omega

/-- A good that some agent values high goes to an agent who values it high. -/
theorem owner_wants (P : Profile 2 m) (g : Fin m) (i : Fin 2) (h : P i g = true) :
    P (alternatingRule P g) g = true := by
  have t : ∀ (i a : Fin 2) (u v : Bool), (if i = 0 then u else v) = true →
      (if nextOwner a u v = 0 then u else v) = true := by decide
  have eval (j : Fin 2) : (if j = 0 then P 0 g else P 1 g) = P j g := by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
  have e : alternatingRule P g = nextOwner (ownerAfter P g.val) (P 0 g) (P 1 g) :=
    ownerAfter_succ P g.isLt
  rw [e, ← eval]
  exact t i _ _ _ (by rwa [eval])

end Alternating

open Alternating

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Every good is assigned, including goods that nobody wants. -/
theorem alternatingRule_admissible (m : ℕ) (p : K) (hp : 0 < p) :
    Admissible 0 p (alternatingRule (m := m)) := by
  have value (v : Report m) (P : Profile 2 m) (i : Fin 2) :
      utility 0 p v (share (alternatingRule P) i) = p * score v i P m := by
    rw [utility_eq, highCount_share]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro P i t
    rw [value, value]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hp.le
    exact (Nat.le_add_right _ _).trans (truthful_score P i t m le_rfl)
  · intro P i j
    by_cases e : i = j
    · subst j
      exact ⟨∅, empty_subset _, by simp, by rw [sdiff_empty]⟩
    have le : highCount (P i) (share (alternatingRule P) j) ≤
        highCount (P i) (share (alternatingRule P) i) + 1 := by
      rw [highCount_share, highCount_share]
      have h := fair_score P i j e m le_rfl
      have one : (if (1 : Fin 2) = i then 1 else 0) ≤ (1 : ℕ) := by split <;> omega
      omega
    by_cases high : ∃ g ∈ share (alternatingRule P) j, P i g = true
    · obtain ⟨g, hg, hv⟩ := high
      refine ⟨{g}, singleton_subset_iff.mpr hg, by simp, ?_⟩
      have ev : worth 0 p (P i) g = p := by simp [worth, hv]
      rw [utility_erase 0 p _ hg, ev, utility_eq, utility_eq]
      have t : (highCount (P i) (share (alternatingRule P) j) : K) ≤
          highCount (P i) (share (alternatingRule P) i) + 1 := by exact_mod_cast le
      linear_combination mul_le_mul_of_nonneg_left t hp.le
    have z : highCount (P i) (share (alternatingRule P) j) = 0 := by
      rw [highCount_eq_filter, card_eq_zero, filter_eq_empty_iff]
      exact fun g hg hv => high ⟨g, hg, hv⟩
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    rw [sdiff_empty, utility_eq, z, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    exact utility_nonneg le_rfl hp.le _ _
  intro P
  exact (pareto_zero_iff hp).mpr fun g i h => owner_wants P g i h

end BivaluedMatroidRigidity
