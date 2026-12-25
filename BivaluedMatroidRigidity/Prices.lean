/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedMatroidRigidity.Efficiency
public import BivaluedMatroidRigidity.Menu
public import Mathlib.Tactic.Positivity

/-!
# Moving between price pairs

Below `q / p = 1/3` the EF1 condition on a balanced allocation is the price-free condition
`FairHits`. Together with the price independence of efficiency and of the fixed-size
truthfulness condition, this moves a solution from one price pair to all of them. The pair
`(m + 1, m + 2)` is close enough to equality to force balance and fixed own size, which gives
the two-point test.
-/

@[expose] public section

open Finset

namespace BivaluedMatroidRigidity

variable {n m : ℕ} {P : Profile n m} {A : Alloc n m} {M : Profile n m → Alloc n m}

/-- Nobody receives more than one good beyond anybody else. -/
def Near (A : Alloc n m) : Prop := ∀ i j, (share A j).card ≤ (share A i).card + 1

/-- Envy is at most one in the number of the observer's high goods. -/
def FairHits (P : Profile n m) (A : Alloc n m) : Prop :=
  ∀ i j, highCount (P i) (share A j) ≤ highCount (P i) (share A i) + 1

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}

theorem ef1_of_fairHits (hq : 0 ≤ q) (hp : q ≤ p) (bal : Near A) (fair : FairHits P A) :
    EF1 q p P A := by
  intro i j
  have s : ((share A j).card : K) ≤ (share A i).card + 1 := by exact_mod_cast bal i j
  have h : (highCount (P i) (share A j) : K) ≤ highCount (P i) (share A i) + 1 := by
    exact_mod_cast fair i j
  have a : 0 ≤ (p - q) * (highCount (P i) (share A i) : K) :=
    mul_nonneg (sub_nonneg.mpr hp) (Nat.cast_nonneg _)
  by_cases hi : ∃ g ∈ share A j, P i g = true
  · obtain ⟨g, hg, hv⟩ := hi
    refine ⟨{g}, singleton_subset_iff.mpr hg, by simp, ?_⟩
    have ev : worth q p (P i) g = p := by simp [worth, hv]
    rw [utility_erase q p _ hg, ev, utility_eq, utility_eq]
    linear_combination
      mul_le_mul_of_nonneg_left s hq + mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp)
  have z : highCount (P i) (share A j) = 0 := by
    rw [highCount_eq_filter, card_eq_zero, filter_eq_empty_iff]
    exact fun g hg hv => hi ⟨g, hg, hv⟩
  by_cases hj : (share A j).Nonempty
  · obtain ⟨g, hg⟩ := hj
    refine ⟨{g}, singleton_subset_iff.mpr hg, by simp, ?_⟩
    have ev : worth q p (P i) g = q := by
      have f : P i g = false := Bool.eq_false_iff.mpr fun t => hi ⟨g, hg, t⟩
      simp [worth, f]
    rw [utility_erase q p _ hg, ev, utility_eq, utility_eq, z, Nat.cast_zero, mul_zero,
      add_zero]
    linear_combination mul_le_mul_of_nonneg_left s hq + a
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    rw [sdiff_empty, not_nonempty_iff_eq_empty.mp hj, utility_empty]
    exact utility_nonneg hq hp _ _

/-- The entire low-price interval, not only the limit at zero. -/
theorem ef1_iff_fairHits (hq : 0 ≤ q) (low : 3 * q < p) (bal : Near A) :
    EF1 q p P A ↔ FairHits P A := by
  have hp : q ≤ p := by linarith
  refine ⟨fun ef i j => ?_, ef1_of_fairHits hq hp bal⟩
  have g : utility q p (P i) (share A j) ≤ utility q p (P i) (share A i) + p := by
    obtain ⟨S, sub, small, hv⟩ := ef i j
    have := utility_le_of_small hq hp (P i) sub small
    linarith only [this, hv]
  by_contra! ht
  have d : (highCount (P i) (share A i) : K) + 2 ≤ highCount (P i) (share A j) := by
    exact_mod_cast (show highCount (P i) (share A i) + 2 ≤ highCount (P i) (share A j) by omega)
  have s : ((share A i).card : K) ≤ (share A j).card + 1 := by exact_mod_cast bal j i
  rw [utility_eq, utility_eq] at g
  linarith only [g, low, mul_le_mul_of_nonneg_left s hq,
    mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hp)]

/-- A balanced fixed-size solution at one price pair with `q / p < 1/3` is a solution at
every positive price pair. -/
theorem admissible_of_low (b : Balanced M) (fix : OwnSizeFixed M) (hq : 0 < q)
    (low : 3 * q < p) (ok : Admissible q p M) :
    ∀ a b : K, 0 < a → a < b → Admissible a b M := by
  intro a z ha hz
  have hp : q < p := by linarith
  exact ⟨(truthful_iff_highTruthful hz fix).mpr ((truthful_iff_highTruthful hp fix).mp ok.1),
    fun P => ef1_of_fairHits ha.le hz.le (b P)
      ((ef1_iff_fairHits hq.le low (b P)).mp (ok.2.1 P)),
    fun P => (pareto_price_free hq hp ha hz).mp (ok.2.2 P)⟩

/-- At the near-equality pair `(m + 1, m + 2)`, removing a single good, even a high one,
cannot compensate for a size advantage of two. -/
theorem near_of_ef1_top (fair : EF1 (m + 1 : K) (m + 2) P A) : Near A := by
  intro i j
  have hm : (0 : K) ≤ m := Nat.cast_nonneg _
  have hq : (0 : K) ≤ m + 1 := by linarith
  have bound : utility (m + 1 : K) (m + 2) (P i) (share A j) ≤
      utility (m + 1 : K) (m + 2) (P i) (share A i) + (m + 2) := by
    obtain ⟨S, sub, small, hv⟩ := fair i j
    have := utility_le_of_small (p := (m : K) + 2) hq (by linarith) (P i) sub small
    linarith only [this, hv]
  by_contra! e
  have inc : ((share A i).card : K) + 2 ≤ (share A j).card := by
    exact_mod_cast (show (share A i).card + 2 ≤ (share A j).card by omega)
  have t : (highCount (P i) (share A i) : K) ≤ (share A i).card :=
    Nat.cast_le.mpr (highCount_le_card _ _)
  have u : ((share A j).card : K) ≤ m :=
    Nat.cast_le.mpr (by simpa using card_le_univ (share A j))
  rw [utility_eq, utility_eq] at bound
  have d : ((m : K) + 2) - (m + 1) = 1 := by ring
  rw [d, one_mul, one_mul] at bound
  linarith only [bound, inc, t, u, mul_le_mul_of_nonneg_left inc hq,
    Nat.cast_nonneg (α := K) (highCount (P i) (share A j))]

/-- Truthfulness at the single near-equality pair already forbids own-size manipulation. No
balance assumption is needed. -/
theorem ownSizeFixed_of_truthful_top (tr : Truthful (m + 1 : K) (m + 2) M) : OwnSizeFixed M := by
  have le (P : Profile n m) (i : Fin n) (v : Report m) :
      (share (M (Function.update P i v)) i).card ≤ (share (M P) i).card := by
    have h := tr P i v
    by_contra! t
    have inc : ((share (M P) i).card : K) + 1 ≤ (share (M (Function.update P i v)) i).card := by
      exact_mod_cast (show (share (M P) i).card + 1 ≤
        (share (M (Function.update P i v)) i).card from t)
    have u : (highCount (P i) (share (M P) i) : K) ≤ m := by
      refine Nat.cast_le.mpr ((highCount_le_card _ _).trans ?_)
      simpa using card_le_univ (share (M P) i)
    have nonneg := Nat.cast_nonneg (α := K) (highCount (P i) (share (M (Function.update P i v)) i))
    have pos : 0 ≤ (m : K) + 1 := by positivity
    rw [utility_eq, utility_eq] at h
    have d : ((m : K) + 2) - (m + 1) = 1 := by ring
    rw [d, one_mul, one_mul] at h
    linarith only [h, u, nonneg, mul_le_mul_of_nonneg_left inc pos]
  intro P i t
  have h := le (Function.update P i t) i (P i)
  rw [Function.update_idem, Function.update_eq_self] at h
  exact le_antisymm (le P i t) h

/-- Two price points decide all positive price pairs, for every agent and good count. -/
theorem admissible_all_iff (M : Profile n m → Alloc n m) :
    (∀ a b : K, 0 < a → a < b → Admissible a b M) ↔
      Admissible (1 : K) 10 M ∧ Admissible (m + 1 : K) (m + 2) M := by
  have top : (0 : K) < m + 1 := by positivity
  have low : (0 : K) < 1 := zero_lt_one
  constructor
  · intro h
    exact ⟨h 1 10 low (by norm_num), h _ _ top (by linarith)⟩
  rintro ⟨l, h⟩
  have b : Balanced M := fun P => near_of_ef1_top (h.2.1 P)
  exact admissible_of_low b (ownSizeFixed_of_truthful_top h.1) low (by norm_num) l

end BivaluedMatroidRigidity
