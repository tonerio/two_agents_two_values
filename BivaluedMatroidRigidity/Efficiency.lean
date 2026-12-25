/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedMatroidRigidity.Basic

/-!
# Pareto optimality without prices

For `0 < q < p`, Pareto optimality of a complete allocation is equivalent to each of

* a cut condition (`HasCut`),
* stability at fixed bundle sizes (`Stable`),
* maximality of the total number of high goods at fixed bundle sizes (`OwnSizeHighMax`).

None of these mentions `q` or `p`, so the set of Pareto optimal allocations is the same for all
positive price pairs. At `q = 0` the condition is different: a good must go to an agent who
values it high whenever some agent does.
-/

@[expose] public section

open Finset

namespace BivaluedMatroidRigidity

variable {n m : ℕ} {P : Profile n m} {A B : Alloc n m}
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A cut certificate. Goods outside `W` sit with agents who value them high. Goods in `W` are
wanted only by marked agents `S`, and every marked agent holds only goods of `W` that it
values high. -/
def HasCut (P : Profile n m) (A : Alloc n m) : Prop :=
  ∃ (W : Fin m → Prop) (S : Fin n → Prop),
    (∀ g, ¬ W g → P (A g) g = true) ∧
    (∀ g i, W g → P i g = true → S i) ∧
    (∀ g, S (A g) → W g ∧ P (A g) g = true)

/-- With bundle sizes held fixed, no allocation weakly raises every agent's number of high
goods and strictly raises one of them. -/
def Stable (P : Profile n m) (A : Alloc n m) : Prop :=
  ∀ C : Alloc n m, SameSize A C →
    (∀ i, highCount (P i) (share A i) ≤ highCount (P i) (share C i)) →
    ∀ i, highCount (P i) (share C i) ≤ highCount (P i) (share A i)

private def EqualCounts (P : Profile n m) (A B : Alloc n m) : Prop :=
  ∀ i, (share B i).card = (share A i).card ∧
    highCount (P i) (share B i) = highCount (P i) (share A i)

/-- Exchange the owners of the goods `g` and `t`. -/
def swapAt (B : Alloc n m) (g t : Fin m) : Alloc n m :=
  fun x => if x = g then B t else if x = t then B g else B x

/-- The change of an additive quantity of agent `i` under an exchange of two owners. -/
theorem sum_share_swapAt {R : Type*} [CommRing R] (f : Fin m → R) (B : Alloc n m)
    {g t : Fin m} (h : g ≠ t) (i : Fin n) :
    (∑ x ∈ share (swapAt B g t) i, f x) - (∑ x ∈ share B i, f x) =
      (if B g = i then f t - f g else 0) + (if B t = i then f g - f t else 0) := by
  unfold share
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  let d := fun x => (if swapAt B g t x = i then f x else 0) - (if B x = i then f x else 0)
  have he : (∑ x, d x) = ∑ x ∈ ({g, t} : Finset (Fin m)), d x := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    simp only [mem_insert, mem_singleton, not_or] at hx
    simp [d, swapAt, hx.1, hx.2]
  change (∑ x, d x) = _
  rw [he, sum_pair h]
  by_cases a : B g = i <;> by_cases b : B t = i <;>
    simp [d, swapAt, h.symm, a, b] <;> ring

theorem card_share_swapAt (B : Alloc n m) {g t : Fin m} (h : g ≠ t) (i : Fin n) :
    (share (swapAt B g t) i).card = (share B i).card := by
  have e := sum_share_swapAt (fun _ => (1 : ℤ)) B h i
  simp only [sum_const, sub_self, ite_self, add_zero, nsmul_eq_mul, mul_one] at e
  exact_mod_cast sub_eq_zero.mp e

theorem highCount_share_swapAt (v : Report m) (B : Alloc n m) {g t : Fin m} (h : g ≠ t)
    (i : Fin n) :
    (highCount v (share (swapAt B g t) i) : ℤ) - highCount v (share B i) =
      (if B g = i then (if v t = true then 1 else 0) - (if v g = true then 1 else 0) else 0) +
      (if B t = i then (if v g = true then 1 else 0) - (if v t = true then 1 else 0) else 0) := by
  rw [highCount_eq_sum ℤ, highCount_eq_sum ℤ]
  exact sum_share_swapAt (fun x => if v x = true then (1 : ℤ) else 0) B h i

/-- An unwanted good can move along a high edge. The exchange either improves an agent, or
leaves the displaced good unwanted by its new owner without changing any count. -/
private theorem moveLow (hs : Stable P A) (hb : EqualCounts P A B) {g t : Fin m}
    (hg : P (B g) g = false) (ht : P (B t) g = true) :
    P (B t) t = true ∧ P (B g) t = false ∧ EqualCounts P A (swapAt B g t) := by
  have hn : B g ≠ B t := by
    intro e
    rw [e, ht] at hg
    contradiction
  have hgt : g ≠ t := fun e => hn (congrArg B e)
  have hsize : SameSize A (swapAt B g t) := fun i => by
    rw [card_share_swapAt B hgt, (hb i).1]
  have hweak : ∀ i, highCount (P i) (share A i) ≤
      highCount (P i) (share (swapAt B g t) i) := by
    intro i
    have d := highCount_share_swapAt (P i) B hgt i
    have nn : (0 : ℤ) ≤ (highCount (P i) (share (swapAt B g t) i) : ℤ) -
        highCount (P i) (share B i) := by
      rw [d]
      by_cases a : B g = i
      · subst a
        cases e : P (B g) t <;> simp [hn.symm, hg]
      by_cases b : B t = i
      · subst b
        cases e : P (B t) t <;> simp [hn, ht]
      simp [a, b]
    have := (hb i).2
    omega
  have he (i : Fin n) : highCount (P i) (share (swapAt B g t) i) =
      highCount (P i) (share B i) := by
    rw [(hb i).2]
    exact le_antisymm (hs _ hsize hweak i) (hweak i)
  have low : P (B g) t = false := by
    have d := highCount_share_swapAt (P (B g)) B hgt (B g)
    rw [he, sub_self] at d
    cases h : P (B g) t
    · rfl
    · simp [h, hn.symm, hg] at d
  have high : P (B t) t = true := by
    have d := highCount_share_swapAt (P (B t)) B hgt (B t)
    rw [he, sub_self] at d
    cases h : P (B t) t
    · simp [h, hn, ht] at d
    · rfl
  exact ⟨high, low, fun i => ⟨(card_share_swapAt B hgt i).trans (hb i).1, (he i).trans (hb i).2⟩⟩

private def Supports (P : Profile n m) (A : Alloc n m) (W : Fin m → Prop) : Prop :=
  ∀ g, W g → ∃ B : Alloc n m, EqualCounts P A B ∧
    (∀ t, ¬ W t → B t = A t) ∧ P (B g) g = false

private theorem stableCut (hs : Stable P A) : HasCut P A := by
  classical
  let W := fun g => ∃ U : Fin m → Prop, Supports P A U ∧ U g
  let S := fun i => ∃ g, W g ∧ P i g = true
  have hW : Supports P A W := by
    rintro g ⟨U, hu, hg⟩
    obtain ⟨B, hb, ho, hl⟩ := hu g hg
    exact ⟨B, hb, fun t ht => ho t fun h => ht ⟨U, hu, h⟩, hl⟩
  refine ⟨W, S, ?_, fun g _ hw hv => ⟨g, hw, hv⟩, ?_⟩
  · intro g hg
    cases e : P (A g) g with
    | true => rfl
    | false =>
      exfalso
      refine hg ⟨fun x => x = g, ?_, rfl⟩
      rintro _ rfl
      exact ⟨A, fun _ => ⟨rfl, rfl⟩, fun _ _ => rfl, e⟩
  · rintro t ⟨g, hw, hv⟩
    obtain ⟨B, hb, ho, hl⟩ := hW g hw
    constructor
    · by_contra hnt
      have ht : P (B t) g = true := by rw [ho t hnt, hv]
      obtain ⟨_, htlow, heq⟩ := moveLow hs hb hl ht
      refine hnt ⟨fun x => W x ∨ x = t, ?_, Or.inr rfl⟩
      rintro x (hx | hxt)
      · obtain ⟨C, hc, he, hlow⟩ := hW x hx
        exact ⟨C, hc, fun y h => he y fun e => h (Or.inl e), hlow⟩
      · subst x
        refine ⟨swapAt B g t, heq, ?_, ?_⟩
        · intro y hy
          have yg : y ≠ g := by
            rintro rfl
            exact hy (Or.inl hw)
          have yt : y ≠ t := fun h => hy (Or.inr h)
          simp [swapAt, yg, yt, ho y fun h => hy (Or.inl h)]
        · have tg : t ≠ g := by
            rintro rfl
            contradiction
          simp [swapAt, tg, htlow]
    · have allHigh : highCount (P (A t)) (share B (A t)) = (share B (A t)).card := by
        rw [highCount_eq_hits, hits_eq]
        intro x hx
        have h := (moveLow hs hb hl (show P (B x) g = true by rw [mem_share.mp hx, hv])).1
        rw [mem_share.mp hx] at h
        exact mem_highSet.mpr h
      rw [(hb (A t)).2, (hb (A t)).1, highCount_eq_hits, hits_eq] at allHigh
      exact mem_highSet.mp (allHigh (mem_share.mpr rfl))

private theorem stable_of_pareto {q p : K} (hp : q < p) (h : ParetoOptimal q p P A) :
    Stable P A := by
  intro C hc hw i
  by_contra! hi
  have gap : 0 < p - q := sub_pos.mpr hp
  refine h ⟨C, fun j => ?_, i, ?_⟩
  · rw [utility_eq, utility_eq, hc j]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hw j)) gap.le) _
  · rw [utility_eq, utility_eq, hc i]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hi) gap) _

private theorem stable_of_highMax (h : OwnSizeHighMax P A) : Stable P A := by
  intro C hc hw i
  by_contra! hi
  exact (not_lt_of_ge (h C hc)) (sum_lt_sum (fun j _ => hw j) ⟨i, mem_univ _, hi⟩)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- A weighted total of utilities, summed good by good. -/
theorem sum_weighted_utility (P : Profile n m) (A : Alloc n m) (q p : K) (w : Fin n → K) :
    (∑ i, w i * utility q p (P i) (share A i)) = ∑ g, w (A g) * worth q p (P (A g)) g := by
  unfold utility
  simp_rw [mul_sum]
  exact sum_share A fun i g => w i * worth q p (P i) g

private theorem pareto_of_cut {q p : K} (hq : 0 < q) (hp : q < p) (h : HasCut P A) :
    ParetoOptimal q p P A := by
  classical
  obtain ⟨W, S, outside, inside, sat⟩ := h
  let w : Fin n → K := fun i => if S i then q else p
  have pos (i : Fin n) : 0 < w i := by
    unfold w
    split <;> linarith
  have best (g : Fin m) (i : Fin n) :
      w i * worth q p (P i) g ≤ w (A g) * worth q p (P (A g)) g := by
    have vi : worth q p (P i) g ≤ p := worth_le hp.le _ _
    have wi : w i ≤ p := by
      unfold w
      split <;> linarith
    by_cases hw : W g
    · have bound : w i * worth q p (P i) g ≤ q * p := by
        cases e : P i g with
        | true => simp [w, worth, e, inside g i hw e]
        | false => simpa [worth, e, mul_comm] using mul_le_mul_of_nonneg_right wi hq.le
      apply bound.trans
      by_cases hs : S (A g)
      · simp [w, hs, worth, (sat g hs).2]
      · have hl : P (A g) g = false :=
          Bool.eq_false_iff.mpr fun e => hs (inside g _ hw e)
        simp [w, hs, worth, hl, mul_comm]
    · have hs : ¬ S (A g) := fun e => hw (sat g e).1
      have own : w (A g) * worth q p (P (A g)) g = p * p := by
        simp [w, hs, worth, outside g hw]
      rw [own]
      exact (mul_le_mul_of_nonneg_left vi (pos i).le).trans
        (mul_le_mul_of_nonneg_right wi (hq.trans hp).le)
  rintro ⟨C, hw, i, hi⟩
  have ht : (∑ j, w j * utility q p (P j) (share A j)) <
      ∑ j, w j * utility q p (P j) (share C j) :=
    sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hw j) (pos j).le)
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left hi (pos i)⟩
  rw [sum_weighted_utility, sum_weighted_utility] at ht
  exact (not_lt_of_ge (sum_le_sum fun g _ => best g (C g))) ht

private theorem sum_highCount (P : Profile n m) (A : Alloc n m) :
    (∑ i, highCount (P i) (share A i)) = ∑ g, if P (A g) g = true then 1 else 0 := by
  have h := sum_share A fun i g => if P i g = true then (1 : ℕ) else 0
  rw [← h]
  exact sum_congr rfl fun i _ => highCount_eq_sum_nat (P i) (share A i)

private theorem highMax_of_cut (h : HasCut P A) : OwnSizeHighMax P A := by
  classical
  obtain ⟨W, S, outside, inside, sat⟩ := h
  let w : Fin n → ℕ := fun i => if S i then 0 else 1
  let v := fun (i : Fin n) (g : Fin m) => if P i g = true then (1 : ℕ) else 0
  have best (g : Fin m) (i : Fin n) : v i g + w i ≤ v (A g) g + w (A g) := by
    by_cases hw : W g
    · have upper : v i g + w i ≤ 1 := by
        cases e : P i g with
        | true => simp [v, e, w, inside g _ hw e]
        | false =>
          simp only [v, e, w, Bool.false_eq_true, ite_false, zero_add]
          split <;> omega
      apply upper.trans
      by_cases hs : S (A g)
      · simp [v, (sat g hs).2, w, hs]
      · simp only [w, hs, ite_false]
        omega
    · have hs : ¬ S (A g) := fun e => hw (sat g e).1
      simp only [v, w, outside g hw, hs, ite_true, ite_false]
      split_ifs <;> omega
  intro C hc
  have sizes (D : Alloc n m) : (∑ g, w (D g)) = ∑ i, w i * (share D i).card := by
    rw [← sum_share D fun i _ => w i]
    exact sum_congr rfl fun i _ => by rw [sum_const, smul_eq_mul, mul_comm]
  have he : (∑ g, w (C g)) = ∑ g, w (A g) := by
    rw [sizes, sizes]
    exact sum_congr rfl fun i _ => by rw [hc i]
  have hle := sum_le_sum (s := univ) fun g (_ : g ∈ univ) => best g (C g)
  rw [sum_add_distrib, sum_add_distrib, he] at hle
  rw [sum_highCount, sum_highCount]
  exact Nat.le_of_add_le_add_right hle

theorem pareto_iff_cut {q p : K} (hq : 0 < q) (hp : q < p) :
    ParetoOptimal q p P A ↔ HasCut P A :=
  ⟨fun h => stableCut (stable_of_pareto hp h), pareto_of_cut hq hp⟩

theorem pareto_iff_stable {q p : K} (hq : 0 < q) (hp : q < p) :
    ParetoOptimal q p P A ↔ Stable P A :=
  ⟨stable_of_pareto hp, fun h => pareto_of_cut hq hp (stableCut h)⟩

theorem pareto_iff_highMax {q p : K} (hq : 0 < q) (hp : q < p) :
    ParetoOptimal q p P A ↔ OwnSizeHighMax P A :=
  ⟨fun h => highMax_of_cut ((pareto_iff_cut hq hp).mp h),
    fun h => pareto_of_cut hq hp (stableCut (stable_of_highMax h))⟩

theorem pareto_price_free {q p a b : K} (hq : 0 < q) (hp : q < p) (ha : 0 < a) (hb : a < b) :
    ParetoOptimal q p P A ↔ ParetoOptimal a b P A :=
  (pareto_iff_highMax hq hp).trans (pareto_iff_highMax ha hb).symm

/-- At low value zero, an allocation is Pareto optimal exactly when every good wanted by
somebody is held by an agent who wants it. -/
theorem pareto_zero_iff {p : K} (hp : 0 < p) :
    ParetoOptimal 0 p P A ↔ ∀ g i, P i g = true → P (A g) g = true := by
  have value (j : Fin n) (C : Alloc n m) :
      utility 0 p (P j) (share C j) = p * highCount (P j) (share C j) := by
    simp [utility_eq]
  constructor
  · intro h g i hg
    by_contra! hm
    let C : Alloc n m := Function.update A g i
    have ne : i ≠ A g := by
      intro e
      exact hm (e ▸ hg)
    have count (j : Fin n) : highCount (P j) (share C j) =
        highCount (P j) (share A j) + if j = i then 1 else 0 := by
      simp only [highCount_eq_sum_nat, share, sum_filter]
      rw [show (if j = i then (1 : ℕ) else 0) =
          ∑ x, if x = g ∧ j = i then 1 else 0 by
        by_cases e : j = i <;> simp [e], ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = g
      · subst x
        by_cases e : j = i
        · subst j
          simp [C, ne.symm, hg]
        by_cases f : A g = j
        · subst f
          simp [C, ne, e, hm]
        simp [C, e, f, Ne.symm e]
      simp [C, hx]
    refine h ⟨C, fun j => ?_, i, ?_⟩
    · rw [value, value, count]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_right _ _)) hp.le
    · rw [value, value, count, ite_eq_left rfl]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (Nat.lt_succ_self _)) hp
  · rintro h ⟨C, hw, i, hi⟩
    have weak (j : Fin n) : highCount (P j) (share A j) ≤ highCount (P j) (share C j) := by
      have t := hw j
      rw [value, value] at t
      exact_mod_cast le_of_mul_le_mul_left t hp
    have strict : highCount (P i) (share A i) < highCount (P i) (share C i) := by
      rw [value, value] at hi
      exact_mod_cast lt_of_mul_lt_mul_left hi hp.le
    have lt := sum_lt_sum (s := univ) (fun j _ => weak j) ⟨i, mem_univ _, strict⟩
    rw [sum_highCount, sum_highCount] at lt
    refine (not_lt_of_ge (sum_le_sum fun g _ => ?_)) lt
    cases e : P (C g) g with
    | true => simp [h g _ e]
    | false => simp

end BivaluedMatroidRigidity
