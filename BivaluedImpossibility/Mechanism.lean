/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedMatroidRigidity.Rigidity.TwoAgent
public import BivaluedImpossibility.Rule

/-!
# From mechanisms to rules with fixed bundle sizes

A truthful and Pareto optimal two-agent mechanism gives each agent the same number of goods at
all profiles (`BivaluedMatroidRigidity.quota_rigidity`). Seen from one agent it is therefore a
`QuotaRule` (`toRule`), and for `3 q < p` EF1 says that at a profile of two equal reports the
numbers of high goods of the two bundles differ by at most one (`diagonal_fair`).
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset BivaluedMatroidRigidity

variable {m : ℕ}

/-- Agent `s` wants the goods of `A`, the other agent wants the goods of `B`. -/
def pairReport (s : Fin 2) (A B : Finset (Fin m)) : Profile 2 m :=
  fun i g => if i = s then decide (g ∈ A) else decide (g ∈ B)

theorem highSet_self (s : Fin 2) (A B : Finset (Fin m)) : highSet (pairReport s A B s) = A := by
  ext g
  simp [pairReport]

theorem highSet_other {s t : Fin 2} (ts : t ≠ s) (A B : Finset (Fin m)) :
    highSet (pairReport s A B t) = B := by
  ext g
  simp [pairReport, ts]

theorem update_self (s : Fin 2) (A A' B : Finset (Fin m)) :
    Function.update (pairReport s A B) s (pairReport s A' B s) = pairReport s A' B := by
  funext i
  by_cases h : i = s
  · subst h
    simp
  · rw [Function.update_of_ne h]
    funext g
    simp [h, pairReport]

theorem update_other {s t : Fin 2} (ts : t ≠ s) (A B B' : Finset (Fin m)) :
    Function.update (pairReport s A B) t (pairReport s A B' t) = pairReport s A B' := by
  funext i
  by_cases h : i = t
  · subst h
    simp
  · rw [Function.update_of_ne h, show i = s by omega]
    funext g
    simp [pairReport]

theorem share_other {s t : Fin 2} (ts : t ≠ s) (A : Alloc 2 m) : share A t = (share A s)ᶜ := by
  ext g
  simp only [mem_share, mem_compl]
  omega

theorem highCount_self (s : Fin 2) (A B S : Finset (Fin m)) :
    highCount (pairReport s A B s) S = (S ∩ A).card := by
  rw [highCount, highSet_self, inter_comm]

theorem highCount_other {s t : Fin 2} (ts : t ≠ s) (A B S : Finset (Fin m)) :
    highCount (pairReport s A B t) Sᶜ = (B \ S).card := by
  rw [highCount, highSet_other ts]
  congr 1
  ext g
  simp

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q p : K}

theorem high_of_utility (hp : q < p) (r : Report m) {S T : Finset (Fin m)} (c : S.card = T.card)
    (h : utility q p r S ≤ utility q p r T) : highCount r S ≤ highCount r T := by
  rw [utility_eq, utility_eq, c, add_le_add_iff_left,
    mul_le_mul_iff_right₀ (sub_pos.mpr hp), Nat.cast_le] at h
  exact h

/-- Efficiency for two agents: no bundle of the same size satisfies more wishes. -/
theorem wishes_max (hq : 0 < q) (hp : q < p) {s t : Fin 2} (ts : t ≠ s) {A B : Finset (Fin m)}
    {X : Alloc 2 m} (opt : ParetoOptimal q p (pairReport s A B) X) (S : Finset (Fin m))
    (c : S.card = (share X s).card) :
    (S ∩ A).card + (B \ S).card ≤ (share X s ∩ A).card + (B \ share X s).card := by
  let Y : Alloc 2 m := fun g => if g ∈ S then s else t
  have Ys : share Y s = S := by
    ext g
    by_cases h : g ∈ S <;> simp [Y, h, ts]
  have two : ∀ f : Fin 2 → ℕ, ∑ i, f i = f s + f t := by
    intro f
    rw [Fin.sum_univ_two]
    rcases (show s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Nat.add_comm _ _
  have same : SameSize X Y := by
    intro i
    by_cases h : i = s
    · subst h
      rw [Ys, c]
    · rw [share_other h, share_other h, Ys, card_compl, card_compl, c]
  have := (pareto_iff_highMax hq hp).mp opt Y same
  rw [two, two, share_other ts, share_other ts, Ys, highCount_self, highCount_self,
    highCount_other ts, highCount_other ts] at this
  exact this

/-- The rule for agent `s` that a truthful and Pareto optimal mechanism defines. -/
def toRule (hq : 0 < q) (hp : q < p) (M : Profile 2 m → Alloc 2 m) (tr : Truthful q p M)
    (opt : ∀ P, ParetoOptimal q p P (M P)) (s : Fin 2) (k : ℕ)
    (hk : ∀ P, (share (M P) s).card = k) : QuotaRule (Fin m) k where
  S A B := share (M (pairReport s A B)) s
  card_S A B := hk _
  mem_S A B c₁ c₂ x xA xB := by
    obtain ⟨t, ts⟩ : ∃ t : Fin 2, t ≠ s := exists_ne s
    by_contra xS
    set S := share (M (pairReport s A B)) s with hS
    have cS : S.card = k := hk _
    obtain ⟨y, yS, hy⟩ : ∃ y ∈ S, y ∉ A \ B := by
      by_contra! h
      have := card_le_card (insert_subset (mem_sdiff.mpr ⟨xA, xB⟩) h)
      rw [card_insert_of_notMem xS] at this
      omega
    have xy : x ≠ y := by rintro rfl; exact xS yS
    have ce := card_erase_add_one yS
    have x' : x ∉ S.erase y := fun h => xS (mem_of_mem_erase h)
    have l := wishes_max hq hp ts (opt (pairReport s A B)) (insert x (S.erase y))
      (by rw [card_insert_of_notMem x', ← hS]; omega)
    rw [← hS, insert_inter_of_mem xA, card_insert_of_notMem fun h => x' (mem_inter.mp h).1,
      erase_inter] at l
    have i₁ : B \ S ⊆ B \ insert x (S.erase y) := by
      intro z hz
      obtain ⟨zB, zS⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨zB, ?_⟩
      rw [mem_insert]
      rintro (rfl | h)
      · exact xB zB
      · exact zS (mem_of_mem_erase h)
    have j₁ := card_le_card i₁
    by_cases yA : y ∈ A
    · have yB : y ∈ B := by
        by_contra h
        exact hy (mem_sdiff.mpr ⟨yA, h⟩)
      have := card_erase_add_one (mem_inter.mpr ⟨yS, yA⟩)
      have i₂ : insert y (B \ S) ⊆ B \ insert x (S.erase y) :=
        insert_subset (by simp [yB, xy.symm]) i₁
      have j₂ := card_le_card i₂
      rw [card_insert_of_notMem (by simp [yS])] at j₂
      omega
    · rw [erase_eq_of_notMem fun h => yA (mem_inter.mp h).2] at l
      omega
  not_mem_S A B c₁ c₂ x xB xA := by
    obtain ⟨t, ts⟩ : ∃ t : Fin 2, t ≠ s := exists_ne s
    intro xS
    set S := share (M (pairReport s A B)) s with hS
    have cS : S.card = k := hk _
    rw [Fintype.card_fin] at c₂
    have cT : Sᶜ.card + k = m := by
      have := card_le_univ S
      rw [card_compl, Fintype.card_fin, cS]
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨y, yS, hy⟩ : ∃ y ∈ Sᶜ, y ∉ B \ A := by
      by_contra! h
      have := card_le_card (insert_subset (mem_sdiff.mpr ⟨xB, xA⟩) h)
      rw [card_insert_of_notMem (by simp [xS])] at this
      omega
    rw [mem_compl] at yS
    have xy : x ≠ y := by rintro rfl; exact yS xS
    have ce := card_erase_add_one xS
    have y' : y ∉ S.erase x := fun h => yS (mem_of_mem_erase h)
    have l := wishes_max hq hp ts (opt (pairReport s A B)) (insert y (S.erase x))
      (by rw [card_insert_of_notMem y', ← hS]; omega)
    rw [← hS] at l
    have i₁ : S ∩ A ⊆ insert y (S.erase x) ∩ A := by
      intro z hz
      obtain ⟨zS, zA⟩ := mem_inter.mp hz
      refine mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨?_, zS⟩), zA⟩
      rintro rfl
      exact xA zA
    have j₁ := card_le_card i₁
    have i₂ : insert x ((B \ S).erase y) ⊆ B \ insert y (S.erase x) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp [xB, xy]
      · obtain ⟨zy, hz⟩ := mem_erase.mp hz
        obtain ⟨zB, zS⟩ := mem_sdiff.mp hz
        simp [zB, zy, zS]
    have j₂ := card_le_card i₂
    rw [card_insert_of_notMem (by simp [xS])] at j₂
    by_cases yB : y ∈ B
    · have yA : y ∈ A := by
        by_contra h
        exact hy (mem_sdiff.mpr ⟨yB, h⟩)
      have := card_erase_add_one (mem_sdiff.mpr ⟨yB, yS⟩)
      have i₃ : insert y (S ∩ A) ⊆ insert y (S.erase x) ∩ A :=
        insert_subset (by simp [yA]) i₁
      have j₃ := card_le_card i₃
      rw [card_insert_of_notMem (by simp [yS])] at j₃
      omega
    · rw [erase_eq_of_notMem fun h => yB (mem_sdiff.mp h).1] at j₂
      omega
  truthful₀ A A' B := by
    have h := tr (pairReport s A B) s (pairReport s A' B s)
    rw [update_self] at h
    have := high_of_utility hp _ ((hk _).trans (hk _).symm) h
    rwa [highCount_self, highCount_self] at this
  truthful₁ A B B' := by
    obtain ⟨t, ts⟩ : ∃ t : Fin 2, t ≠ s := exists_ne s
    have h := tr (pairReport s A B) t (pairReport s A B' t)
    rw [update_other ts, share_other ts, share_other ts] at h
    have := high_of_utility hp _ (by rw [card_compl, card_compl, hk, hk]) h
    rwa [highCount_other ts, highCount_other ts] at this

/-- At a profile of equal reports the two bundles contain almost equally many high goods. -/
theorem diagonal_fair (hq : 0 < q) (low : 3 * q < p) {M : Profile 2 m → Alloc 2 m}
    (ok : Admissible q p M) (s : Fin 2) (A : Finset (Fin m)) :
    (share (M (pairReport s A A)) s ∩ A).card ≤ (A \ share (M (pairReport s A A)) s).card + 1 ∧
      (A \ share (M (pairReport s A A)) s).card ≤
        (share (M (pairReport s A A)) s ∩ A).card + 1 := by
  obtain ⟨t, ts⟩ : ∃ t : Fin 2, t ≠ s := exists_ne s
  have hp : q < p := by linarith
  have f := (ef1_iff_fairHits hq.le low (forced_balance hq hp ok (pairReport s A A))).mp
    (ok.2.1 (pairReport s A A))
  have e : pairReport s A A t = pairReport s A A s := by
    funext g
    simp [pairReport]
  have a := f t s
  have b := f s t
  rw [share_other ts, highCount_other ts, e, highCount_self] at a
  rw [share_other ts, ← e, highCount_other ts, e, highCount_self] at b
  exact ⟨a, b⟩

end BivaluedImpossibility
