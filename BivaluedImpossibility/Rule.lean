/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

/-!
# Two-agent rules with fixed bundle sizes

`QuotaRule G k` is the combinatorial content of a truthful and Pareto optimal mechanism for two
agents and goods `G`: `S A B` is the bundle of agent `0`, always of size `k`, when agent `0`
reports the set `A` of goods and agent `1` the set `B`.

The bit `R.keeps U x y` compares two ideal bundles that differ in one good: agent `0` wants
`U ∪ {x}`, agent `1` wants agent `0` to have `U ∪ {y}`, and the bit says that `x` stays.
A bundle is *stable* at a pair of reports if no exchange of a good that both want against a good
that nobody wants can be enforced by one agent. The outcome is always stable (`kept`, `lost`),
and stability in one direction already gives a bound on the utilities (`card_le_of_kept`,
`card_le_of_lost`).
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- A truthful and efficient rule for two agents with fixed bundle sizes `k` and `|G| - k`. -/
structure QuotaRule (G : Type*) [Fintype G] [DecidableEq G] (k : ℕ) where
  /-- The bundle of agent `0`; agent `1` receives the complement. -/
  S : Finset G → Finset G → Finset G
  card_S : ∀ A B, (S A B).card = k
  mem_S : ∀ A B, (A \ B).card ≤ k → (B \ A).card + k ≤ Fintype.card G →
    ∀ x ∈ A, x ∉ B → x ∈ S A B
  not_mem_S : ∀ A B, (A \ B).card ≤ k → (B \ A).card + k ≤ Fintype.card G →
    ∀ x ∈ B, x ∉ A → x ∉ S A B
  truthful₀ : ∀ A A' B, (S A' B ∩ A).card ≤ (S A B ∩ A).card
  truthful₁ : ∀ A B B', (B \ S A B').card ≤ (B \ S A B).card

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

/-- Agent `0` keeps `x` against `y` if its ideal bundle is `U ∪ {x}` and agent `1` wants it to
have `U ∪ {y}`. -/
def keeps (U : Finset G) (x y : G) : Prop := x ∈ R.S (insert x U) (insert y U)ᶜ

theorem lock₀ (A B : Finset G) : R.S (R.S A B) B = R.S A B := by
  have h := R.truthful₀ (R.S A B) A B
  rw [inter_self, R.card_S] at h
  have sub : R.S A B ⊆ R.S (R.S A B) B := by
    have := eq_of_subset_of_card_le (inter_subset_right (s₁ := R.S (R.S A B) B)
      (s₂ := R.S A B)) (by rw [R.card_S]; exact h)
    exact inter_eq_right.mp this
  exact (eq_of_subset_of_card_le sub (by rw [R.card_S, R.card_S])).symm

theorem lock₁ (A B : Finset G) : R.S A (R.S A B)ᶜ = R.S A B := by
  have h := R.truthful₁ A (R.S A B)ᶜ B
  have e : (R.S A B)ᶜ \ R.S A B = (R.S A B)ᶜ := sdiff_eq_self_of_disjoint disjoint_compl_left
  rw [e] at h
  have sub : (R.S A B)ᶜ ⊆ (R.S A B)ᶜ \ R.S A (R.S A B)ᶜ :=
    (eq_of_subset_of_card_le sdiff_subset h).ge
  have sub' : R.S A (R.S A B)ᶜ ⊆ R.S A B := by
    intro x hx
    by_contra hn
    exact (mem_sdiff.mp (sub (mem_compl.mpr hn))).2 hx
  exact eq_of_subset_of_card_le sub' (by rw [R.card_S, R.card_S])

/-- The two possible outcomes when the ideal bundles differ in one good. -/
theorem outcome_pair {U : Finset G} (hU : U.card + 1 = k) (hk : k < Fintype.card G) {x y : G}
    (hx : x ∉ U) (hy : y ∉ U) (xy : x ≠ y) :
    R.S (insert x U) (insert y U)ᶜ = insert x U ∨ R.S (insert x U) (insert y U)ᶜ = insert y U := by
  set S' := R.S (insert x U) (insert y U)ᶜ with hS
  have e₁ : insert x U \ (insert y U)ᶜ = U := by
    ext z
    simp only [mem_sdiff, mem_insert, mem_compl, not_not]
    constructor
    · rintro ⟨rfl | h, h' | h'⟩
      · exact absurd h' xy
      · exact h'
      · exact h
      · exact h
    · exact fun h => ⟨Or.inr h, Or.inr h⟩
  have e₂ : (insert y U)ᶜ \ insert x U = (insert x (insert y U))ᶜ := by
    ext z
    simp only [mem_sdiff, mem_insert, mem_compl]
    tauto
  have c₁ : (insert x U \ (insert y U)ᶜ).card ≤ k := by rw [e₁]; omega
  have c₂ : ((insert y U)ᶜ \ insert x U).card + k ≤ Fintype.card G := by
    have : x ∉ insert y U := by simp [xy, hx]
    rw [e₂, card_compl, card_insert_of_notMem this, card_insert_of_notMem hy]
    omega
  have sub : U ⊆ S' := fun z hz => R.mem_S _ _ c₁ c₂ z (mem_insert_of_mem hz) (by simp [hz])
  have cS : S'.card = k := R.card_S _ _
  have up : ∀ z ∈ S', z = x ∨ z = y ∨ z ∈ U := by
    intro z hz
    by_contra! h
    exact R.not_mem_S _ _ c₁ c₂ z (by simp [h.2.1, h.2.2]) (by simp [h.1, h.2.2]) hz
  obtain ⟨z, hz, hzU⟩ : ∃ z ∈ S', z ∉ U := by
    by_contra! h
    have := card_le_card (show S' ⊆ U from h)
    omega
  have full : insert z U = S' :=
    eq_of_subset_of_card_le (insert_subset hz sub) (by rw [card_insert_of_notMem hzU, cS]; omega)
  rcases up z hz with rfl | rfl | h
  · exact Or.inl full.symm
  · exact Or.inr full.symm
  · exact absurd h hzU

theorem keeps_iff {U : Finset G} (hU : U.card + 1 = k) (hk : k < Fintype.card G) {x y : G}
    (hx : x ∉ U) (hy : y ∉ U) (xy : x ≠ y) :
    R.keeps U x y ↔ R.S (insert x U) (insert y U)ᶜ = insert x U := by
  constructor
  · intro h
    refine (R.outcome_pair hU hk hx hy xy).resolve_right fun e => ?_
    unfold keeps at h
    rw [e, mem_insert] at h
    exact h.elim xy hx
  · intro h
    unfold keeps
    rw [h]
    exact mem_insert_self _ _

theorem not_keeps_iff {U : Finset G} (hU : U.card + 1 = k) (hk : k < Fintype.card G) {x y : G}
    (hx : x ∉ U) (hy : y ∉ U) (xy : x ≠ y) :
    ¬ R.keeps U x y ↔ R.S (insert x U) (insert y U)ᶜ = insert y U := by
  rw [R.keeps_iff hU hk hx hy xy]
  constructor
  · exact (R.outcome_pair hU hk hx hy xy).resolve_left
  · intro h e
    rw [h] at e
    have : x ∈ insert y U := e ▸ mem_insert_self x U
    exact (mem_insert.mp this).elim xy hx

/-- A good that both agents want and agent `0` gets cannot be taken by agent `1` in exchange for
a good that nobody wants. -/
theorem kept (hk : k < Fintype.card G) {A B : Finset G} {x y : G} (hx : x ∈ R.S A B)
    (xB : x ∈ B) (hy : y ∉ R.S A B) (yB : y ∉ B) : R.keeps ((R.S A B).erase x) x y := by
  set C := R.S A B with hC
  have xy : x ≠ y := by rintro rfl; exact hy hx
  have cC : C.card = k := R.card_S _ _
  have cU := card_erase_add_one hx
  have hU : (C.erase x).card + 1 = k := by omega
  by_contra h
  rw [R.not_keeps_iff hU hk (notMem_erase _ _) (fun h => hy (mem_of_mem_erase h)) xy,
    insert_erase hx] at h
  have t := R.truthful₁ C B (insert y (C.erase x))ᶜ
  rw [h, hC, R.lock₀, ← hC] at t
  have sub : insert x (B \ C) ⊆ B \ insert y (C.erase x) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [xB, xy]
    · obtain ⟨zB, zC⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨zB, ?_⟩
      rw [mem_insert, mem_erase]
      rintro (rfl | h)
      · exact yB zB
      · exact zC h.2
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp [hx])] at c
  omega

/-- A good that both agents want and agent `1` gets cannot be taken by agent `0` in exchange for
a good that nobody wants. -/
theorem lost (hk : k < Fintype.card G) {A B : Finset G} {x y : G} (hx : x ∉ R.S A B)
    (xA : x ∈ A) (hy : y ∈ R.S A B) (yA : y ∉ A) : ¬ R.keeps ((R.S A B).erase y) x y := by
  set C := R.S A B with hC
  have xy : x ≠ y := by rintro rfl; exact hx hy
  have cC : C.card = k := R.card_S _ _
  have cU := card_erase_add_one hy
  have hU : (C.erase y).card + 1 = k := by omega
  intro h
  rw [R.keeps_iff hU hk (fun h => hx (mem_of_mem_erase h)) (notMem_erase _ _) xy,
    insert_erase hy] at h
  have t := R.truthful₀ A (insert x (C.erase y)) Cᶜ
  rw [h, hC, R.lock₁, ← hC] at t
  have sub : insert x (C ∩ A) ⊆ insert x (C.erase y) ∩ A := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [xA]
    · obtain ⟨zC, zA⟩ := mem_inter.mp hz
      refine mem_inter.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨?_, zC⟩), zA⟩
      rintro rfl
      exact yA zA
  have c := card_le_card sub
  rw [card_insert_of_notMem (by simp [hx])] at c
  omega

/-- If agent `1` cannot take any good out of `C` by a single exchange, then agent `0` gets at
least as many of its goods as in `C`. -/
theorem card_le_of_kept (hk : k < Fintype.card G) {A B C : Finset G} (hC : C.card = k)
    (h₀ : ∀ x ∈ A, x ∉ B → x ∈ C) (h₁ : ∀ x ∈ C, x ∈ A ∨ x ∉ B)
    (st : ∀ x ∈ C, x ∈ A → x ∈ B → ∀ y, y ∉ C → y ∉ A → y ∉ B → R.keeps (C.erase x) x y) :
    (C ∩ A).card ≤ (R.S A B ∩ A).card := by
  have nC : (univ \ C).card + k = Fintype.card G := by
    have := card_sdiff_add_card_eq_card (subset_univ C)
    rwa [hC, card_univ] at this
  have key : R.S C B = C := by
    by_contra ne
    obtain ⟨x, xC, xS⟩ : ∃ x ∈ C, x ∉ R.S C B := by
      by_contra! h
      exact ne (eq_of_subset_of_card_le h (by rw [R.card_S, hC])).symm
    have c₁ : (C \ B).card ≤ k := hC ▸ card_le_card sdiff_subset
    have c₂ : (B \ C).card + k ≤ Fintype.card G := by
      have := card_le_card (sdiff_subset_sdiff (subset_univ B) (subset_refl C))
      omega
    have xB : x ∈ B := by
      by_contra h
      exact xS (R.mem_S _ _ c₁ c₂ x xC h)
    have xA : x ∈ A := (h₁ x xC).resolve_right (not_not.mpr xB)
    -- agent `1` wants only `x` besides the goods outside `C`
    set B₁ := insert x (B \ C) with hB₁
    have xD : x ∉ B \ C := by simp [xC]
    have none₁ : ∀ z ∈ B₁, z ∉ R.S C B₁ := by
      have t := R.truthful₁ C B₁ B
      have e : B₁ \ R.S C B = B₁ := by
        refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun z hz => ?_)
        rcases mem_insert.mp hz with rfl | hz
        · exact xS
        · obtain ⟨a, b⟩ := mem_sdiff.mp hz
          exact R.not_mem_S _ _ c₁ c₂ z a b
      rw [e] at t
      have := eq_of_subset_of_card_le sdiff_subset t
      intro z hz
      exact (mem_sdiff.mp (this.ge hz)).2
    have d₁ : (C \ B₁).card ≤ k := hC ▸ card_le_card sdiff_subset
    have d₂ : (B₁ \ C).card + k ≤ Fintype.card G := by
      have := card_le_card (sdiff_subset_sdiff (subset_univ B₁) (subset_refl C))
      omega
    have sub : C.erase x ⊆ R.S C B₁ := by
      intro z hz
      obtain ⟨zx, zC⟩ := mem_erase.mp hz
      exact R.mem_S _ _ d₁ d₂ z zC (by simp [hB₁, zx, zC])
    have cE := card_erase_add_one xC
    obtain ⟨y, yS, yE⟩ : ∃ y ∈ R.S C B₁, y ∉ C.erase x := by
      by_contra! h
      have := card_le_card (show R.S C B₁ ⊆ C.erase x from h)
      rw [R.card_S] at this
      omega
    have xS₁ : x ∉ R.S C B₁ := none₁ x (mem_insert_self _ _)
    have yx : y ≠ x := by rintro rfl; exact xS₁ yS
    have yC : y ∉ C := fun h => yE (mem_erase.mpr ⟨yx, h⟩)
    have yB₁ : y ∉ B₁ := fun h => none₁ y h yS
    have yB : y ∉ B := fun h => yB₁ (mem_insert_of_mem (mem_sdiff.mpr ⟨h, yC⟩))
    have yA : y ∉ A := fun h => yC (h₀ y h yB)
    have e : R.S C B₁ = insert y (C.erase x) :=
      (eq_of_subset_of_card_le (insert_subset yS sub)
        (by rw [card_insert_of_notMem yE, R.card_S]; omega)).symm
    have l := R.lost hk xS₁ xC yS yC
    rw [e, erase_insert yE] at l
    exact l (st x xC xA xB y yC yA yB)
  have := R.truthful₀ A C B
  rwa [key] at this

/-- If agent `0` cannot take any good into `C` by a single exchange, then agent `1` gets at least
as many of its goods as in the complement of `C`. -/
theorem card_le_of_lost (hk : k < Fintype.card G) {A B C : Finset G} (hC : C.card = k)
    (h₀ : ∀ x ∈ A, x ∉ B → x ∈ C) (h₁ : ∀ x ∈ C, x ∈ A ∨ x ∉ B)
    (st : ∀ x, x ∉ C → x ∈ A → x ∈ B → ∀ y ∈ C, y ∉ A → y ∉ B → ¬ R.keeps (C.erase y) x y) :
    (B \ C).card ≤ (B \ R.S A B).card := by
  have nC : Cᶜ.card + k = Fintype.card G := by
    rw [card_compl, hC]
    omega
  have key : R.S A Cᶜ = C := by
    by_contra ne
    obtain ⟨x, xS, xC⟩ : ∃ x ∈ R.S A Cᶜ, x ∉ C := by
      by_contra! h
      exact ne (eq_of_subset_of_card_le h (by rw [R.card_S, hC]))
    have c₁ : (A \ Cᶜ).card ≤ k := by
      rw [← hC]
      exact card_le_card fun z hz => by simpa using (mem_sdiff.mp hz).2
    have c₂ : (Cᶜ \ A).card + k ≤ Fintype.card G := by
      have := card_le_card (sdiff_subset (s := Cᶜ) (t := A))
      omega
    have xA : x ∈ A := by
      by_contra h
      exact R.not_mem_S _ _ c₁ c₂ x (mem_compl.mpr xC) h xS
    have xB : x ∈ B := by
      by_contra h
      exact xC (h₀ x xA h)
    -- agent `0` wants only `x` besides its goods in `C`
    set A₁ := insert x (A ∩ C) with hA₁
    have all₁ : A₁ ⊆ R.S A₁ Cᶜ := by
      have t := R.truthful₀ A₁ A Cᶜ
      have e : A₁ ⊆ R.S A Cᶜ := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact xS
        · obtain ⟨a, b⟩ := mem_inter.mp hz
          exact R.mem_S _ _ c₁ c₂ z a (by simp [b])
      rw [inter_eq_right.mpr e] at t
      exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right t)
    have d₁ : (A₁ \ Cᶜ).card ≤ k := by
      rw [← hC]
      exact card_le_card fun z hz => by simpa using (mem_sdiff.mp hz).2
    have d₂ : (Cᶜ \ A₁).card + k ≤ Fintype.card G := by
      have := card_le_card (sdiff_subset (s := Cᶜ) (t := A₁))
      omega
    have xS₁ : x ∈ R.S A₁ Cᶜ := all₁ (mem_insert_self _ _)
    have sub : (R.S A₁ Cᶜ).erase x ⊆ C := by
      intro z hz
      obtain ⟨zx, zS⟩ := mem_erase.mp hz
      by_contra zC
      exact R.not_mem_S _ _ d₁ d₂ z (mem_compl.mpr zC) (by simp [hA₁, zx, zC]) zS
    have cE := card_erase_add_one xS₁
    rw [R.card_S] at cE
    obtain ⟨y, yC, yE⟩ : ∃ y ∈ C, y ∉ (R.S A₁ Cᶜ).erase x := by
      by_contra! h
      have := card_le_card (show C ⊆ (R.S A₁ Cᶜ).erase x from h)
      omega
    have yx : y ≠ x := by rintro rfl; exact xC yC
    have yS : y ∉ R.S A₁ Cᶜ := fun h => yE (mem_erase.mpr ⟨yx, h⟩)
    have yA : y ∉ A := fun h => yS (all₁ (mem_insert_of_mem (mem_inter.mpr ⟨h, yC⟩)))
    have yB : y ∉ B := (h₁ y yC).resolve_left yA
    have e : (R.S A₁ Cᶜ).erase x = C.erase y := by
      refine eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨?_, sub hz⟩) ?_
      · rintro rfl
        exact yE hz
      · have := card_erase_add_one yC
        omega
    have l := R.kept hk xS₁ (mem_compl.mpr xC) yS (by simpa using yC)
    rw [e] at l
    exact st x xC xA xB y yC yA yB l
  have := R.truthful₁ A B Cᶜ
  rwa [key] at this

/-- A bundle that agent `1` cannot improve and a bundle that agent `0` cannot improve, at the
same reports, together do not satisfy more wishes than there are. -/
theorem level (hk : k < Fintype.card G) {A B C D : Finset G} (hC : C.card = k) (hD : D.card = k)
    (c₀ : ∀ x ∈ A, x ∉ B → x ∈ C) (c₁ : ∀ x ∈ C, x ∈ A ∨ x ∉ B)
    (d₀ : ∀ x ∈ A, x ∉ B → x ∈ D) (d₁ : ∀ x ∈ D, x ∈ A ∨ x ∉ B)
    (sC : ∀ x ∈ C, x ∈ A → x ∈ B → ∀ y, y ∉ C → y ∉ A → y ∉ B → R.keeps (C.erase x) x y)
    (sD : ∀ x, x ∉ D → x ∈ A → x ∈ B → ∀ y ∈ D, y ∉ A → y ∉ B → ¬ R.keeps (D.erase y) x y) :
    (C ∩ A).card + (B \ D).card ≤ (A ∪ B).card := by
  have a := R.card_le_of_kept hk hC c₀ c₁ sC
  have b := R.card_le_of_lost hk hD d₀ d₁ sD
  have dis : Disjoint (R.S A B ∩ A) (B \ R.S A B) :=
    disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp hx').2 (mem_inter.mp hx).1
  have sub : (R.S A B ∩ A) ∪ (B \ R.S A B) ⊆ A ∪ B := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_union_left _ (mem_inter.mp h).2
    · exact mem_union_right _ (mem_sdiff.mp h).1
  have := card_le_card sub
  rw [card_union_of_disjoint dis] at this
  omega

end QuotaRule

end BivaluedImpossibility
