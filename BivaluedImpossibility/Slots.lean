/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Rule
public import BivaluedImpossibility.OneSlot
public import BivaluedImpossibility.Checker

/-!
# Rules with one or two free slots

Fix all but one or two of the goods of agent `0`. The outcome at suitable reports is a stable
choice for the free slots (`one_slot`, `two_slots`). If no good is ever secured by agent `0`
(`NoRow`) and no good is ever forced on it (`NoColumn`), every one-slot problem has a dominating
3-cycle (`exists_top`) and the two-slot problems satisfy the axioms `TwoSlot`.
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

private theorem sizes {W I Z : Finset G} (hI : Disjoint I W) (hZ : Disjoint Z W)
    (IZ : Disjoint I Z) (hW : W.card ≤ k) (h : k ≤ W.card + (I ∪ Z).card) :
    ((W ∪ I) \ (W ∪ Z)ᶜ).card ≤ k ∧ ((W ∪ Z)ᶜ \ (W ∪ I)).card + k ≤ Fintype.card G := by
  have e₁ : (W ∪ I) \ (W ∪ Z)ᶜ = W := by
    ext x
    simp only [mem_sdiff, mem_union, mem_compl, not_not]
    constructor
    · rintro ⟨h | h, h' | h'⟩
      · exact h
      · exact h
      · exact h'
      · exact absurd h' (disjoint_left.mp IZ h)
    · exact fun h => ⟨Or.inl h, Or.inl h⟩
  have e₂ : (W ∪ Z)ᶜ \ (W ∪ I) = (W ∪ (I ∪ Z))ᶜ := by
    ext x
    simp only [mem_sdiff, mem_union, mem_compl]
    tauto
  have d : Disjoint W (I ∪ Z) := (disjoint_union_right.mpr ⟨hI.symm, hZ.symm⟩)
  rw [e₁, e₂, card_compl, card_union_of_disjoint d]
  have := card_le_univ (W ∪ (I ∪ Z))
  rw [card_union_of_disjoint d] at this
  omega

/-- The outcome when agent `0` holds `W`, the goods `I` are disputed and nobody wants `Z`. -/
private theorem shape {W I Z : Finset G} (hI : Disjoint I W) (hZ : Disjoint Z W)
    (IZ : Disjoint I Z) (hW : W.card ≤ k) (h : k ≤ W.card + (I ∪ Z).card) :
    W ⊆ R.S (W ∪ I) (W ∪ Z)ᶜ ∧ ∀ x ∈ R.S (W ∪ I) (W ∪ Z)ᶜ, x ∈ W ∨ x ∈ I ∪ Z := by
  obtain ⟨c₁, c₂⟩ := sizes hI hZ IZ hW h
  refine ⟨fun x hx => R.mem_S _ _ c₁ c₂ x (mem_union_left _ hx) (by simp [hx]), fun x hx => ?_⟩
  by_contra! hn
  simp only [mem_union, not_or] at hn
  exact R.not_mem_S _ _ c₁ c₂ x (by simp [hn.1, hn.2.2]) (by simp [hn.1, hn.2.1]) hx

theorem one_slot (hk : k < Fintype.card G) {U I Z : Finset G} (hU : U.card + 1 = k)
    (hI : Disjoint I U) (hZ : Disjoint Z U) (IZ : Disjoint I Z) (ne : (I ∪ Z).Nonempty) :
    ∃ g ∈ I ∪ Z, (g ∈ I → ∀ y ∈ Z, R.keeps U g y) ∧ (g ∈ Z → ∀ x ∈ I, ¬ R.keeps U x g) := by
  have pos := card_pos.mpr ne
  obtain ⟨sub, up⟩ := R.shape hI hZ IZ (by omega) (by omega)
  set S := R.S (U ∪ I) (U ∪ Z)ᶜ with hS
  have cS : S.card = k := R.card_S _ _
  obtain ⟨g, gS, gU⟩ : ∃ g ∈ S, g ∉ U := by
    by_contra! h
    have := card_le_card (show S ⊆ U from h)
    omega
  have e : insert g U = S :=
    eq_of_subset_of_card_le (insert_subset gS sub) (by rw [card_insert_of_notMem gU]; omega)
  have er : S.erase g = U := by rw [← e, erase_insert gU]
  refine ⟨g, (up g gS).resolve_left gU, fun gI y hy => ?_, fun gZ x hx => ?_⟩
  · have yU := disjoint_left.mp hZ hy
    have yS : y ∉ S := by
      rw [← e, mem_insert]
      rintro (rfl | h)
      · exact disjoint_left.mp IZ gI hy
      · exact yU h
    have := R.kept hk gS (by simp [gU, disjoint_left.mp IZ gI]) yS (by simp [hy])
    rwa [← hS, er] at this
  · have xU := disjoint_left.mp hI hx
    have xS : x ∉ S := by
      rw [← e, mem_insert]
      rintro (rfl | h)
      · exact disjoint_left.mp IZ hx gZ
      · exact xU h
    have := R.lost hk xS (mem_union_right _ hx) gS
      (by simp only [mem_union, not_or]; exact ⟨gU, fun h => disjoint_left.mp IZ h gZ⟩)
    rwa [← hS, er] at this

theorem two_slots (hk : k < Fintype.card G) {W I Z : Finset G} (hW : W.card + 2 = k)
    (hI : Disjoint I W) (hZ : Disjoint Z W) (IZ : Disjoint I Z) (two : 2 ≤ (I ∪ Z).card) :
    ∃ g ∈ I ∪ Z, ∃ h ∈ I ∪ Z, g ≠ h ∧
      (g ∈ I → ∀ y ∈ Z, y ≠ h → R.keeps (insert h W) g y) ∧
      (h ∈ I → ∀ y ∈ Z, y ≠ g → R.keeps (insert g W) h y) ∧
      (g ∈ Z → ∀ x ∈ I, x ≠ h → ¬ R.keeps (insert h W) x g) ∧
      (h ∈ Z → ∀ x ∈ I, x ≠ g → ¬ R.keeps (insert g W) x h) := by
  obtain ⟨sub, up⟩ := R.shape hI hZ IZ (by omega) (by omega)
  set S := R.S (W ∪ I) (W ∪ Z)ᶜ with hS
  have cS : S.card = k := R.card_S _ _
  have cD : (S \ W).card = 2 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  obtain ⟨g, h, gh, e⟩ := card_eq_two.mp cD
  have gD : g ∈ S \ W := e ▸ mem_insert_self _ _
  have hD : h ∈ S \ W := e ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨gS, gW⟩ := mem_sdiff.mp gD
  obtain ⟨hS', hW'⟩ := mem_sdiff.mp hD
  have mem : ∀ x, x ∈ S ↔ x = g ∨ x = h ∨ x ∈ W := by
    intro x
    constructor
    · intro hx
      by_cases xW : x ∈ W
      · exact Or.inr (Or.inr xW)
      · have : x ∈ S \ W := mem_sdiff.mpr ⟨hx, xW⟩
        rw [e, mem_insert, mem_singleton] at this
        tauto
    · rintro (rfl | rfl | h)
      · exact gS
      · exact hS'
      · exact sub h
  have eg : S.erase g = insert h W := by
    ext x
    rw [mem_erase, mem, mem_insert]
    constructor
    · tauto
    · rintro (rfl | h)
      · exact ⟨gh.symm, by tauto⟩
      · exact ⟨fun e => gW (e ▸ h), by tauto⟩
  have eh : S.erase h = insert g W := by
    ext x
    rw [mem_erase, mem, mem_insert]
    constructor
    · tauto
    · rintro (rfl | h)
      · exact ⟨gh, by tauto⟩
      · exact ⟨fun e => hW' (e ▸ h), by tauto⟩
  have win : ∀ x ∈ S, x ∉ W → x ∈ I → ∀ y ∈ Z, y ≠ g → y ≠ h → R.keeps (S.erase x) x y := by
    intro x xS xW xI y hy yg yh
    have yW := disjoint_left.mp hZ hy
    exact R.kept hk xS (by simp [xW, disjoint_left.mp IZ xI]) (by rw [mem]; tauto) (by simp [hy])
  have lose : ∀ y ∈ S, y ∉ W → y ∈ Z → ∀ x ∈ I, x ≠ g → x ≠ h → ¬ R.keeps (S.erase y) x y := by
    intro y yS yW yZ x hx xg xh
    have xW := disjoint_left.mp hI hx
    exact R.lost hk (by rw [mem]; tauto) (mem_union_right _ hx) yS
      (by simp only [mem_union, not_or]; exact ⟨yW, fun h => disjoint_left.mp IZ h yZ⟩)
  refine ⟨g, (up g gS).resolve_left gW, h, (up h hS').resolve_left hW', gh, ?_, ?_, ?_, ?_⟩
  · intro gI y hy yh
    rw [← eg]
    exact win g gS gW gI y hy (by rintro rfl; exact disjoint_left.mp IZ gI hy) yh
  · intro hI' y hy yg
    rw [← eh]
    exact win h hS' hW' hI' y hy yg (by rintro rfl; exact disjoint_left.mp IZ hI' hy)
  · intro gZ x hx xh
    rw [← eg]
    exact lose g gS gW gZ x hx (by rintro rfl; exact disjoint_left.mp IZ hx gZ) xh
  · intro hZ' x hx xg
    rw [← eh]
    exact lose h hS' hW' hZ' x hx xg (by rintro rfl; exact disjoint_left.mp IZ hx hZ')

/-- No good is secured by agent `0` when it holds `U`. -/
def NoRow (U : Finset G) : Prop := ∀ x, x ∉ U → ∃ y, y ∉ U ∧ y ≠ x ∧ ¬ R.keeps U x y

/-- No good is forced on agent `0` when it holds `U`. -/
def NoColumn (U : Finset G) : Prop := ∀ y, y ∉ U → ∃ x, x ∉ U ∧ x ≠ y ∧ R.keeps U x y

theorem noCrossing (hk : k < Fintype.card G) {U : Finset G} (hU : U.card + 1 = k) :
    NoCrossing Uᶜ (R.keeps U) := by
  intro x hx x' hx' y hy y' hy' xx xy xy' xy₁ xy₂ yy a b c d
  rw [mem_compl] at hx hx' hy hy'
  obtain ⟨g, hg, h₁, h₂⟩ := R.one_slot hk hU (I := {x, x'}) (Z := {y, y'})
    (by simp [hx, hx']) (by simp [hy, hy']) (by simp [xy.symm, xy'.symm, xy₁.symm, xy₂.symm])
    ⟨x, by simp⟩
  simp only [mem_union, mem_insert, mem_singleton] at hg h₁ h₂
  rcases hg with (rfl | rfl) | (rfl | rfl)
  · exact b (h₁ (Or.inl rfl) y' (Or.inr rfl))
  · exact c (h₁ (Or.inr rfl) y (Or.inl rfl))
  · exact h₂ (Or.inl rfl) x (Or.inl rfl) a
  · exact h₂ (Or.inr rfl) x' (Or.inr rfl) d

/-- The bits seen from a set `W` that leaves two slots free. -/
def bits (W : Finset G) (u x y : {g // g ∉ W}) : Prop := R.keeps (insert u.1 W) x.1 y.1

theorem exists_top (hk : k < Fintype.card G) {W : Finset G} (hW : W.card + 2 = k)
    (u : {g // g ∉ W}) (row : R.NoRow (insert u.1 W)) (col : R.NoColumn (insert u.1 W)) :
    ∃ a b c, IsTop (R.bits W) u a b c := by
  have hU : (insert u.1 W).card + 1 = k := by rw [card_insert_of_notMem u.2]; omega
  have ne : ((insert u.1 W)ᶜ : Finset G).Nonempty := by
    rw [← card_pos, card_compl]
    omega
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ca, lab, lbc, lca, wba, wcb, wac, rest⟩ :=
    exists_cycle ne (R.noCrossing hk hU)
      (fun x hx => by
        obtain ⟨y, hy, h⟩ := row x (mem_compl.mp hx)
        exact ⟨y, mem_compl.mpr hy, h⟩)
      (fun y hy => by
        obtain ⟨x, hx, h⟩ := col y (mem_compl.mp hy)
        exact ⟨x, mem_compl.mpr hx, h⟩)
  rw [mem_compl, mem_insert, not_or] at ha hb hc
  have q : ∀ y : {g // g ∉ W}, y ≠ u → y.1 ∈ (insert u.1 W)ᶜ := fun y hy => by
    rw [mem_compl, mem_insert, not_or]
    exact ⟨fun e => hy (Subtype.ext e), y.2⟩
  have r : ∀ (y : {g // g ∉ W}) (d : G) (hd : d ∉ W), y ≠ ⟨d, hd⟩ → y.1 ≠ d :=
    fun y d hd h e => h (Subtype.ext e)
  refine ⟨⟨a, ha.2⟩, ⟨b, hb.2⟩, ⟨c, hc.2⟩, ?_⟩
  exact
    { ua := fun e => ha.1 (congrArg Subtype.val e)
      ub := fun e => hb.1 (congrArg Subtype.val e)
      uc := fun e => hc.1 (congrArg Subtype.val e)
      ab := fun e => ab (congrArg Subtype.val e)
      bc := fun e => bc (congrArg Subtype.val e)
      ca := fun e => ca (congrArg Subtype.val e)
      lab := lab, lbc := lbc, lca := lca, wba := wba, wcb := wcb, wac := wac
      wa := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).1.1
      wb := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).1.2.1
      wc := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).1.2.2
      la := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).2.1
      lb := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).2.2.1
      lc := fun y h0 h1 h2 h3 => (rest y.1 (q y h0) (r y _ _ h1) (r y _ _ h2) (r y _ _ h3)).2.2.2 }

end QuotaRule

end BivaluedImpossibility
