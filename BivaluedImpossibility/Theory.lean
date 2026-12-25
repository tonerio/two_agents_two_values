/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Slots

/-!
# The two-slot theory of a rule

If agent `0` holds all but two of its goods and no one-slot problem over these goods has a
secured or a forced good, the bits of the rule satisfy `TwoSlot`.
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k) {W : Finset G}

theorem bits_sad (hk : k < Fintype.card G) (hW : W.card + 2 = k) (u x x' y y' : {g // g ∉ W})
    (xu : x ≠ u) (xu' : x' ≠ u) (yu : y ≠ u) (yu' : y' ≠ u) (xy : x ≠ y) (xy' : x ≠ y')
    (xy₁ : x' ≠ y) (xy₂ : x' ≠ y')
    (a : ¬ R.bits W u x y ∨ ¬ R.bits W u x y') (b : ¬ R.bits W u x' y ∨ ¬ R.bits W u x' y')
    (c : R.bits W u x y ∨ R.bits W u x' y) (d : R.bits W u x y' ∨ R.bits W u x' y') : False := by
  have hU : (insert u.1 W).card + 1 = k := by rw [card_insert_of_notMem u.2]; omega
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  obtain ⟨g, hg, h₁, h₂⟩ := R.one_slot hk hU (I := {x.1, x'.1}) (Z := {y.1, y'.1})
    (by simp [x.2, x'.2, (v xu).symm, (v xu').symm])
    (by simp [y.2, y'.2, (v yu).symm, (v yu').symm])
    (by simp [(v xy).symm, (v xy').symm, (v xy₁).symm, (v xy₂).symm]) ⟨x.1, by simp⟩
  simp only [mem_union, mem_insert, mem_singleton] at hg h₁ h₂
  unfold bits at a b c d
  rcases hg with (rfl | rfl) | (rfl | rfl)
  · exact a.elim (fun h => h (h₁ (Or.inl rfl) y (Or.inl rfl)))
      fun h => h (h₁ (Or.inl rfl) y' (Or.inr rfl))
  · exact b.elim (fun h => h (h₁ (Or.inr rfl) y (Or.inl rfl)))
      fun h => h (h₁ (Or.inr rfl) y' (Or.inr rfl))
  · exact c.elim (h₂ (Or.inl rfl) x (Or.inl rfl)) (h₂ (Or.inl rfl) x' (Or.inr rfl))
  · exact d.elim (h₂ (Or.inr rfl) x (Or.inl rfl)) (h₂ (Or.inr rfl) x' (Or.inr rfl))

/-- `two_slots` in terms of the bits, for four goods. -/
theorem stable_pair (hk : k < Fintype.card G) (hW : W.card + 2 = k)
    (I Z : Finset {g // g ∉ W}) (IZ : Disjoint I Z) (two : 2 ≤ (I ∪ Z).card) :
    ∃ g ∈ I ∪ Z, ∃ h ∈ I ∪ Z, g ≠ h ∧
      (g ∈ I → ∀ y ∈ Z, y ≠ h → R.bits W h g y) ∧ (h ∈ I → ∀ y ∈ Z, y ≠ g → R.bits W g h y) ∧
      (g ∈ Z → ∀ x ∈ I, x ≠ h → ¬ R.bits W h x g) ∧
      (h ∈ Z → ∀ x ∈ I, x ≠ g → ¬ R.bits W g x h) := by
  let f : {g // g ∉ W} ↪ G := Function.Embedding.subtype _
  have dis : ∀ J : Finset {g // g ∉ W}, Disjoint (J.map f) W := by
    intro J
    refine disjoint_left.mpr fun x hx => ?_
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := mem_map.mp hx
    exact hy
  have m : ∀ (J : Finset {g // g ∉ W}) (x : {g // g ∉ W}), x.1 ∈ J.map f ↔ x ∈ J :=
    fun J x => mem_map' f
  obtain ⟨g', hg', h', hh', gh, c₁, c₂, c₃, c₄⟩ := R.two_slots hk hW (dis I) (dis Z)
    ((disjoint_map f).mpr IZ) (by rwa [← map_union, card_map])
  rw [← map_union] at hg' hh'
  obtain ⟨g, hg, rfl⟩ := mem_map.mp hg'
  obtain ⟨h, hh, rfl⟩ := mem_map.mp hh'
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  refine ⟨g, hg, h, hh, fun e => gh (by rw [e]), ?_, ?_, ?_, ?_⟩
  · exact fun gI y hy yh => c₁ ((m I g).mpr gI) y.1 ((m Z y).mpr hy) (v yh)
  · exact fun hI y hy yg => c₂ ((m I h).mpr hI) y.1 ((m Z y).mpr hy) (v yg)
  · exact fun gZ x hx xh => c₃ ((m Z g).mpr gZ) x.1 ((m I x).mpr hx) (v xh)
  · exact fun hZ x hx xg => c₄ ((m Z h).mpr hZ) x.1 ((m I x).mpr hx) (v xg)

theorem bits_e13 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (x a b c : {g // g ∉ W})
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : ¬ R.bits W a x b ∨ ¬ R.bits W a x c) (q : ¬ R.bits W b x a ∨ ¬ R.bits W b x c)
    (r : ¬ R.bits W c x a ∨ ¬ R.bits W c x b) (i : R.bits W a x b ∨ R.bits W b x a)
    (j : R.bits W a x c ∨ R.bits W c x a) (l : R.bits W b x c ∨ R.bits W c x b) : False := by
  obtain ⟨g, hg, h, hh, gh, c₁, c₂, c₃, c₄⟩ := R.stable_pair hk hW {x} {a, b, c}
    (by simp [xa, xb, xc]) (by
      rw [singleton_union, card_insert_of_notMem (by simp [xa, xb, xc]),
        card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
      omega)
  simp only [mem_union, mem_singleton, mem_insert, forall_eq, forall_eq_or_imp] at hg hh c₁ c₂ c₃ c₄
  rcases hg with rfl | rfl | rfl | rfl <;> rcases hh with rfl | rfl | rfl | rfl <;>
    simp_all [Ne.symm]

theorem bits_e31 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (y a b c : {g // g ∉ W})
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : R.bits W a b y ∨ R.bits W a c y) (q : R.bits W b a y ∨ R.bits W b c y)
    (r : R.bits W c a y ∨ R.bits W c b y) (i : ¬ R.bits W a b y ∨ ¬ R.bits W b a y)
    (j : ¬ R.bits W a c y ∨ ¬ R.bits W c a y) (l : ¬ R.bits W b c y ∨ ¬ R.bits W c b y) :
    False := by
  obtain ⟨g, hg, h, hh, gh, c₁, c₂, c₃, c₄⟩ := R.stable_pair hk hW {a, b, c} {y}
    (by simp [ya, yb, yc]) (by
      rw [union_comm, singleton_union, card_insert_of_notMem (by simp [ya, yb, yc]),
        card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
      omega)
  simp only [mem_union, mem_singleton, mem_insert, forall_eq, forall_eq_or_imp] at hg hh c₁ c₂ c₃ c₄
  rcases hg with (rfl | rfl | rfl) | rfl <;> rcases hh with (rfl | rfl | rfl) | rfl <;>
    simp_all [Ne.symm]

theorem bits_e22 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (x x' y y' : {g // g ∉ W})
    (xx : x ≠ x') (xy : x ≠ y) (xy' : x ≠ y') (xy₁ : x' ≠ y) (xy₂ : x' ≠ y') (yy : y ≠ y')
    (p : ¬ R.bits W x x' y ∨ ¬ R.bits W x x' y' ∨ ¬ R.bits W x' x y ∨ ¬ R.bits W x' x y')
    (q : R.bits W y x y' ∨ R.bits W y x' y' ∨ R.bits W y' x y ∨ R.bits W y' x' y)
    (i : ¬ R.bits W y x y' ∨ R.bits W x x' y) (j : ¬ R.bits W y' x y ∨ R.bits W x x' y')
    (l : ¬ R.bits W y x' y' ∨ R.bits W x' x y) (m : ¬ R.bits W y' x' y ∨ R.bits W x' x y') :
    False := by
  obtain ⟨g, hg, h, hh, gh, c₁, c₂, c₃, c₄⟩ := R.stable_pair hk hW {x, x'} {y, y'}
    (by simp [xy.symm, xy'.symm, xy₁.symm, xy₂.symm])
    ((card_pair xx).ge.trans (card_le_card subset_union_left))
  simp only [mem_union, mem_singleton, mem_insert, forall_eq, forall_eq_or_imp] at hg hh c₁ c₂ c₃ c₄
  rcases hg with (rfl | rfl) | (rfl | rfl) <;> rcases hh with (rfl | rfl) | (rfl | rfl) <;>
    simp_all [Ne.symm]

theorem bits_un1 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (x a b c : {g // g ∉ W})
    (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : R.bits W c x a) (q : R.bits W c x b) (r : ¬ R.bits W a x b) (t : ¬ R.bits W b x a) :
    False := by
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  obtain ⟨x, hx⟩ := x
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := c
  replace xa := v xa
  replace xb := v xb
  replace xc := v xc
  replace ab := v ab
  replace ac := v ac
  replace bc := v bc
  dsimp only at xa xb xc ab ac bc
  simp only [bits] at p q r t
  have cC : (insert x (insert c W)).card = k := by
    rw [card_insert_of_notMem (by simp [xc, hx]), card_insert_of_notMem hc]; omega
  have cD : (insert a (insert b W)).card = k := by
    rw [card_insert_of_notMem (by simp [ab, ha]), card_insert_of_notMem hb]; omega
  have cV : (insert a (insert b (insert c W))).card = k + 1 := by
    rw [card_insert_of_notMem (by simp [ab, ac, ha]), card_insert_of_notMem (by simp [bc, hb]),
      card_insert_of_notMem hc]
    omega
  have e₁ : (insert x (insert c W)).erase x = insert c W := erase_insert (by simp [xc, hx])
  have e₂ : (insert a (insert b W)).erase a = insert b W := erase_insert (by simp [ab, ha])
  have e₃ : (insert a (insert b W)).erase b = insert a W := by
    rw [insert_comm, erase_insert (by simp [ab.symm, hb])]
  have l := R.level hk (A := insert x W) (B := (insert a (insert b (insert c W)))ᶜ) cC cD
    (fun y hy hy' => by simp at hy hy' ⊢; tauto) (fun y hy => by simp at hy ⊢; tauto)
    (fun y hy hy' => by simp at hy hy' ⊢; grind) (fun y hy => by simp at hy ⊢; tauto)
    (fun y _ hyA hyB z hzC hzA hzB => by
      have : y = x := by simp at hyA hyB; tauto
      subst this
      have : z = a ∨ z = b := by simp at hzC hzB; tauto
      rw [e₁]
      rcases this with rfl | rfl
      · exact p
      · exact q)
    (fun y _ hyA hyB z hzD hzA hzB => by
      have : y = x := by simp at hyA hyB; tauto
      subst this
      have : z = a ∨ z = b := by simp at hzD hzA; tauto
      rcases this with rfl | rfl
      · rw [e₂]; exact t
      · rw [e₃]; exact r)
  have i₁ : insert x W ⊆ insert x (insert c W) ∩ insert x W :=
    subset_inter (insert_subset_insert _ (subset_insert _ _)) (subset_refl _)
  have i₂ : (insert a (insert b (insert c W)))ᶜ ⊆
      (insert a (insert b (insert c W)))ᶜ \ insert a (insert b W) := by
    intro y hy
    simp at hy ⊢
    tauto
  have i₃ : insert x W ∪ (insert a (insert b (insert c W)))ᶜ ⊆ {a, b, c}ᶜ := by
    intro y hy
    simp at hy ⊢
    grind
  have j₁ := card_le_card i₁
  have j₂ := card_le_card i₂
  have j₃ := card_le_card i₃
  have c₃ : ({a, b, c} : Finset G).card = 3 := by
    rw [card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
  have u₃ := card_le_univ ({a, b, c} : Finset G)
  have uV := card_le_univ (insert a (insert b (insert c W)))
  rw [card_insert_of_notMem hx] at j₁
  rw [card_compl, cV] at j₂
  rw [card_compl, c₃] at j₃
  omega

theorem bits_un3 (hk : k < Fintype.card G) (hW : W.card + 2 = k) (y a b c : {g // g ∉ W})
    (ya : y ≠ a) (yb : y ≠ b) (yc : y ≠ c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (p : R.bits W a b y) (q : R.bits W b a y) (r : ¬ R.bits W c a y) (t : ¬ R.bits W c b y) :
    False := by
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  obtain ⟨y, hy⟩ := y
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain ⟨c, hc⟩ := c
  replace ya := v ya
  replace yb := v yb
  replace yc := v yc
  replace ab := v ab
  replace ac := v ac
  replace bc := v bc
  dsimp only at ya yb yc ab ac bc
  simp only [bits] at p q r t
  have cC : (insert a (insert b W)).card = k := by
    rw [card_insert_of_notMem (by simp [ab, ha]), card_insert_of_notMem hb]; omega
  have cD : (insert y (insert c W)).card = k := by
    rw [card_insert_of_notMem (by simp [yc, hy]), card_insert_of_notMem hc]; omega
  have cB : (insert y W).card + 1 = k := by rw [card_insert_of_notMem hy]; omega
  have e₁ : (insert a (insert b W)).erase a = insert b W := erase_insert (by simp [ab, ha])
  have e₂ : (insert a (insert b W)).erase b = insert a W := by
    rw [insert_comm, erase_insert (by simp [ab.symm, hb])]
  have e₃ : (insert y (insert c W)).erase y = insert c W := erase_insert (by simp [yc, hy])
  have l := R.level hk (A := insert a (insert b (insert c W))) (B := (insert y W)ᶜ) cC cD
    (fun z hz hz' => by simp at hz hz' ⊢; grind) (fun z hz => by simp at hz ⊢; tauto)
    (fun z hz hz' => by simp at hz hz' ⊢; grind) (fun z hz => by simp at hz ⊢; tauto)
    (fun z hzC hzA hzB t' ht hA hB => by
      have : t' = y := by simp at hA hB; tauto
      subst this
      have : z = a ∨ z = b := by simp at hzC hzB; tauto
      rcases this with rfl | rfl
      · rw [e₁]; exact q
      · rw [e₂]; exact p)
    (fun z hzD hzA hzB t' ht hA hB => by
      have : t' = y := by simp at hA hB; tauto
      subst this
      have : z = a ∨ z = b := by simp at hzA hzD; tauto
      rw [e₃]
      rcases this with rfl | rfl
      · exact r
      · exact t)
  have i₁ : insert a (insert b W) ⊆ insert a (insert b W) ∩ insert a (insert b (insert c W)) := by
    intro z hz
    simp at hz ⊢
    tauto
  have i₂ : ((insert y W)ᶜ).erase c ⊆ (insert y W)ᶜ \ insert y (insert c W) := by
    intro z hz
    simp at hz ⊢
    tauto
  have i₃ : insert a (insert b (insert c W)) ∪ (insert y W)ᶜ ⊆ {y}ᶜ := by
    intro z hz
    simp at hz ⊢
    grind
  have j₁ := card_le_card i₁
  have j₂ := card_le_card i₂
  have j₃ := card_le_card i₃
  have hc' : c ∈ (insert y W)ᶜ := by simp [yc.symm, hc]
  have uB := card_le_univ (insert y W)
  rw [cC] at j₁
  rw [card_erase_of_mem hc', card_compl] at j₂
  rw [card_compl, card_singleton] at j₃
  omega

/-- The two-slot theory of a rule. -/
def twoSlot (hk : k < Fintype.card G) (hW : W.card + 2 = k)
    (row : ∀ u, u ∉ W → R.NoRow (insert u W)) (col : ∀ u, u ∉ W → R.NoColumn (insert u W)) :
    TwoSlot {g // g ∉ W} none where
  β := R.bits W
  sad := fun u x x' y y' xu xu' yu yu' _ xy xy' xy₁ xy₂ _ a b c d =>
    R.bits_sad hk hW u x x' y y' xu xu' yu yu' xy xy' xy₁ xy₂ a b c d
  e13 := R.bits_e13 hk hW
  e31 := R.bits_e31 hk hW
  e22 := R.bits_e22 hk hW
  un1 := R.bits_un1 hk hW
  un3 := R.bits_un3 hk hW
  top := fun u => Or.inl (R.exists_top hk hW u (row u.1 u.2) (col u.1 u.2))

/-- The two-slot theory of a rule where only the good `s` can be secured. -/
def twoSlotSink (hk : k < Fintype.card G) (hW : W.card + 2 = k) (s : {g // g ∉ W})
    (row : ∀ u, u ∉ W → ∀ x, x ∉ insert u W →
      (∀ y, y ∉ insert u W → y ≠ x → R.keeps (insert u W) x y) → x = s.1)
    (col : ∀ u, u ∉ W → R.NoColumn (insert u W)) : TwoSlot {g // g ∉ W} (some s) where
  β := R.bits W
  sad := fun u x x' y y' xu xu' yu yu' _ xy xy' xy₁ xy₂ _ a b c d =>
    R.bits_sad hk hW u x x' y y' xu xu' yu yu' xy xy' xy₁ xy₂ a b c d
  e13 := R.bits_e13 hk hW
  e31 := R.bits_e31 hk hW
  e22 := R.bits_e22 hk hW
  un1 := R.bits_un1 hk hW
  un3 := R.bits_un3 hk hW
  top := by
    intro u
    by_cases h : R.NoRow (insert u.1 W)
    · exact Or.inl (R.exists_top hk hW u h (col u.1 u.2))
    · right
      unfold NoRow at h
      push Not at h
      obtain ⟨x, hx, full⟩ := h
      obtain rfl := row u.1 u.2 x hx full
      have su : u ≠ s := fun e => hx (by rw [e]; exact mem_insert_self _ _)
      obtain ⟨z, hz, zs, beat⟩ := col u.1 u.2 _ hx
      rw [mem_insert, not_or] at hz
      refine ⟨s, rfl, su, fun y yu ys => full y.1 ?_ fun e => ys (Subtype.ext e), ⟨z, hz.2⟩,
        fun e => hz.1 (congrArg Subtype.val e), fun e => zs (congrArg Subtype.val e), beat⟩
      rw [mem_insert, not_or]
      exact ⟨fun e => yu (Subtype.ext e), y.2⟩

end QuotaRule

end BivaluedImpossibility
