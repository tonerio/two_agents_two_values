/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Theory
public import BivaluedImpossibility.Local
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Critical bundles

`R.Cyc U a b c` says that `a`, `b`, `c` form the dominating 3-cycle of the one-slot problem at
`U`. A good `x` of a bundle `K` is critical if it lies in the cycle at `K \ {x}`. If all one-slot
problems above a fixed set `P` have such a cycle, some bundle above `P` is critical at all goods
outside `P`, and the cycles at these goods are pairwise disjoint. Counting goods gives
`3 * (k - |P|) + |P| ≤ |G|` (`QuotaRule.Open.three_mul_le`).
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

/-- The goods `a`, `b`, `c` beat each other cyclically and dominate all other goods. -/
structure Cyc (U : Finset G) (a b c : G) : Prop where
  ha : a ∉ U
  hb : b ∉ U
  hc : c ∉ U
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  lab : ¬ R.keeps U a b
  lbc : ¬ R.keeps U b c
  lca : ¬ R.keeps U c a
  wba : R.keeps U b a
  wcb : R.keeps U c b
  wac : R.keeps U a c
  rest : ∀ y, y ∉ U → y ≠ a → y ≠ b → y ≠ c →
    (R.keeps U a y ∧ R.keeps U b y ∧ R.keeps U c y) ∧
      ¬ R.keeps U y a ∧ ¬ R.keeps U y b ∧ ¬ R.keeps U y c

variable {R} in
theorem Cyc.rot {U : Finset G} {a b c : G} (h : R.Cyc U a b c) : R.Cyc U b c a where
  ha := h.hb
  hb := h.hc
  hc := h.ha
  ab := h.bc
  bc := h.ca
  ca := h.ab
  lab := h.lbc
  lbc := h.lca
  lca := h.lab
  wba := h.wcb
  wcb := h.wac
  wac := h.wba
  rest := fun y hy yb yc ya => by
    have := h.rest y hy ya yb yc
    tauto

/-- `x` is one of the three goods of the cycle at `U`. -/
def InCyc (U : Finset G) (x : G) : Prop := ∃ b c, R.Cyc U x b c

theorem inTop_iff {W : Finset G} (u x : {g // g ∉ W}) :
    InTop (R.bits W) u x ↔ R.InCyc (insert u.1 W) x.1 := by
  have v : ∀ {p q : {g // g ∉ W}}, p ≠ q → p.1 ≠ q.1 := fun h e => h (Subtype.ext e)
  have nm : ∀ {p : {g // g ∉ W}}, p ≠ u → p.1 ∉ insert u.1 W := fun {p} h => by
    rw [mem_insert, not_or]
    exact ⟨v h, p.2⟩
  constructor
  · rintro ⟨b, c, h⟩
    refine ⟨b.1, c.1, ⟨nm h.ua, nm h.ub, nm h.uc, v h.ab, v h.bc, v h.ca, h.lab,
      h.lbc, h.lca, h.wba, h.wcb, h.wac, fun y hy ya yb yc => ?_⟩⟩
    rw [mem_insert, not_or] at hy
    have e : ∀ {z : {g // g ∉ W}}, y ≠ z.1 → (⟨y, hy.2⟩ : {g // g ∉ W}) ≠ z :=
      fun h e => h (congrArg Subtype.val e)
    exact ⟨⟨h.wa ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc),
      h.wb ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc), h.wc ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc)⟩,
      h.la ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc),
      h.lb ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc), h.lc ⟨y, hy.2⟩ (e hy.1) (e ya) (e yb) (e yc)⟩
  · rintro ⟨b, c, h⟩
    have hb := h.hb
    have hc := h.hc
    have ha := h.ha
    rw [mem_insert, not_or] at ha hb hc
    have r : ∀ y : {g // g ∉ W}, y ≠ u → y ≠ x → y ≠ ⟨b, hb.2⟩ → y ≠ ⟨c, hc.2⟩ → _ :=
      fun y yu yx yb yc => h.rest y.1 (nm yu) (v yx) (v yb) (v yc)
    exact ⟨⟨b, hb.2⟩, ⟨c, hc.2⟩,
      { ua := fun e => ha.1 (congrArg Subtype.val e)
        ub := fun e => hb.1 (congrArg Subtype.val e)
        uc := fun e => hc.1 (congrArg Subtype.val e)
        ab := fun e => h.ab (congrArg Subtype.val e)
        bc := fun e => h.bc (congrArg Subtype.val e)
        ca := fun e => h.ca (congrArg Subtype.val e)
        lab := h.lab, lbc := h.lbc, lca := h.lca, wba := h.wba, wcb := h.wcb, wac := h.wac
        wa := fun y a b c d => (r y a b c d).1.1
        wb := fun y a b c d => (r y a b c d).1.2.1
        wc := fun y a b c d => (r y a b c d).1.2.2
        la := fun y a b c d => (r y a b c d).2.1
        lb := fun y a b c d => (r y a b c d).2.2.1
        lc := fun y a b c d => (r y a b c d).2.2.2 }⟩

/-- Above `P` no one-slot problem has a secured or a forced good. -/
structure Open (P : Finset G) : Prop where
  row : ∀ U, P ⊆ U → U.card + 1 = k → R.NoRow U
  col : ∀ U, P ⊆ U → U.card + 1 = k → R.NoColumn U

section

variable {R} {P : Finset G} (hk : k < Fintype.card G) (o : R.Open P)

include o in
private theorem Open.lift {W : Finset G} (hP : P ⊆ W) (hW : W.card + 2 = k) :
    (∀ u, u ∉ W → R.NoRow (insert u W)) ∧ ∀ u, u ∉ W → R.NoColumn (insert u W) := by
  have c : ∀ u, u ∉ W → (insert u W).card + 1 = k := fun u hu => by
    rw [card_insert_of_notMem hu]
    omega
  exact ⟨fun u hu => o.row _ (hP.trans (subset_insert _ _)) (c u hu),
    fun u hu => o.col _ (hP.trans (subset_insert _ _)) (c u hu)⟩

include hk o in
theorem Open.exists_cyc {U : Finset G} (hP : P ⊆ U) (hU : U.card + 1 = k) :
    ∃ a b c, R.Cyc U a b c := by
  have ne : (Uᶜ : Finset G).Nonempty := by
    rw [← card_pos, card_compl]
    omega
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ca, lab, lbc, lca, wba, wcb, wac, rest⟩ :=
    exists_cycle ne (R.noCrossing hk hU)
      (fun x hx => by
        obtain ⟨y, hy, h⟩ := o.row U hP hU x (mem_compl.mp hx)
        exact ⟨y, mem_compl.mpr hy, h⟩)
      (fun y hy => by
        obtain ⟨x, hx, h⟩ := o.col U hP hU y (mem_compl.mp hy)
        exact ⟨x, mem_compl.mpr hx, h⟩)
  exact ⟨a, b, c, ⟨mem_compl.mp ha, mem_compl.mp hb, mem_compl.mp hc, ab, bc, ca, lab, lbc, lca,
    wba, wcb, wac, fun y hy => rest y (mem_compl.mpr hy)⟩⟩

include hk o in
theorem Open.step {W : Finset G} (hP : P ⊆ W) (hW : W.card + 2 = k) {u x t : G} (hu : u ∉ W)
    (hx : x ∉ W) (ht : t ∉ W) (ux : R.InCyc (insert u W) x) (xt : R.InCyc (insert x W) t)
    (xu : ¬ R.InCyc (insert x W) u) : R.InCyc (insert t W) x := by
  obtain ⟨r, c⟩ := o.lift hP hW
  exact (R.inTop_iff ⟨t, ht⟩ ⟨x, hx⟩).mp ((R.twoSlot hk hW r c).top_step
    (u := ⟨u, hu⟩) (x := ⟨x, hx⟩) (t := ⟨t, ht⟩) ((R.inTop_iff _ _).mpr ux)
    ((R.inTop_iff _ _).mpr xt) fun h => xu ((R.inTop_iff _ _).mp h))

include hk o in
theorem Open.disjoint {W : Finset G} (hP : P ⊆ W) (hW : W.card + 2 = k) {a b p : G} (ha : a ∉ W)
    (hb : b ∉ W) (ab : R.InCyc (insert a W) b) (ba : R.InCyc (insert b W) a)
    (ap : R.InCyc (insert a W) p) (bp : R.InCyc (insert b W) p) : False := by
  obtain ⟨r, c⟩ := o.lift hP hW
  have hp : p ∉ W := by
    obtain ⟨_, _, h⟩ := ap
    exact fun hp => h.ha (mem_insert_of_mem hp)
  exact (R.twoSlot hk hW r c).tops_disjoint (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (p := ⟨p, hp⟩)
    ((R.inTop_iff _ _).mpr ab) ((R.inTop_iff _ _).mpr ba) ((R.inTop_iff _ _).mpr ap)
    ((R.inTop_iff _ _).mpr bp)

include hk o in
theorem Open.replace {W : Finset G} (hP : P ⊆ W) (hW : W.card + 2 = k) {x y t : G} (hx : x ∉ W)
    (hy : y ∉ W) (xy : R.InCyc (insert x W) y) (yx : R.InCyc (insert y W) x)
    (yt : R.InCyc (insert y W) t) (tx : t ≠ x) : R.InCyc (insert t W) y := by
  obtain ⟨r, c⟩ := o.lift hP hW
  have ht : t ∉ W := by
    obtain ⟨_, _, h⟩ := yt
    exact fun ht => h.ha (mem_insert_of_mem ht)
  exact (R.inTop_iff ⟨t, ht⟩ ⟨y, hy⟩).mp ((R.twoSlot hk hW r c).top_replace
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (o := ⟨t, ht⟩) ((R.inTop_iff _ _).mpr xy)
    ((R.inTop_iff _ _).mpr yx) ((R.inTop_iff _ _).mpr yt) fun e => tx (congrArg Subtype.val e))

theorem Open.mono {P' : Finset G} (o : R.Open P) (sub : P ⊆ P') : R.Open P' :=
  ⟨fun U hU => o.row U (sub.trans hU), fun U hU => o.col U (sub.trans hU)⟩

variable (R) (P) in
/-- The critical goods of `K` outside `P`. -/
private noncomputable def crit (K : Finset G) : Finset G :=
  open Classical in (K \ P).filter fun g => R.InCyc (K.erase g) g

private theorem mem_crit {K : Finset G} {g : G} :
    g ∈ crit R P K ↔ (g ∈ K ∧ g ∉ P) ∧ R.InCyc (K.erase g) g := by
  simp [crit]

include hk o in
/-- Some bundle above `P` is critical at all its goods outside `P`. -/
theorem Open.exists_critical (hP : P.card ≤ k) :
    ∃ K : Finset G, P ⊆ K ∧ K.card = k ∧ ∀ g ∈ K, g ∉ P → R.InCyc (K.erase g) g := by
  classical
  obtain ⟨K₀, hK₀, cK₀⟩ := exists_superset_card_eq hP hk.le
  obtain ⟨K, hK, hmax⟩ := exists_max_image (univ.filter fun K : Finset G => P ⊆ K ∧ K.card = k)
    (fun K => (crit R P K).card) ⟨K₀, by simp [hK₀, cK₀]⟩
  obtain ⟨PK, cK⟩ : P ⊆ K ∧ K.card = k := by simpa using hK
  refine ⟨K, PK, cK, fun g gK gP => ?_⟩
  by_contra ng
  have cg := card_erase_add_one gK
  have Pg : P ⊆ K.erase g := fun x hx => mem_erase.mpr ⟨fun e => gP (e ▸ hx), PK hx⟩
  obtain ⟨b, c, d, hb⟩ := o.exists_cyc hk Pg (by omega)
  have bg : b ≠ g := by rintro rfl; exact ng ⟨c, d, hb⟩
  have bK : b ∉ K := fun h => hb.ha (mem_erase.mpr ⟨bg, h⟩)
  have cK' : (insert b (K.erase g)).card = k := by rw [card_insert_of_notMem hb.ha]; omega
  have more : insert b (crit R P K) ⊆ crit R P (insert b (K.erase g)) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · refine mem_crit.mpr ⟨⟨mem_insert_self _ _, fun h => bK (PK h)⟩, ?_⟩
      rw [erase_insert hb.ha]
      exact ⟨c, d, hb⟩
    · obtain ⟨⟨xK, xP⟩, hx⟩ := mem_crit.mp hx
      have xg : x ≠ g := by rintro rfl; exact ng hx
      have xb : x ≠ b := by rintro rfl; exact bK xK
      refine mem_crit.mpr ⟨⟨mem_insert_of_mem (mem_erase.mpr ⟨xg, xK⟩), xP⟩, ?_⟩
      have e₁ : insert g ((K.erase g).erase x) = K.erase x := by
        rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨xg.symm, gK⟩)]
      have e₂ : insert x ((K.erase g).erase x) = K.erase g :=
        insert_erase (mem_erase.mpr ⟨xg, xK⟩)
      have e₃ : insert b ((K.erase g).erase x) = (insert b (K.erase g)).erase x :=
        (erase_insert_of_ne xb.symm).symm
      have cx := card_erase_add_one (mem_erase.mpr ⟨xg, xK⟩ : x ∈ K.erase g)
      rw [← e₃]
      refine o.step hk (u := g) (fun y hy => mem_erase.mpr ⟨by rintro rfl; exact xP hy, Pg hy⟩)
        (by omega) (by simp) (by simp) (fun h => hb.ha (mem_of_mem_erase h)) ?_ ?_ ?_
      · rwa [e₁]
      · rw [e₂]
        exact ⟨c, d, hb⟩
      · rwa [e₂]
  have l := card_le_card more
  rw [card_insert_of_notMem fun h => bK (mem_crit.mp h).1.1] at l
  have := hmax (insert b (K.erase g))
    (by simp [cK', Pg.trans (subset_insert _ _)])
  omega

include hk o in
/-- The count: the cycles at the goods of a critical bundle are disjoint. -/
theorem Open.three_mul_le (hP : P.card ≤ k) : 3 * (k - P.card) + P.card ≤ Fintype.card G := by
  classical
  obtain ⟨K, PK, cK, hK⟩ := o.exists_critical hk hP
  let C : G → Finset G := fun g => univ.filter fun x => R.InCyc (K.erase g) x
  have mC : ∀ g x, x ∈ C g ↔ R.InCyc (K.erase g) x := fun g x => by simp [C]
  have three : ∀ g ∈ K \ P, 3 ≤ (C g).card := by
    intro g hg
    obtain ⟨gK, gP⟩ := mem_sdiff.mp hg
    obtain ⟨b, c, h⟩ := hK g gK gP
    have : ({g, b, c} : Finset G) ⊆ C g := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact (mC _ _).mpr ⟨_, _, h⟩
      · exact (mC _ _).mpr ⟨_, _, h.rot⟩
      · exact (mC _ _).mpr ⟨_, _, h.rot.rot⟩
    have c₃ : ({g, b, c} : Finset G).card = 3 := by
      rw [card_insert_of_notMem (by simp [h.ab, h.ca.symm]), card_pair h.bc]
    exact c₃ ▸ card_le_card this
  have dis : ((K \ P : Finset G) : Set G).PairwiseDisjoint C := by
    intro g hg g' hg' ne
    obtain ⟨gK, gP⟩ := mem_sdiff.mp (mem_coe.mp hg)
    obtain ⟨gK', gP'⟩ := mem_sdiff.mp (mem_coe.mp hg')
    refine disjoint_left.mpr fun x hx hx' => ?_
    rw [mC] at hx hx'
    have e₁ : insert g' ((K.erase g).erase g') = K.erase g :=
      insert_erase (mem_erase.mpr ⟨ne.symm, gK'⟩)
    have e₂ : insert g ((K.erase g).erase g') = K.erase g' := by
      rw [erase_right_comm]
      exact insert_erase (mem_erase.mpr ⟨ne, gK⟩)
    have c₁ := card_erase_add_one gK
    have c₂ := card_erase_add_one (mem_erase.mpr ⟨ne.symm, gK'⟩ : g' ∈ K.erase g)
    exact o.disjoint hk (W := (K.erase g).erase g') (a := g') (b := g) (p := x)
      (fun y hy => mem_erase.mpr ⟨by rintro rfl; exact gP' hy,
        mem_erase.mpr ⟨by rintro rfl; exact gP hy, PK hy⟩⟩)
      (by omega) (by simp) (by simp) (by rw [e₁]; exact hK g gK gP)
      (by rw [e₂]; exact hK g' gK' gP')
      (by rwa [e₁]) (by rwa [e₂])
  have out : Disjoint ((K \ P).biUnion C) P := by
    refine disjoint_left.mpr fun x hx xP => ?_
    obtain ⟨g, hg, hx⟩ := mem_biUnion.mp hx
    obtain ⟨_, _, h⟩ := (mC _ _).mp hx
    exact h.ha (mem_erase.mpr ⟨fun e => (mem_sdiff.mp hg).2 (e ▸ xP), PK xP⟩)
  have l₁ : (K \ P).card * 3 ≤ ((K \ P).biUnion C).card := by
    rw [card_biUnion dis, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ three
  have l₂ := card_le_univ ((K \ P).biUnion C ∪ P)
  rw [card_union_of_disjoint out] at l₂
  have l₃ := card_sdiff_add_card_eq_card PK
  omega

end

end QuotaRule

end BivaluedImpossibility
