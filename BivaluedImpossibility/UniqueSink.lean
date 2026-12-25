/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Critical

/-!
# When only one good is secured

Suppose that above `P` the only good that is ever secured is `s`. A good `x` is called open if
nothing is secured above `P ∪ {x}`; so `s` is open. If the number of goods exceeds the counting
bound for the open set `P ∪ {s}` by `σ ≤ 1`, then at most `2 + σ` goods are open (`Sole.card_le`).
-/

@[expose] public section

namespace BivaluedImpossibility

open Finset

variable {G : Type*} [Fintype G] [DecidableEq G]

namespace QuotaRule

variable {k : ℕ} (R : QuotaRule G k)

/-- Above `P` no good is forced, and no good except `s` is secured. -/
structure Sole (P : Finset G) (s : G) : Prop where
  hs : s ∉ P
  row : ∀ U, P ⊆ U → U.card + 1 = k → ∀ x, x ∉ U → (∀ y, y ∉ U → y ≠ x → R.keeps U x y) → x = s
  col : ∀ U, P ⊆ U → U.card + 1 = k → R.NoColumn U

variable {R}

theorem Cyc.inCyc_iff {U : Finset G} {a b c : G} (h : R.Cyc U a b c) (x : G) :
    R.InCyc U x ↔ x = a ∨ x = b ∨ x = c := by
  constructor
  · rintro ⟨y, z, t⟩
    by_contra! hx
    obtain ⟨xa, xb, xc⟩ := hx
    have key : ∀ d, d ∉ U → d ≠ x → R.keeps U d x → ¬ R.keeps U x d → d = y := by
      intro d du dx w l
      by_contra dy
      by_cases dz : d = z
      · subst d
        exact l t.wac
      · exact (t.rest d du dx dy dz).2.1 w
    have r := h.rest x t.ha xa xb xc
    exact h.ab ((key a h.ha (Ne.symm xa) r.1.1 r.2.1).trans
      (key b h.hb (Ne.symm xb) r.1.2.1 r.2.2.1).symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, h.rot⟩
    · exact ⟨_, _, h.rot.rot⟩

theorem InCyc.notMem {U : Finset G} {x : G} (h : R.InCyc U x) : x ∉ U := by
  obtain ⟨_, _, h⟩ := h
  exact h.ha

section Windows

variable {P W : Finset G} {s : G} (hk : k < Fintype.card G) (h : R.Sole P s) (hP : P ⊆ W)
  (hW : W.card + 2 = k) (sW : s ∉ W)

include h hP hW in
private theorem Sole.window : (∀ u, u ∉ W → ∀ x, x ∉ insert u W →
      (∀ y, y ∉ insert u W → y ≠ x → R.keeps (insert u W) x y) → x = s) ∧
    ∀ u, u ∉ W → R.NoColumn (insert u W) := by
  have c : ∀ u, u ∉ W → (insert u W).card + 1 = k := fun u hu => by
    rw [card_insert_of_notMem hu]
    omega
  exact ⟨fun u hu => h.row _ (hP.trans (subset_insert _ _)) (c u hu),
    fun u hu => h.col _ (hP.trans (subset_insert _ _)) (c u hu)⟩

include hk h hP hW sW

theorem Sole.disjoint {a b p : G} (ha : a ∉ W) (hb : b ∉ W) (as : a ≠ s) (bs : b ≠ s)
    (ab : R.InCyc (insert a W) b) (ba : R.InCyc (insert b W) a) (ap : R.InCyc (insert a W) p)
    (bp : R.InCyc (insert b W) p) : False := by
  obtain ⟨r, c⟩ := h.window hP hW
  have hp : p ∉ W := fun hp => ap.notMem (mem_insert_of_mem hp)
  exact (R.twoSlotSink hk hW ⟨s, sW⟩ r c).tops_disjoint_of_ne (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)
    (p := ⟨p, hp⟩) (fun e => as (congrArg Subtype.val e)) (fun e => bs (congrArg Subtype.val e))
    ((R.inTop_iff _ _).mpr ab) ((R.inTop_iff _ _).mpr ba) ((R.inTop_iff _ _).mpr ap)
    ((R.inTop_iff _ _).mpr bp)

theorem Sole.step {x t : G} (hx : x ∉ W) (sx : R.InCyc (insert s W) x)
    (xt : R.InCyc (insert x W) t) (xs : ¬ R.InCyc (insert x W) s) : R.InCyc (insert t W) x := by
  obtain ⟨r, c⟩ := h.window hP hW
  have ht : t ∉ W := fun ht => xt.notMem (mem_insert_of_mem ht)
  exact (R.inTop_iff ⟨t, ht⟩ ⟨x, hx⟩).mp ((R.twoSlotSink hk hW ⟨s, sW⟩ r c).top_step_exceptional
    (x := ⟨x, hx⟩) (t := ⟨t, ht⟩) ((R.inTop_iff _ _).mpr sx) ((R.inTop_iff _ _).mpr xt)
    fun e => xs ((R.inTop_iff _ _).mp e))

theorem Sole.no_shared {x t : G} (hx : x ∉ W) (sx : R.InCyc (insert s W) x)
    (st : R.InCyc (insert s W) t) (xt : R.InCyc (insert x W) t)
    (top : ∃ a, R.InCyc (insert t W) a) : False := by
  obtain ⟨r, c⟩ := h.window hP hW
  obtain ⟨a, ta⟩ := top
  have ht : t ∉ W := fun ht => xt.notMem (mem_insert_of_mem ht)
  have ha : a ∉ W := fun ha => ta.notMem (mem_insert_of_mem ha)
  exact (R.twoSlotSink hk hW ⟨s, sW⟩ r c).no_shared (h := ⟨x, hx⟩) (o := ⟨t, ht⟩)
    ((R.inTop_iff _ _).mpr sx) ((R.inTop_iff _ _).mpr st) ((R.inTop_iff _ _).mpr xt)
    ((R.inTop_iff ⟨t, ht⟩ ⟨a, ha⟩).mpr ta).exists_isTop

theorem Sole.no_single {x y z w : G} (hx : x ∉ W) (xs : R.InCyc (insert x W) s)
    (xy : R.InCyc (insert x W) y) (xz : R.InCyc (insert x W) z) (sx : R.InCyc (insert s W) x)
    (sy : R.InCyc (insert s W) y) (sw : R.InCyc (insert s W) w) (yz : y ≠ z) (yw : y ≠ w)
    (zw : z ≠ w) (zs : z ≠ s) (wx : w ≠ x) : False := by
  obtain ⟨r, c⟩ := h.window hP hW
  have hy : y ∉ W := fun q => xy.notMem (mem_insert_of_mem q)
  have hz : z ∉ W := fun q => xz.notMem (mem_insert_of_mem q)
  have hw : w ∉ W := fun q => sw.notMem (mem_insert_of_mem q)
  have v : ∀ {a b : G} {ha : a ∉ W} {hb : b ∉ W}, a ≠ b →
      (⟨a, ha⟩ : {g // g ∉ W}) ≠ ⟨b, hb⟩ := fun ne e => ne (congrArg Subtype.val e)
  exact (R.twoSlotSink hk hW ⟨s, sW⟩ r c).no_single (h := ⟨x, hx⟩) (y := ⟨y, hy⟩) (z := ⟨z, hz⟩)
    (w := ⟨w, hw⟩) ((R.inTop_iff _ _).mpr xs) ((R.inTop_iff _ _).mpr xy)
    ((R.inTop_iff _ _).mpr xz) ((R.inTop_iff _ _).mpr sx) ((R.inTop_iff _ _).mpr sy)
    ((R.inTop_iff _ _).mpr sw) (v yz) (v yw) (v zw) (v zs) (v wx)

end Windows

/-! ## Bookkeeping for bundles -/

omit [Fintype G] in
private theorem erase_pair {K : Finset G} {x y : G} (hx : x ∈ K) (hy : y ∈ K) (ne : x ≠ y) :
    insert x ((K.erase x).erase y) = K.erase y ∧ insert y ((K.erase x).erase y) = K.erase x ∧
      ((K.erase x).erase y).card + 2 = K.card ∧ x ∉ (K.erase x).erase y ∧
        y ∉ (K.erase x).erase y := by
  have hy' : y ∈ K.erase x := mem_erase.mpr ⟨ne.symm, hy⟩
  refine ⟨?_, insert_erase hy', ?_, by simp, by simp⟩
  · rw [erase_right_comm, insert_erase (mem_erase.mpr ⟨ne, hx⟩)]
  · have := card_erase_add_one hx
    have := card_erase_add_one hy'
    omega

omit [Fintype G] in
private theorem erase_swap {K : Finset G} {x y t : G} (ne : t ≠ y) :
    (insert t (K.erase x)).erase y = insert t ((K.erase x).erase y) :=
  erase_insert_of_ne ne

/-- The goods in the tops at the goods of `X`. -/
private noncomputable def tops (R : QuotaRule G k) (K X : Finset G) : Finset G :=
  open Classical in X.biUnion fun x => univ.filter fun p => R.InCyc (K.erase x) p

private theorem mem_tops {K X : Finset G} {p : G} :
    p ∈ tops R K X ↔ ∃ x ∈ X, R.InCyc (K.erase x) p := by simp [tops]

/-- Disjoint tops take three goods each. -/
private theorem card_tops {K X : Finset G} (cr : ∀ x ∈ X, R.InCyc (K.erase x) x)
    (dis : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ p, R.InCyc (K.erase x) p → R.InCyc (K.erase y) p → False) :
    3 * X.card ≤ (tops R K X).card := by
  classical
  have pw : (X : Set G).PairwiseDisjoint fun x => univ.filter fun p => R.InCyc (K.erase x) p := by
    intro x hx y hy ne
    refine disjoint_left.mpr fun p hp hp' => ?_
    exact dis x (mem_coe.mp hx) y (mem_coe.mp hy) ne p (by simpa using hp) (by simpa using hp')
  unfold tops
  rw [card_biUnion pw, Nat.mul_comm, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun x hx => ?_
  obtain ⟨b, c, h⟩ := cr x hx
  have c₃ : ({x, b, c} : Finset G).card = 3 := by
    rw [card_insert_of_notMem (by simp [h.ab, h.ca.symm]), card_pair h.bc]
  rw [← c₃]
  refine card_le_card fun p hp => ?_
  simp only [mem_insert, mem_singleton] at hp
  simpa using (h.inCyc_iff p).mpr hp

/-- Goods of `K` lie only in their own top. -/
private theorem notMem_tops {K X : Finset G} {p : G} (hp : p ∈ K) (pX : p ∉ X) :
    p ∉ tops R K X := by
  rw [mem_tops]
  rintro ⟨x, hx, h⟩
  exact h.notMem (mem_erase.mpr ⟨fun e => pX (e ▸ hx), hp⟩)

section Main

variable {P : Finset G} {s : G} {Ω : Finset G} {σ : ℕ} (hk : k < Fintype.card G)
  (h : R.Sole P s) (hΩ : ∀ x ∈ Ω, x ∉ P ∧ R.Open (insert x P))
  (count : Fintype.card G + 2 ≤ 3 * (k - P.card) + P.card + σ) (hσ : σ ≤ 1)

/-- `x` lies in the top at `K \ {x}`. -/
private def Crit (R : QuotaRule G k) (K : Finset G) (x : G) : Prop := R.InCyc (K.erase x) x

include hk hΩ in
/-- In a window that contains an open good, a good can be replaced by another one of its top. -/
private theorem swap_crit {K : Finset G} (PK : P ⊆ K) (cK : K.card = k) {w x y t : G} (hw : w ∈ Ω)
    (wK : w ∈ K) (wx : w ≠ x) (wy : w ≠ y) (hx : x ∈ K) (xP : x ∉ P) (hy : y ∈ K) (yP : y ∉ P)
    (xy : x ≠ y) (cx : Crit R K x) (cy : Crit R K y) (ht : R.InCyc (K.erase x) t) (tx : t ≠ x) :
    Crit R (insert t (K.erase x)) y := by
  obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair hx hy xy
  have ty : t ≠ y := by
    rintro rfl
    exact ht.notMem (mem_erase.mpr ⟨tx, hy⟩)
  have sub : insert w P ⊆ (K.erase x).erase y := by
    refine insert_subset (by simp [wx, wy, wK]) fun p hp => ?_
    exact mem_erase.mpr ⟨fun e => yP (e ▸ hp), mem_erase.mpr ⟨fun e => xP (e ▸ hp), PK hp⟩⟩
  unfold Crit at *
  rw [erase_swap ty]
  refine (hΩ w hw).2.replace hk sub (by omega) n₁ n₂ ?_ ?_ ?_ tx
  · rwa [e₁]
  · rwa [e₂]
  · rwa [e₂]

include hk hΩ in
/-- In a window that contains an open good, tops are disjoint. -/
private theorem disjoint_crit {K : Finset G} (PK : P ⊆ K) (cK : K.card = k) {w x y p : G}
    (hw : w ∈ Ω) (wK : w ∈ K) (wx : w ≠ x) (wy : w ≠ y) (hx : x ∈ K) (xP : x ∉ P) (hy : y ∈ K)
    (yP : y ∉ P) (xy : x ≠ y) (cx : Crit R K x) (cy : Crit R K y)
    (px : R.InCyc (K.erase x) p) (py : R.InCyc (K.erase y) p) : False := by
  obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair hx hy xy
  have sub : insert w P ⊆ (K.erase x).erase y := by
    refine insert_subset (by simp [wx, wy, wK]) fun p hp => ?_
    exact mem_erase.mpr ⟨fun e => yP (e ▸ hp), mem_erase.mpr ⟨fun e => xP (e ▸ hp), PK hp⟩⟩
  unfold Crit at *
  exact (hΩ w hw).2.disjoint hk sub (by omega) (a := x) (b := y) (p := p) n₁ n₂ (by rwa [e₁])
    (by rwa [e₂]) (by rwa [e₁]) (by rwa [e₂])

include count hσ in
/-- There is no room for disjoint tops at all goods of a bundle. -/
private theorem no_room {K : Finset G} (PK : P ⊆ K) (cK : K.card = k)
    (cr : ∀ x ∈ K, x ∉ P → Crit R K x)
    (dis : ∀ x ∈ K, x ∉ P → ∀ y ∈ K, y ∉ P → x ≠ y → ∀ p, R.InCyc (K.erase x) p →
      R.InCyc (K.erase y) p → False) : False := by
  have a := card_tops (R := R) (K := K) (X := K \ P)
    (fun x hx => cr x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
    (fun x hx y hy => dis x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 y (mem_sdiff.mp hy).1
      (mem_sdiff.mp hy).2)
  have d : Disjoint (tops R K (K \ P)) P := disjoint_right.mpr fun p hp =>
    notMem_tops (PK hp) (by simp [hp])
  have b := card_le_univ (tops R K (K \ P) ∪ P)
  rw [card_union_of_disjoint d] at b
  have := card_sdiff_add_card_eq_card PK
  omega

include hk h count hσ in
/-- If all goods of `K` except `s` are critical and the top at `K \ {s}` exists, `s` is critical. -/
private theorem crit_sink {K : Finset G} (PK : P ⊆ K) (cK : K.card = k) (sK : s ∈ K)
    (cr : ∀ x ∈ K, x ∉ P → x ≠ s → Crit R K x) {b : G} (hb : R.InCyc (K.erase s) b) :
    Crit R K s := by
  by_contra ns
  have bs : b ≠ s := by rintro rfl; exact ns hb
  have bK : b ∉ K := fun q => hb.notMem (mem_erase.mpr ⟨bs, q⟩)
  have cs := card_erase_add_one sK
  have cK' : (insert b (K.erase s)).card = k := by
    rw [card_insert_of_notMem hb.notMem]
    omega
  have PK' : P ⊆ insert b (K.erase s) := fun p hp =>
    mem_insert_of_mem (mem_erase.mpr ⟨fun e => h.hs (e ▸ hp), PK hp⟩)
  have sK' : s ∉ insert b (K.erase s) := by simp [bs.symm]
  have cr' : ∀ x ∈ insert b (K.erase s), x ∉ P → Crit R (insert b (K.erase s)) x := by
    intro x hx xP
    rcases mem_insert.mp hx with rfl | hx
    · unfold Crit
      rwa [erase_insert hb.notMem]
    · obtain ⟨xs, xK⟩ := mem_erase.mp hx
      obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair sK xK xs.symm
      have bx : b ≠ x := by rintro rfl; exact bK xK
      unfold Crit
      rw [erase_swap bx]
      refine h.step hk (fun p hp => ?_) (by omega) n₁ n₂ ?_ ?_ ?_
      · exact mem_erase.mpr ⟨fun e => xP (e ▸ hp), mem_erase.mpr ⟨fun e => h.hs (e ▸ hp), PK hp⟩⟩
      · rw [e₁]
        exact cr x xK xP xs
      · rwa [e₂]
      · rw [e₂]
        exact ns
  refine no_room count hσ PK' cK' cr' fun x hx xP y hy yP xy p px py => ?_
  obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair hx hy xy
  have cx := cr' x hx xP
  have cy := cr' y hy yP
  unfold Crit at cx cy
  refine h.disjoint hk (W := ((insert b (K.erase s)).erase x).erase y) (fun p hp => ?_) (by omega)
    (fun q => sK' (mem_of_mem_erase (mem_of_mem_erase q))) n₁ n₂ (fun e => sK' (e ▸ hx))
    (fun e => sK' (e ▸ hy)) (a := x) (b := y) (p := p) ?_ ?_ ?_ ?_
  · exact mem_erase.mpr ⟨fun e => yP (e ▸ hp), mem_erase.mpr ⟨fun e => xP (e ▸ hp), PK' hp⟩⟩
  · rwa [e₁]
  · rwa [e₂]
  · rwa [e₁]
  · rwa [e₂]

/-- A bundle that contains `s` and another open good and is critical at all goods except possibly
`s`. -/
private structure GoodBundle (R : QuotaRule G k) (P Ω : Finset G) (s : G) (K : Finset G) :
    Prop where
  PK : P ⊆ K
  cK : K.card = k
  sK : s ∈ K
  other : ∃ w ∈ K, w ∈ Ω ∧ w ≠ s
  cr : ∀ x ∈ K, x ∉ P → x ≠ s → Crit R K x

include hk h hΩ count in
private theorem exists_good (sΩ : s ∈ Ω) (big : 3 + σ ≤ Ω.card) (hP : P.card + 2 ≤ k) :
    ∃ K, GoodBundle R P Ω s K := by
  classical
  obtain ⟨w, hw, ws⟩ : ∃ w ∈ Ω, w ≠ s := by
    by_contra! all
    have := card_le_card (show Ω ⊆ {s} from fun x hx => mem_singleton.mpr (all x hx))
    rw [card_singleton] at this
    omega
  have o := (hΩ s sΩ).2
  have wP := (hΩ w hw).1
  have o' : R.Open (insert w (insert s P)) := o.mono (subset_insert _ _)
  have cP : (insert w (insert s P)).card = P.card + 2 := by
    rw [card_insert_of_notMem (by simp [ws, wP]), card_insert_of_notMem h.hs]
  obtain ⟨K, sub, cK, cr⟩ := o'.exists_critical hk (by omega)
  have wK : w ∈ K := sub (mem_insert_self _ _)
  have sK : s ∈ K := sub (mem_insert_of_mem (mem_insert_self _ _))
  have PK : P ⊆ K := fun p hp => sub (mem_insert_of_mem (mem_insert_of_mem hp))
  have cr₁ : ∀ x ∈ K, x ∉ P → x ≠ s → x ≠ w → Crit R K x := fun x hx xP xs xw =>
    cr x hx (by simp [xP, xs, xw])
  by_cases cw : Crit R K w
  · refine ⟨K, PK, cK, sK, ⟨w, wK, hw, ws⟩, fun x hx xP xs => ?_⟩
    by_cases xw : x = w
    · exact xw ▸ cw
    · exact cr₁ x hx xP xs xw
  -- exchange `w`
  have cE := card_erase_add_one wK
  have PE : ∀ {x}, x ∉ P → P ⊆ K.erase x := fun hx p hp =>
    mem_erase.mpr ⟨fun e => hx (e ▸ hp), PK hp⟩
  obtain ⟨b, c, d, hb⟩ := o.exists_cyc hk (U := K.erase w)
    (insert_subset (mem_erase.mpr ⟨ws.symm, sK⟩) (PE wP)) (by omega)
  have ib : R.InCyc (K.erase w) b := ⟨c, d, hb⟩
  have bw : b ≠ w := by rintro rfl; exact cw ib
  have bK : b ∉ K := fun q => ib.notMem (mem_erase.mpr ⟨bw, q⟩)
  set K' := insert b (K.erase w) with hK'
  have cK' : K'.card = k := by rw [hK', card_insert_of_notMem ib.notMem]; omega
  have PK' : P ⊆ K' := (PE wP).trans (subset_insert _ _)
  have sK' : s ∈ K' := mem_insert_of_mem (mem_erase.mpr ⟨ws.symm, sK⟩)
  have cr' : ∀ x ∈ K', x ∉ P → x ≠ s → Crit R K' x := by
    intro x hx xP xs
    rcases mem_insert.mp hx with rfl | hx
    · unfold Crit
      rwa [hK', erase_insert ib.notMem]
    · obtain ⟨xw, xK⟩ := mem_erase.mp hx
      obtain ⟨e₁, e₂, c, n₁, n₂⟩ := erase_pair wK xK xw.symm
      have bx : b ≠ x := by rintro rfl; exact bK xK
      unfold Crit
      rw [hK', erase_swap bx]
      refine o.step hk (insert_subset (by simp [ws.symm, xs.symm, sK]) fun p hp => ?_) (by omega)
        n₁ n₂ (fun q => bK (mem_of_mem_erase (mem_of_mem_erase q))) ?_ ?_ ?_
      · exact mem_erase.mpr ⟨fun e => xP (e ▸ hp), PE wP hp⟩
      · rw [e₁]
        exact cr₁ x xK xP xs xw
      · rwa [e₂]
      · rw [e₂]
        exact cw
  by_cases another : ∃ w' ∈ K', w' ∈ Ω ∧ w' ≠ s
  · exact ⟨K', PK', cK', sK', another, cr'⟩
  push Not at another
  -- almost all goods lie in tops, so another open good does
  let X := (K' \ P).erase s
  have memX : ∀ x, x ∈ X ↔ x ≠ s ∧ x ∈ K' ∧ x ∉ P := fun x => by simp [X]
  have cX : X.card + 1 + P.card = k := by
    have a := card_erase_add_one (show s ∈ K' \ P from mem_sdiff.mpr ⟨sK', h.hs⟩)
    have b := card_sdiff_add_card_eq_card PK'
    change X.card + 1 = _ at a
    omega
  have three := card_tops (R := R) (K := K') (X := X)
    (fun x hx => cr' x ((memX x).mp hx).2.1 ((memX x).mp hx).2.2 ((memX x).mp hx).1)
    (fun x hx y hy xy p px py => by
      obtain ⟨xs, xK, xP⟩ := (memX x).mp hx
      obtain ⟨ys, yK, yP⟩ := (memX y).mp hy
      exact disjoint_crit hk hΩ PK' cK' sΩ sK' xs.symm ys.symm xK xP yK yP xy (cr' x xK xP xs)
        (cr' y yK yP ys) px py)
  have disj : Disjoint (tops R K' X) (insert s P) := disjoint_right.mpr fun p hp => by
    rcases mem_insert.mp hp with rfl | hp
    · exact notMem_tops sK' (by simp [X])
    · exact notMem_tops (PK' hp) fun q => ((memX p).mp q).2.2 hp
  obtain ⟨t, tΩ, ts, tT⟩ : ∃ t ∈ Ω, t ≠ s ∧ t ∈ tops R K' X := by
    by_contra! none
    have d : Disjoint (Ω.erase s) (tops R K' X ∪ insert s P) := disjoint_left.mpr fun t ht ht' => by
      obtain ⟨ts, tΩ⟩ := mem_erase.mp ht
      rcases mem_union.mp ht' with q | q
      · exact none t tΩ ts q
      · rcases mem_insert.mp q with rfl | q
        · exact ts rfl
        · exact (hΩ t tΩ).1 q
    have a := card_le_univ (Ω.erase s ∪ (tops R K' X ∪ insert s P))
    rw [card_union_of_disjoint d, card_union_of_disjoint disj, card_insert_of_notMem h.hs] at a
    have := card_erase_add_one sΩ
    omega
  obtain ⟨x, hx, ht⟩ := mem_tops.mp tT
  obtain ⟨xs, xK, xP⟩ := (memX x).mp hx
  have tK' : t ∉ K' := fun q => ts (another t q tΩ)
  have tx : t ≠ x := by rintro rfl; exact tK' xK
  have cx := card_erase_add_one xK
  refine ⟨insert t (K'.erase x), fun p hp => mem_insert_of_mem (mem_erase.mpr
    ⟨fun e => xP (e ▸ hp), PK' hp⟩), ?_, mem_insert_of_mem (mem_erase.mpr ⟨xs.symm, sK'⟩),
    ⟨t, mem_insert_self _ _, tΩ, ts⟩, fun y hy yP ys => ?_⟩
  · rw [card_insert_of_notMem ht.notMem]
    omega
  · rcases mem_insert.mp hy with rfl | hy
    · unfold Crit
      rwa [erase_insert ht.notMem]
    · obtain ⟨yx, yK⟩ := mem_erase.mp hy
      exact swap_crit hk hΩ PK' cK' sΩ sK' xs.symm ys.symm xK xP yK yP yx.symm (cr' x xK xP xs)
        (cr' y yK yP ys) ht tx

include hk hΩ count hσ in
/-- A bundle with three open goods is not critical everywhere. -/
private theorem no_three {K : Finset G} (PK : P ⊆ K) (cK : K.card = k)
    (cr : ∀ x ∈ K, x ∉ P → Crit R K x) {a b c : G} (ha : a ∈ Ω) (hb : b ∈ Ω) (hc : c ∈ Ω)
    (aK : a ∈ K) (bK : b ∈ K) (cK' : c ∈ K) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  refine no_room count hσ PK cK cr fun x hx xP y hy yP xy p px py => ?_
  obtain ⟨w, hw, wK, wx, wy⟩ : ∃ w ∈ Ω, w ∈ K ∧ w ≠ x ∧ w ≠ y := by
    by_cases h₁ : a ≠ x ∧ a ≠ y
    · exact ⟨a, ha, aK, h₁⟩
    by_cases h₂ : b ≠ x ∧ b ≠ y
    · exact ⟨b, hb, bK, h₂⟩
    refine ⟨c, hc, cK', ?_⟩
    grind
  exact disjoint_crit hk hΩ PK cK hw wK wx wy hx xP hy yP xy (cr x hx xP) (cr y hy yP) px py

include hk h hΩ count hσ in
/-- **At most `2 + σ` goods are open.** -/
theorem Sole.card_le (sΩ : s ∈ Ω) (hP : P.card + 2 ≤ k) : Ω.card ≤ 2 + σ := by
  classical
  by_contra! big
  obtain ⟨K, g⟩ := exists_good hk h hΩ count sΩ (by omega) hP
  obtain ⟨PK, cK, sK, ⟨w, wK, wΩ, ws⟩, cr₀⟩ := g
  have wP := (hΩ w wΩ).1
  have PE : ∀ {x}, x ∉ P → P ⊆ K.erase x := fun hx p hp =>
    mem_erase.mpr ⟨fun e => hx (e ▸ hp), PK hp⟩
  have cE := card_erase_add_one sK
  -- `s` is critical as well
  have cs : Crit R K s := by
    obtain ⟨b, c, d, hb⟩ := (hΩ w wΩ).2.exists_cyc hk (U := K.erase s)
      (insert_subset (mem_erase.mpr ⟨ws, wK⟩) (PE h.hs)) (by omega)
    exact crit_sink hk h count hσ PK cK sK cr₀ ⟨c, d, hb⟩
  have cr : ∀ x ∈ K, x ∉ P → Crit R K x := fun x hx xP => by
    by_cases xs : x = s
    · exact xs ▸ cs
    · exact cr₀ x hx xP xs
  -- no third open good in `K`
  have two : ∀ t ∈ Ω, t ∈ K → t = s ∨ t = w := by
    intro t tΩ tK
    by_contra! q
    exact no_three hk hΩ count hσ PK cK cr sΩ wΩ tΩ sK wK tK ws.symm q.1.symm q.2.symm
  obtain ⟨y, z, hsyz⟩ := cs
  obtain ⟨y', z', hwyz⟩ := cr w wK wP
  have ms := hsyz.inCyc_iff
  have mw := hwyz.inCyc_iff
  have wnotin : ¬ R.InCyc (K.erase s) w := fun q => q.notMem (mem_erase.mpr ⟨ws, wK⟩)
  have snotin : ¬ R.InCyc (K.erase w) s := fun q => q.notMem (mem_erase.mpr ⟨ws.symm, sK⟩)
  obtain ⟨e₁, e₂, cW, n₁, n₂⟩ := erase_pair sK wK ws.symm
  have PW : P ⊆ (K.erase s).erase w := fun p hp =>
    mem_erase.mpr ⟨fun e => wP (e ▸ hp), PE h.hs hp⟩
  -- a third open good in the tops at `s` and `w` does not lie in both
  have notBoth : ∀ t ∈ Ω, t ∉ K → R.InCyc (K.erase s) t → R.InCyc (K.erase w) t → False := by
    intro t tΩ tK t₁ t₂
    refine h.no_shared hk PW (by omega) n₁ n₂ (x := w) (t := t) ?_ ?_ ?_ ?_
    · rw [e₁]
      exact cr w wK wP
    · rwa [e₁]
    · rwa [e₂]
    · have tW : t ∉ (K.erase s).erase w := fun q => tK (mem_of_mem_erase (mem_of_mem_erase q))
      obtain ⟨a, b, c, ha⟩ := (hΩ t tΩ).2.exists_cyc hk (U := insert t ((K.erase s).erase w))
        (insert_subset_insert _ PW) (by rw [card_insert_of_notMem tW]; omega)
      exact ⟨a, b, c, ha⟩
  -- disjointness of all other pairs of tops
  have dis : ∀ x ∈ K, x ∉ P → ∀ x' ∈ K, x' ∉ P → x ≠ x' → ¬ (x = s ∧ x' = w) →
      ¬ (x = w ∧ x' = s) → ∀ p, R.InCyc (K.erase x) p → R.InCyc (K.erase x') p → False := by
    intro x hx xP x' hx' xP' ne a b p px px'
    by_cases q : s ≠ x ∧ s ≠ x'
    · exact disjoint_crit hk hΩ PK cK sΩ sK q.1 q.2 hx xP hx' xP' ne (cr x hx xP) (cr x' hx' xP')
        px px'
    · refine disjoint_crit hk hΩ PK cK wΩ wK ?_ ?_ hx xP hx' xP' ne (cr x hx xP) (cr x' hx' xP')
        px px' <;> grind
  -- the tops at `s` and `w` meet, otherwise there is no room
  obtain ⟨p, p₁, p₂⟩ : ∃ p, R.InCyc (K.erase s) p ∧ R.InCyc (K.erase w) p := by
    by_contra! none
    refine no_room count hσ PK cK cr fun x hx xP x' hx' xP' ne p px px' => ?_
    by_cases a : x = s ∧ x' = w
    · obtain ⟨rfl, rfl⟩ := a
      exact none p px px'
    by_cases b : x = w ∧ x' = s
    · obtain ⟨rfl, rfl⟩ := b
      exact none p px' px
    exact dis x hx xP x' hx' xP' ne a b p px px'
  have ps : p ≠ s := by rintro rfl; exact snotin p₂
  have pw : p ≠ w := by rintro rfl; exact wnotin p₁
  -- they share both other goods
  have same : ∀ t, t ≠ s → t ≠ w → (R.InCyc (K.erase s) t ↔ R.InCyc (K.erase w) t) := by
    by_contra! ex
    have single : ∀ a b, R.InCyc (K.erase s) a → ¬ R.InCyc (K.erase w) a → a ≠ s →
        R.InCyc (K.erase w) b → ¬ R.InCyc (K.erase s) b → b ≠ w → False := by
      intro a b a₁ a₂ as b₁ b₂ bw
      refine h.no_single hk PW (by omega) n₁ n₂ (x := w) (y := p) (z := a) (w := b)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ as bw
      · rw [e₂]
        exact ⟨y, z, hsyz⟩
      · rwa [e₂]
      · rwa [e₂]
      · rw [e₁]
        exact cr w wK wP
      · rwa [e₁]
      · rwa [e₁]
      · rintro rfl
        exact a₂ p₂
      · rintro rfl
        exact b₂ p₁
      · rintro rfl
        exact a₂ b₁
    have sy : y ≠ s := hsyz.ab.symm
    have sz : z ≠ s := hsyz.ca
    have wy : y' ≠ w := hwyz.ab.symm
    have wz : z' ≠ w := hwyz.ca
    have yz := hsyz.bc
    have yz' := hwyz.bc
    have s₁ := single y y'
    have s₂ := single y z'
    have s₃ := single z y'
    have s₄ := single z z'
    simp only [ms, mw] at *
    grind
  -- a third open good lies in a top
  have crX : 3 * ((K \ P).erase w).card ≤ (tops R K ((K \ P).erase w)).card :=
    card_tops (fun x hx => cr x (mem_sdiff.mp (mem_of_mem_erase hx)).1
      (mem_sdiff.mp (mem_of_mem_erase hx)).2) fun x hx x' hx' ne p px px' => by
        obtain ⟨xw, hx⟩ := mem_erase.mp hx
        obtain ⟨xw', hx'⟩ := mem_erase.mp hx'
        exact dis x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 x' (mem_sdiff.mp hx').1
          (mem_sdiff.mp hx').2 ne (fun q => xw' q.2) (fun q => xw q.1) p px px'
  have cX : ((K \ P).erase w).card + 1 + P.card = k := by
    have a := card_erase_add_one (show w ∈ K \ P from mem_sdiff.mpr ⟨wK, wP⟩)
    have b := card_sdiff_add_card_eq_card PK
    omega
  have disj : Disjoint (tops R K ((K \ P).erase w)) (insert w P) := by
    refine disjoint_right.mpr fun p hp => ?_
    rcases mem_insert.mp hp with rfl | hp
    · exact notMem_tops wK (by simp)
    · exact notMem_tops (PK hp) (by simp [hp])
  obtain ⟨t, tΩ, ts, tw, tT⟩ : ∃ t ∈ Ω, t ≠ s ∧ t ≠ w ∧ t ∈ tops R K ((K \ P).erase w) := by
    by_contra! none
    have d : Disjoint ((Ω.erase s).erase w) (tops R K ((K \ P).erase w) ∪ insert w P) :=
      disjoint_left.mpr fun t ht ht' => by
        obtain ⟨tw, ht⟩ := mem_erase.mp ht
        obtain ⟨ts, tΩ⟩ := mem_erase.mp ht
        rcases mem_union.mp ht' with q | q
        · exact none t tΩ ts tw q
        · rcases mem_insert.mp q with rfl | q
          · exact tw rfl
          · exact (hΩ t tΩ).1 q
    have a := card_le_univ ((Ω.erase s).erase w ∪ (tops R K ((K \ P).erase w) ∪ insert w P))
    rw [card_union_of_disjoint d, card_union_of_disjoint disj, card_insert_of_notMem wP] at a
    have a₁ := card_erase_add_one sΩ
    have a₂ := card_erase_add_one (show w ∈ Ω.erase s from mem_erase.mpr ⟨ws, wΩ⟩)
    omega
  obtain ⟨x, hx, ht⟩ := mem_tops.mp tT
  obtain ⟨xw, hx⟩ := mem_erase.mp hx
  obtain ⟨xK, xP⟩ := mem_sdiff.mp hx
  have tK : t ∉ K := fun q => (two t tΩ q).elim ts tw
  have tx : t ≠ x := by rintro rfl; exact tK xK
  by_cases xs : x = s
  · subst xs
    exact notBoth t tΩ tK ht ((same t ts tw).mp ht)
  -- bring `t` into the bundle
  have cx := card_erase_add_one xK
  refine no_three hk hΩ count hσ (K := insert t (K.erase x))
    ((PE xP).trans (subset_insert _ _)) (by rw [card_insert_of_notMem ht.notMem]; omega)
    (fun a ha aP => ?_) sΩ wΩ tΩ (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm xs, sK⟩))
    (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm xw, wK⟩)) (mem_insert_self _ _) ws.symm ts.symm
    tw.symm
  rcases mem_insert.mp ha with rfl | ha
  · unfold Crit
    rwa [erase_insert ht.notMem]
  · obtain ⟨ax, aK⟩ := mem_erase.mp ha
    by_cases as : a = s
    · subst as
      exact swap_crit hk hΩ PK cK wΩ wK (Ne.symm xw) ws xK xP aK aP ax.symm (cr x xK xP)
        (cr a aK aP) ht tx
    · exact swap_crit hk hΩ PK cK sΩ sK (Ne.symm xs) (Ne.symm as) xK xP aK aP ax.symm (cr x xK xP)
        (cr a aK aP) ht tx

end Main

end QuotaRule

end BivaluedImpossibility
