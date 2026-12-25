/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import BivaluedImpossibility.Checker
public import Mathlib.Data.List.Range
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs

/-!
# An accepted certificate is a proof

A branch of a certificate names goods by numbers. `Branch.Good` says that an assignment `g` of
actual goods to these numbers satisfies everything the branch records.
-/

@[expose] public section

namespace BivaluedImpossibility

variable {H : Type*} {σ : Option H} {T : TwoSlot H σ} {g : ℕ → H}

/-- `g` names `n` different goods. -/
def Names (g : ℕ → H) (n : ℕ) : Prop := ∀ i < n, ∀ j < n, g i = g j → i = j

theorem Names.ne {n i j : ℕ} (h : Names g n) (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    g i ≠ g j := fun e => ne (h i hi j hj e)

structure Branch.Good (T : TwoSlot H σ) (g : ℕ → H) (s : Branch) : Prop where
  names : Names g s.n
  tops : ∀ t ∈ s.tops, t.1 < s.n ∧ t.2.1 < s.n ∧ t.2.2.1 < s.n ∧ t.2.2.2 < s.n ∧
    IsTop T.β (g t.1) (g t.2.1) (g t.2.2.1) (g t.2.2.2)
  bits : ∀ b ∈ s.bits, b.1 < s.n ∧ b.2.1 < s.n ∧ b.2.2.1 < s.n ∧
    (T.β (g b.1) (g b.2.1) (g b.2.2.1) ↔ b.2.2.2 = true)
  full : ∀ v ∈ s.full, v < s.n ∧ ∀ y, y ≠ g v → y ≠ g 0 → T.β (g v) (g 0) y
  tri : ∀ v ∈ s.tri, v < s.n ∧ ∃ a b c, IsTop T.β (g v) a b c

/-- The membership facts hold for the goods named by `g`. -/
def MemberGood (T : TwoSlot H σ) (g : ℕ → H) (n : ℕ) (mem : List Member) : Prop :=
  ∀ e ∈ mem, e.1 < n ∧ e.2.1 < n ∧ (InTop T.β (g e.1) (g e.2.1) ↔ e.2.2 = true)

theorem topBit_sound {β : H → H → H → Prop} {n u a b c x y : ℕ} {s : Bool} (hg : Names g n)
    (h : IsTop β (g u) (g a) (g b) (g c)) (ha : a < n) (hb : b < n) (hc : c < n) (hu : u < n)
    (hx : x < n) (hy : y < n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y)
    (e : topBit a b c x y = some s) : β (g u) (g x) (g y) ↔ s = true := by
  have nx : ∀ {d}, d < n → x ≠ d → g x ≠ g d := fun hd => hg.ne hx hd
  have ny : ∀ {d}, d < n → y ≠ d → g y ≠ g d := fun hd => hg.ne hy hd
  unfold topBit at e
  simp only [cond_eq_ite, beq_iff_eq, Bool.or_eq_true] at e
  split_ifs at e with h1 h2 h3 h4
  · subst h1
    obtain rfl := Option.some.inj e
    by_cases yb : y = b
    · subst yb; simp [h.lab]
    by_cases yc : y = c
    · subst yc; simp [h.wac, yb]
    · simp [h.wa _ (ny hu yu) (ny ha xy.symm) (ny hb yb) (ny hc yc), yb]
  · subst h2
    obtain rfl := Option.some.inj e
    by_cases yc : y = c
    · subst yc; simp [h.lbc]
    by_cases ya : y = a
    · subst ya; simp [h.wba, yc]
    · simp [h.wb _ (ny hu yu) (ny ha ya) (ny hb xy.symm) (ny hc yc), yc]
  · subst h3
    obtain rfl := Option.some.inj e
    by_cases ya : y = a
    · subst ya; simp [h.lca]
    by_cases yb : y = b
    · subst yb; simp [h.wcb, ya]
    · simp [h.wc _ (ny hu yu) (ny ha ya) (ny hb yb) (ny hc xy.symm), ya]
  · obtain rfl := Option.some.inj e
    rcases h4 with (rfl | rfl) | rfl
    · simp [h.la _ (nx hu xu) (nx ha h1) (nx hb h2) (nx hc h3)]
    · simp [h.lb _ (nx hu xu) (nx ha h1) (nx hb h2) (nx hc h3)]
    · simp [h.lc _ (nx hu xu) (nx ha h1) (nx hb h2) (nx hc h3)]

theorem topsBit_sound {n u x y : ℕ} {s : Bool} (hg : Names g n) (hu : u < n) (hx : x < n)
    (hy : y < n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y) :
    ∀ l : List (ℕ × ℕ × ℕ × ℕ), (∀ t ∈ l, t.1 < n ∧ t.2.1 < n ∧ t.2.2.1 < n ∧ t.2.2.2 < n ∧
      IsTop T.β (g t.1) (g t.2.1) (g t.2.2.1) (g t.2.2.2)) →
      topsBit l u x y = some s → (T.β (g u) (g x) (g y) ↔ s = true)
  | [], _, e => by simp [topsBit] at e
  | (v, a, b, c) :: r, h, e => by
    have hr := topsBit_sound (s := s) hg hu hx hy xu yu xy r fun t ht =>
      h t (List.mem_cons_of_mem _ ht)
    unfold topsBit at e
    simp only [cond_eq_ite, beq_iff_eq] at e
    split_ifs at e with hv
    · subst hv
      obtain ⟨_, ha, hb, hc, t⟩ := h _ List.mem_cons_self
      cases k : topBit a b c x y with
      | none =>
        rw [k] at e
        exact hr e
      | some s' =>
        rw [k] at e
        obtain rfl := Option.some.inj e
        exact topBit_sound hg t ha hb hc hu hx hy xu yu xy k
    · exact hr e

theorem decBit_sound {u x y : ℕ} {s : Bool} :
    ∀ l : List (ℕ × ℕ × ℕ × Bool), (∀ b ∈ l, (T.β (g b.1) (g b.2.1) (g b.2.2.1) ↔
      b.2.2.2 = true)) → decBit l u x y = some s → (T.β (g u) (g x) (g y) ↔ s = true)
  | [], _, e => by simp [decBit] at e
  | (v, a, b, s') :: r, h, e => by
    unfold decBit at e
    simp only [cond_eq_ite, Bool.and_eq_true, beq_iff_eq] at e
    split_ifs at e with hv
    · obtain ⟨rfl, rfl, rfl⟩ := hv
      obtain rfl := Option.some.inj e
      exact h _ List.mem_cons_self
    · exact decBit_sound r (fun t ht => h t (List.mem_cons_of_mem _ ht)) e

theorem fullBit_sound {n u x y : ℕ} {b : Bool} (hg : Names g n) (hu : u < n) (hx : x < n)
    (hy : y < n) (yu : y ≠ u) (xy : x ≠ y) {l : List ℕ}
    (h : ∀ v ∈ l, v < n ∧ ∀ y, y ≠ g v → y ≠ g 0 → T.β (g v) (g 0) y)
    (e : fullBit l u x = some b) : T.β (g u) (g x) (g y) ↔ b = true := by
  unfold fullBit at e
  simp only [cond_eq_ite, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at e
  split_ifs at e with k
  obtain ⟨rfl, k⟩ := k
  obtain rfl := Option.some.inj e
  exact iff_of_true ((h u k).2 _ (hg.ne hy hu yu) (hg.ne hy hx xy.symm)) rfl

variable {s : Branch}

theorem known_sound {u x y : ℕ} {b : Bool} (hs : s.Good T g) (hu : u < s.n) (hx : x < s.n)
    (hy : y < s.n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y) (e : s.known u x y = some b) :
    T.β (g u) (g x) (g y) ↔ b = true := by
  unfold Branch.known at e
  cases k : topsBit s.tops u x y with
  | none =>
    rw [k] at e
    cases k' : fullBit s.full u x with
    | none =>
      simp only [Option.orElse_none, k'] at e
      exact decBit_sound _ (fun b hb => (hs.bits b hb).2.2.2) e
    | some b' =>
      simp only [Option.orElse_none, k'] at e
      obtain rfl := Option.some.inj e
      exact fullBit_sound hs.names hu hx hy yu xy hs.full k'
  | some b' =>
    rw [k] at e
    obtain rfl := Option.some.inj e
    exact topsBit_sound hs.names hu hx hy xu yu xy _ hs.tops k

theorem yes_sound {u x y : ℕ} (hs : s.Good T g) (hu : u < s.n) (hx : x < s.n)
    (hy : y < s.n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y) (e : s.yes u x y = true) :
    T.β (g u) (g x) (g y) := by
  unfold Branch.yes at e
  split at e
  · exact (known_sound hs hu hx hy xu yu xy ‹_›).mpr rfl
  · simp at e

theorem no_sound {u x y : ℕ} (hs : s.Good T g) (hu : u < s.n) (hx : x < s.n)
    (hy : y < s.n) (xu : x ≠ u) (yu : y ≠ u) (xy : x ≠ y) (e : s.no u x y = true) :
    ¬ T.β (g u) (g x) (g y) := by
  unfold Branch.no at e
  split at e
  · exact fun h => Bool.false_ne_true ((known_sound hs hu hx hy xu yu xy ‹_›).mp h)
  · simp at e

theorem differ4_iff {n a b c d : ℕ} : differ4 n a b c d = true ↔
    (a < n ∧ b < n ∧ c < n ∧ d < n) ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  simp only [differ4, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
  tauto

/-! ## Naming the goods of a top -/

/-- Name one more good, unless it already has a name. -/
theorem Names.place {n : ℕ} (h : Names g n) (X : H) :
    ∃ i, ∃ g' : ℕ → H, i ≤ n ∧ (∀ j < n, g' j = g j) ∧ Names g' (bif i == n then n + 1 else n) ∧
      i < (bif i == n then n + 1 else n) ∧ g' i = X ∧ (i = n ↔ ∀ j < n, g j ≠ X) := by
  by_cases hX : ∃ i < n, g i = X
  · obtain ⟨i, hi, e⟩ := hX
    have ne : (i == n) = false := by simp; omega
    refine ⟨i, g, hi.le, fun _ _ => rfl, by simpa [ne] using h, by simpa [ne] using hi, e, ?_⟩
    exact ⟨fun k => absurd k hi.ne, fun k => absurd e (k i hi)⟩
  · push Not at hX
    refine ⟨n, Function.update g n X, le_rfl, fun j hj => Function.update_of_ne hj.ne _ _, ?_,
      by simp, by simp, ⟨fun _ => hX, fun _ => rfl⟩⟩
    simp only [beq_self_eq_true, Bool.cond_true]
    intro i hi j hj e
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
    · rw [Function.update_of_ne hi'.ne, Function.update_of_ne hj'.ne] at e
      exact h i hi' j hj' e
    · rw [Function.update_of_ne hi'.ne, Function.update_self] at e
      exact absurd e (hX i hi')
    · rw [Function.update_of_ne hj'.ne, Function.update_self] at e
      exact absurd e.symm (hX j hj')
    · rfl

theorem memberOk_iff {mem : List Member} {n v a b c : ℕ} {β : H → H → H → Prop}
    (hg : Names g n) (hm : ∀ e ∈ mem, e.1 < n ∧ e.2.1 < n ∧
      (InTop β (g e.1) (g e.2.1) ↔ e.2.2 = true)) (ha : a < n) (hb : b < n) (hc : c < n)
    (h : IsTop β (g v) (g a) (g b) (g c)) : memberOk mem v a b c = true := by
  unfold memberOk
  rw [List.all_eq_true]
  rintro ⟨v', x, t⟩ he
  obtain ⟨_, hx, k⟩ := hm _ he
  by_cases e : v' = v
  · subst e
    rw [h.inTop_iff] at k
    have q : ∀ d < n, (g x = g d ↔ x = d) := fun d hd => ⟨hg x hx d hd, fun e => by rw [e]⟩
    simp only [q a ha, q b hb, q c hc] at k
    cases t <;> simp at k ⊢ <;> tauto
  · simp [e]

/-- Every top is covered by `choices`. -/
theorem choices_sound {mem : List Member} {n v : ℕ} {β : H → H → H → Prop} (hg : Names g n)
    (hm : ∀ e ∈ mem, e.1 < n ∧ e.2.1 < n ∧ (InTop β (g e.1) (g e.2.1) ↔ e.2.2 = true))
    (hv : v < n) {A B C : H} (h : IsTop β (g v) A B C) :
    ∃ p ∈ choices mem n v, ∃ g' : ℕ → H, (∀ j < n, g' j = g j) ∧ n ≤ p.2.2.2 ∧
      Names g' p.2.2.2 ∧ p.1 < p.2.2.2 ∧ p.2.1 < p.2.2.2 ∧ p.2.2.1 < p.2.2.2 ∧
      IsTop β (g' v) (g' p.1) (g' p.2.1) (g' p.2.2.1) := by
  classical
  -- rotate so that the first good has the smallest name
  let r : H → ℕ := fun X => if hX : ∃ i, i < n ∧ g i = X then Nat.find hX else n
  have rlt : ∀ X, (∃ i, i < n ∧ g i = X) → r X < n ∧ g (r X) = X := by
    intro X hX
    simp only [r, hX, dite_true]
    exact Nat.find_spec hX
  have req : ∀ X, ¬ (∃ i, i < n ∧ g i = X) → r X = n := fun X hX => by simp only [r, hX, dite_false]
  have rle : ∀ X, r X ≤ n := by
    intro X
    by_cases hX : ∃ i, i < n ∧ g i = X
    · exact (rlt X hX).1.le
    · exact (req X hX).le
  have run : ∀ X i, i < n → g i = X → r X = i := by
    intro X i hi e
    obtain ⟨a, b⟩ := rlt X ⟨i, hi, e⟩
    exact hg _ a _ hi (b.trans e.symm)
  obtain ⟨A, B, C, h, hAB, hAC⟩ : ∃ A B C, IsTop β (g v) A B C ∧ r A ≤ r B ∧ r A ≤ r C := by
    rcases le_total (r A) (r B) with ab | ab <;> rcases le_total (r B) (r C) with bc | bc <;>
      rcases le_total (r A) (r C) with ac | ac
    · exact ⟨A, B, C, h, ab, ac⟩
    · exact ⟨A, B, C, h, ab, ab.trans bc⟩
    · exact ⟨A, B, C, h, ab, ac⟩
    · exact ⟨C, A, B, h.rotate.rotate, ac, bc⟩
    · exact ⟨B, C, A, h.rotate, bc, ab⟩
    · exact ⟨B, C, A, h.rotate, bc, ab⟩
    · exact ⟨C, A, B, h.rotate.rotate, bc.trans ab, bc⟩
    · exact ⟨C, A, B, h.rotate.rotate, ac, bc⟩
  obtain ⟨a, g₁, ha, k₁, n₁, a₁, e₁, f₁⟩ := hg.place A
  set N₁ := bif a == n then n + 1 else n with hN₁
  have nN₁ : n ≤ N₁ := by rw [hN₁]; cases a == n <;> simp
  obtain ⟨b, g₂, hb, k₂, n₂, b₂, e₂, f₂⟩ := n₁.place B
  set N₂ := bif b == N₁ then N₁ + 1 else N₁ with hN₂
  have nN₂ : N₁ ≤ N₂ := by rw [hN₂]; cases b == N₁ <;> simp
  obtain ⟨c, g₃, hc, k₃, n₃, c₃, e₃, f₃⟩ := n₂.place C
  set N₃ := bif c == N₂ then N₂ + 1 else N₂ with hN₃
  have nN₃ : N₂ ≤ N₃ := by rw [hN₃]; cases c == N₂ <;> simp
  have ga : g₃ a = A := by rw [k₃ a (a₁.trans_le nN₂), k₂ a a₁, e₁]
  have gb : g₃ b = B := by rw [k₃ b b₂, e₂]
  have old : ∀ j < n, g₃ j = g j := fun j hj => by
    rw [k₃ j (hj.trans_le (nN₁.trans nN₂)), k₂ j (hj.trans_le nN₁), k₁ j hj]
  have gv : g₃ v = g v := old v hv
  have aN : a < N₃ := a₁.trans_le (nN₂.trans nN₃)
  have bN : b < N₃ := b₂.trans_le nN₃
  have vN : v < N₃ := hv.trans_le (nN₁.trans (nN₂.trans nN₃))
  have top : IsTop β (g₃ v) (g₃ a) (g₃ b) (g₃ c) := by rw [ga, gb, e₃, gv]; exact h
  have av : a ≠ v := fun e => top.ua (by rw [e])
  have bv : b ≠ v := fun e => top.ub (by rw [e])
  have cv : c ≠ v := fun e => top.uc (by rw [e])
  have cb : c ≠ b := fun e => top.bc (by rw [e])
  have ba : a ≠ b := fun e => top.ab (by rw [e])
  have ca : c ≠ a := fun e => top.ca (by rw [e])
  -- the first good has the smallest number
  have small : ∀ X d, r A ≤ r X → g₃ d = X → d < N₃ → a ≠ d → a < d := by
    intro X d hX hd dN ne
    by_contra! lt
    have da : d < a := lt_of_le_of_ne lt (Ne.symm ne)
    have dn : d < n := da.trans_le ha
    have rd : r X = d := run X d dn (by rw [← old d dn, hd])
    have ra : r A = a := by
      by_cases an : a = n
      · rw [an]
        exact req A fun ⟨i, hi, e⟩ => (f₁.mp an) i hi e
      · exact run A a (lt_of_le_of_ne ha an) (by rw [← old a (lt_of_le_of_ne ha an), ga])
    omega
  have ab : a < b := small B b hAB gb bN ba
  have ac : a < c := small C c hAC e₃ c₃ (Ne.symm ca)
  have ok : memberOk mem v a b c = true := by
    refine memberOk_iff (g := g₃) n₃ (fun e he => ?_) aN bN c₃ top
    obtain ⟨x, y, z⟩ := hm e he
    have le : n ≤ N₃ := nN₁.trans (nN₂.trans nN₃)
    exact ⟨x.trans_le le, y.trans_le le, by rw [old _ x, old _ y]; exact z⟩
  refine ⟨(a, b, c, N₃), ?_, g₃, old, nN₁.trans (nN₂.trans nN₃), n₃, aN, bN, c₃, top⟩
  unfold choices
  rw [List.mem_flatMap]
  refine ⟨a, List.mem_range.mpr (Nat.lt_succ_of_le ha), ?_⟩
  rw [show (a == v) = false by simpa using av, Bool.cond_false, List.mem_flatMap]
  refine ⟨b, List.mem_range.mpr (Nat.lt_succ_of_le hb), ?_⟩
  rw [show (b == v || !(Nat.blt a b)) = false by simp [bv, ab], Bool.cond_false, List.mem_flatMap]
  refine ⟨c, List.mem_range.mpr (Nat.lt_succ_of_le hc), ?_⟩
  rw [show (c == v || !(Nat.blt a c) || c == b || !(memberOk mem v a b c)) = false by
    simp [cv, ac, cb, ok], Bool.cond_false]
  exact List.mem_singleton.mpr rfl

/-! ## Soundness -/

theorem MemberGood.extend {n n' : ℕ} {mem : List Member} (h : MemberGood T g n mem) (le : n ≤ n')
    {g' : ℕ → H} (e : ∀ j < n, g' j = g j) : MemberGood T g' n' mem := by
  intro x hx
  obtain ⟨a, b, c⟩ := h x hx
  exact ⟨a.trans_le le, b.trans_le le, by rw [e _ a, e _ b]; exact c⟩

/-- Good `0` is the exceptional good, or there is none. -/
def Exceptional (σ : Option H) (ex : Bool) (g : ℕ → H) (n : ℕ) : Prop :=
  (ex = false → σ = none) ∧ (ex = true → σ = some (g 0) ∧ 0 < n)

theorem Exceptional.extend {n n' : ℕ} {ex : Bool} (h : Exceptional σ ex g n) (le : n ≤ n')
    {g' : ℕ → H} (e : ∀ j < n, g' j = g j) : Exceptional σ ex g' n' := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨a, b⟩ := h.2 x
  exact ⟨by rw [e 0 b]; exact a, b.trans_le le⟩

/-- What an accepted certificate proves: in mode `none` the branch is impossible; in mode
`some (b, v, l)` no possibility in the list `l` extends the branch. -/
def Refutes (T : TwoSlot H σ) (ex : Bool) (mem : List Member) (s : Branch) :
    Option (Bool × ℕ × List (ℕ × ℕ × ℕ × ℕ)) → Prop
  | none => ∀ g : ℕ → H, s.Good T g → MemberGood T g s.n mem → Exceptional σ ex g s.n → False
  | some (b, v, l) => ∀ p ∈ l, ∀ g : ℕ → H, (s.child b v p).Good T g →
      MemberGood T g (s.child b v p).n mem → Exceptional σ ex g (s.child b v p).n → False

/-- The branch stays consistent when goods are added. -/
theorem Branch.Good.extend {s : Branch} (hg : s.Good T g) {n' : ℕ} (le : s.n ≤ n') {g' : ℕ → H}
    (old : ∀ j < s.n, g' j = g j) (nm : Names g' n') (pos : 0 < s.n ∨ s.full = []) :
    Branch.Good T g' ⟨n', s.tops, s.bits, s.full, s.tri⟩ := by
  refine ⟨nm, fun q hq => ?_, fun b hb => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := hg.tops q hq
    refine ⟨a₁.trans_le le, a₂.trans_le le, a₃.trans_le le, a₄.trans_le le, ?_⟩
    rw [old _ a₁, old _ a₂, old _ a₃, old _ a₄]
    exact a₅
  · obtain ⟨b₁, b₂, b₃, b₄⟩ := hg.bits b hb
    refine ⟨b₁.trans_le le, b₂.trans_le le, b₃.trans_le le, ?_⟩
    rw [old _ b₁, old _ b₂, old _ b₃]
    exact b₄
  · obtain ⟨a, b⟩ := hg.full v hv
    have pos : 0 < s.n := pos.resolve_right fun e => by simp [e] at hv
    refine ⟨a.trans_le le, ?_⟩
    rw [old _ a, old _ pos]
    exact b
  · obtain ⟨a, b⟩ := hg.tri v hv
    refine ⟨a.trans_le le, ?_⟩
    rw [old _ a]
    exact b

theorem check_sound (T : TwoSlot H σ) (ex : Bool) (mem : List Member) : ∀ (c : Cert) (s : Branch)
    (o : Option (Bool × ℕ × List (ℕ × ℕ × ℕ × ℕ))), check ex mem c s o = true →
      Refutes T ex mem s o := by
  intro c
  induction c with
  | sad u x x' y y' =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, differ4_iff, Nat.blt_eq,
        Bool.not_eq_true', beq_eq_false_iff_ne] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, ux⟩, ux'⟩, uy⟩, uy'⟩, ⟨hx, hx', hy, hy'⟩, xx, xy, xy', xy₁, xy₂, yy⟩, a⟩,
        b⟩, c⟩, d⟩ := h
      have N := hg.names
      refine T.sad (g u) (g x) (g x') (g y) (g y') (N.ne hx hu ux.symm) (N.ne hx' hu ux'.symm)
        (N.ne hy hu uy.symm) (N.ne hy' hu uy'.symm) (N.ne hx hx' xx) (N.ne hx hy xy)
        (N.ne hx hy' xy') (N.ne hx' hy xy₁) (N.ne hx' hy' xy₂) (N.ne hy hy' yy) ?_ ?_ ?_ ?_
      · exact a.imp (no_sound hg hu hx hy ux.symm uy.symm xy)
          (no_sound hg hu hx hy' ux.symm uy'.symm xy')
      · exact b.imp (no_sound hg hu hx' hy ux'.symm uy.symm xy₁)
          (no_sound hg hu hx' hy' ux'.symm uy'.symm xy₂)
      · exact c.imp (yes_sound hg hu hx hy ux.symm uy.symm xy)
          (yes_sound hg hu hx' hy ux'.symm uy.symm xy₁)
      · exact d.imp (yes_sound hg hu hx hy' ux.symm uy'.symm xy')
          (yes_sound hg hu hx' hy' ux'.symm uy'.symm xy₂)
    · simp [check] at h
  | e13 x a b c =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, ha, hb, hc⟩, xa, xb, xc, ab, ac, bc⟩, p⟩, q⟩, r⟩, i⟩, j⟩, k⟩ := h
      have N := hg.names
      refine T.e13 (g x) (g a) (g b) (g c) (N.ne hx ha xa) (N.ne hx hb xb) (N.ne hx hc xc)
        (N.ne ha hb ab) (N.ne ha hc ac) (N.ne hb hc bc) ?_ ?_ ?_ ?_ ?_ ?_
      · exact p.imp (no_sound hg ha hx hb xa ab.symm xb) (no_sound hg ha hx hc xa ac.symm xc)
      · exact q.imp (no_sound hg hb hx ha xb ab xa) (no_sound hg hb hx hc xb bc.symm xc)
      · exact r.imp (no_sound hg hc hx ha xc ac xa) (no_sound hg hc hx hb xc bc xb)
      · exact i.imp (yes_sound hg ha hx hb xa ab.symm xb) (yes_sound hg hb hx ha xb ab xa)
      · exact j.imp (yes_sound hg ha hx hc xa ac.symm xc) (yes_sound hg hc hx ha xc ac xa)
      · exact k.imp (yes_sound hg hb hx hc xb bc.symm xc) (yes_sound hg hc hx hb xc bc xb)
    · simp [check] at h
  | e31 y a b c =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hy, ha, hb, hc⟩, ya, yb, yc, ab, ac, bc⟩, p⟩, q⟩, r⟩, i⟩, j⟩, k⟩ := h
      have N := hg.names
      refine T.e31 (g y) (g a) (g b) (g c) (N.ne hy ha ya) (N.ne hy hb yb) (N.ne hy hc yc)
        (N.ne ha hb ab) (N.ne ha hc ac) (N.ne hb hc bc) ?_ ?_ ?_ ?_ ?_ ?_
      · exact p.imp (yes_sound hg ha hb hy ab.symm ya yb.symm)
          (yes_sound hg ha hc hy ac.symm ya yc.symm)
      · exact q.imp (yes_sound hg hb ha hy ab yb ya.symm) (yes_sound hg hb hc hy bc.symm yb yc.symm)
      · exact r.imp (yes_sound hg hc ha hy ac yc ya.symm) (yes_sound hg hc hb hy bc yc yb.symm)
      · exact i.imp (no_sound hg ha hb hy ab.symm ya yb.symm) (no_sound hg hb ha hy ab yb ya.symm)
      · exact j.imp (no_sound hg ha hc hy ac.symm ya yc.symm) (no_sound hg hc ha hy ac yc ya.symm)
      · exact k.imp (no_sound hg hb hc hy bc.symm yb yc.symm) (no_sound hg hc hb hy bc yc yb.symm)
    · simp [check] at h
  | e22 x x' y y' =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, Bool.or_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx, hx', hy, hy'⟩, xx, xy, xy', xy₁, xy₂, yy⟩, p⟩, q⟩, i⟩, j⟩, k⟩, l⟩ := h
      have N := hg.names
      refine T.e22 (g x) (g x') (g y) (g y') (N.ne hx hx' xx) (N.ne hx hy xy) (N.ne hx hy' xy')
        (N.ne hx' hy xy₁) (N.ne hx' hy' xy₂) (N.ne hy hy' yy) ?_ ?_ ?_ ?_ ?_ ?_
      · exact p.imp (no_sound hg hx hx' hy xx.symm xy.symm xy₁) fun p =>
          p.imp (no_sound hg hx hx' hy' xx.symm xy'.symm xy₂) fun p =>
          p.imp (no_sound hg hx' hx hy xx xy₁.symm xy) (no_sound hg hx' hx hy' xx xy₂.symm xy')
      · exact q.imp (yes_sound hg hy hx hy' xy yy.symm xy') fun q =>
          q.imp (yes_sound hg hy hx' hy' xy₁ yy.symm xy₂) fun q =>
          q.imp (yes_sound hg hy' hx hy xy' yy xy) (yes_sound hg hy' hx' hy xy₂ yy xy₁)
      · exact i.imp (no_sound hg hy hx hy' xy yy.symm xy')
          (yes_sound hg hx hx' hy xx.symm xy.symm xy₁)
      · exact j.imp (no_sound hg hy' hx hy xy' yy xy) (yes_sound hg hx hx' hy' xx.symm xy'.symm xy₂)
      · exact k.imp (no_sound hg hy hx' hy' xy₁ yy.symm xy₂) (yes_sound hg hx' hx hy xx xy₁.symm xy)
      · exact l.imp (no_sound hg hy' hx' hy xy₂ yy xy₁) (yes_sound hg hx' hx hy' xx xy₂.symm xy')
    · simp [check] at h
  | un1 x a b c =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨hx, ha, hb, hc⟩, xa, xb, xc, ab, ac, bc⟩, p⟩, q⟩, r⟩, t⟩ := h
      have N := hg.names
      exact T.un1 (g x) (g a) (g b) (g c) (N.ne hx ha xa) (N.ne hx hb xb) (N.ne hx hc xc)
        (N.ne ha hb ab) (N.ne ha hc ac) (N.ne hb hc bc)
        (yes_sound hg hc hx ha xc ac xa p) (yes_sound hg hc hx hb xc bc xb q)
        (no_sound hg ha hx hb xa ab.symm xb r) (no_sound hg hb hx ha xb ab xa t)
    · simp [check] at h
  | un3 y a b c =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg _ _
      simp only [check, Bool.and_eq_true, differ4_iff] at h
      obtain ⟨⟨⟨⟨⟨⟨hy, ha, hb, hc⟩, ya, yb, yc, ab, ac, bc⟩, p⟩, q⟩, r⟩, t⟩ := h
      have N := hg.names
      exact T.un3 (g y) (g a) (g b) (g c) (N.ne hy ha ya) (N.ne hy hb yb) (N.ne hy hc yc)
        (N.ne ha hb ab) (N.ne ha hc ac) (N.ne hb hc bc)
        (yes_sound hg ha hb hy ab.symm ya yb.symm p) (yes_sound hg hb ha hy ab yb ya.symm q)
        (no_sound hg hc ha hy ac yc ya.symm r) (no_sound hg hc hb hy bc yc yb.symm t)
    · simp [check] at h
  | split u x y t f iht ihf =>
    rintro s (_ | ⟨b₀, v, l⟩) h
    · intro g hg hm he
      simp only [check, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hu, hx⟩, hy⟩, _⟩, _⟩, _⟩, h₁⟩, h₂⟩ := h
      by_cases k : T.β (g u) (g x) (g y)
      · refine iht _ none h₁ g ⟨hg.names, hg.tops, fun b hb => ?_, hg.full, hg.tri⟩ hm he
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨Nat.blt_eq.mp hu, Nat.blt_eq.mp hx, Nat.blt_eq.mp hy, by simpa using k⟩
        · exact hg.bits b hb
      · refine ihf _ none h₂ g ⟨hg.names, hg.tops, fun b hb => ?_, hg.full, hg.tri⟩ hm he
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨Nat.blt_eq.mp hu, Nat.blt_eq.mp hx, Nat.blt_eq.mp hy, by simpa using k⟩
        · exact hg.bits b hb
    · simp [check] at h
  | top v cs ih =>
    rintro s (_ | ⟨b₀, v', l⟩) h
    · intro g hg hm he
      simp only [check, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨⟨hv, k⟩, h⟩ := h
      obtain ⟨A, B, C, t⟩ : ∃ a b c, IsTop T.β (g v) a b c := by
        rcases T.top (g v) with t | ⟨s₀, e, ne, _⟩
        · exact t
        cases ex with
        | false => simp [he.1 rfl] at e
        | true =>
          simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
            List.contains_iff_mem, List.any_eq_true, Bool.and_eq_true] at k
          rcases k with rfl | k | ⟨⟨v', x, b⟩, hx, rfl, rfl⟩
          · rw [(he.2 rfl).1] at e
            exact absurd (Option.some.inj e) ne
          · exact (hg.tri v k).2
          · obtain ⟨b, c, t⟩ := ((hm _ hx).2.2).mpr rfl
            exact ⟨_, b, c, t⟩
      obtain ⟨p, hp, g', old, le, nm, h₁, h₂, h₃, t'⟩ := choices_sound hg.names hm hv t
      have pos : 0 < s.n := (Nat.zero_le v).trans_lt hv
      have gd := hg.extend le old nm (Or.inl pos)
      refine ih s (some (false, v, choices mem s.n v)) h p hp g' ⟨nm, fun q hq => ?_, gd.bits,
        gd.full, gd.tri⟩ (hm.extend le old) (he.extend le old)
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨hv.trans_le le, h₁, h₂, h₃, t'⟩
      · exact gd.tops q hq
    · simp [check] at h
  | sink v cs r ihc ihr =>
    rintro s (_ | ⟨b₀, v', l⟩) h
    · intro g hg hm he
      simp only [check, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      obtain ⟨⟨⟨⟨rfl, hv⟩, v₀⟩, h₁⟩, h₂⟩ := h
      obtain ⟨e₀, pos⟩ := he.2 rfl
      rcases T.top (g v) with t | ⟨s₀, e, ne, full, X, xu, xs, bx⟩
      · refine ihr _ none h₂ g ⟨hg.names, hg.tops, hg.bits, hg.full, fun w hw => ?_⟩ hm he
        rcases List.mem_cons.mp hw with rfl | hw
        · exact ⟨hv, t⟩
        · exact hg.tri w hw
      · rw [e₀] at e
        obtain rfl := Option.some.inj e
        obtain ⟨i, g', hi, old, nm, iN, ei, _⟩ := hg.names.place X
        have le : s.n ≤ bif i == s.n then s.n + 1 else s.n := by cases i == s.n <;> simp
        have gd := hg.extend le old nm (Or.inl pos)
        have i₀ : i ≠ 0 := by
          rintro rfl
          rw [old _ pos] at ei
          exact xs ei.symm
        have iv : i ≠ v := by
          rintro rfl
          rw [old _ hv] at ei
          exact xu ei.symm
        refine ihc s (some (true, v, beaters s.n v)) h₁
          (i, 0, 0, bif i == s.n then s.n + 1 else s.n) ?_ g' ⟨nm, gd.tops, fun b hb => ?_,
            fun w hw => ?_, gd.tri⟩ (hm.extend le old) (he.extend le old)
        · unfold beaters
          rw [List.mem_flatMap]
          exact ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), by simp [i₀, iv]⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · refine ⟨hv.trans_le le, iN, pos.trans_le le, ?_⟩
            rw [old _ hv, ei, old _ pos]
            exact iff_of_true bx rfl
          · exact gd.bits b hb
        · rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨hv.trans_le le, ?_⟩
            rw [old _ hv, old _ pos]
            exact full
          · exact gd.full w hw
    · simp [check] at h
  | nil =>
    rintro s (_ | ⟨b₀, v, _ | ⟨p, l⟩⟩) h
    · simp [check] at h
    · intro p hp
      simp at hp
    · simp [check] at h
  | cons c r ihc ihr =>
    rintro s (_ | ⟨b₀, v, _ | ⟨p, l⟩⟩) h
    · simp [check] at h
    · simp [check] at h
    · simp only [check, Bool.and_eq_true] at h
      intro q hq g hg hm he
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ihc _ none h.1 g hg hm he
      · exact ihr s (some (b₀, v, l)) h.2 q hq g hg hm he

end BivaluedImpossibility
