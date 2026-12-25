/-
Copyright (c) 2026 Tonerio Research. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tonerio Research (@tonerio) <research@tonerio.org>, https://tonerio.org
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Push

/-!
# Two free slots: the local theory and a verified certificate checker

Fix a set of goods that agent `0` holds in any case, so that only two more goods are to be
assigned to it. The bit `β u x y` says: when agent `0` holds `u` and the second slot is disputed
between a good `x` that both agents want and a good `y` that neither wants, agent `0` keeps `x`.

`TwoSlot` lists the facts about these bits that the proof uses. Each of them says that for a
splitting of four goods into wanted and unwanted ones some pair is stable (`sad`, `e13`, `e31`,
`e22`), or that stable pairs contain equally many wanted goods (`un1`, `un3`). In addition every
base `u` has a *top*: three goods that beat each other cyclically and beat all other goods. The
parameter `sink` allows one exceptional good that may beat all others at a base instead.

The consequences that are needed later (`Local.lean`) are finite case analyses. `check` verifies a
tree that records such an analysis, and `check_sound` proves that an accepted tree is a proof.
-/

@[expose] public section

namespace BivaluedImpossibility

/-- `a`, `b`, `c` beat all other goods at base `u`, and `a` loses to `b`, `b` to `c`, `c` to `a`. -/
structure IsTop {H : Type*} (β : H → H → H → Prop) (u a b c : H) : Prop where
  ua : a ≠ u
  ub : b ≠ u
  uc : c ≠ u
  ab : a ≠ b
  bc : b ≠ c
  ca : c ≠ a
  lab : ¬ β u a b
  lbc : ¬ β u b c
  lca : ¬ β u c a
  wba : β u b a
  wcb : β u c b
  wac : β u a c
  wa : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → β u a y
  wb : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → β u b y
  wc : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → β u c y
  la : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → ¬ β u y a
  lb : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → ¬ β u y b
  lc : ∀ y, y ≠ u → y ≠ a → y ≠ b → y ≠ c → ¬ β u y c

theorem IsTop.rotate {H : Type*} {β : H → H → H → Prop} {u a b c : H} (h : IsTop β u a b c) :
    IsTop β u b c a where
  ua := h.ub
  ub := h.uc
  uc := h.ua
  ab := h.bc
  bc := h.ca
  ca := h.ab
  lab := h.lbc
  lbc := h.lca
  lca := h.lab
  wba := h.wcb
  wcb := h.wac
  wac := h.wba
  wa := fun y h0 h1 h2 h3 => h.wb y h0 h3 h1 h2
  wb := fun y h0 h1 h2 h3 => h.wc y h0 h3 h1 h2
  wc := fun y h0 h1 h2 h3 => h.wa y h0 h3 h1 h2
  la := fun y h0 h1 h2 h3 => h.lb y h0 h3 h1 h2
  lb := fun y h0 h1 h2 h3 => h.lc y h0 h3 h1 h2
  lc := fun y h0 h1 h2 h3 => h.la y h0 h3 h1 h2

/-- `x` belongs to the top at base `u`. -/
def InTop {H : Type*} (β : H → H → H → Prop) (u x : H) : Prop := ∃ b c, IsTop β u x b c

theorem IsTop.inTop_iff {H : Type*} {β : H → H → H → Prop} {u a b c : H} (h : IsTop β u a b c)
    (x : H) : InTop β u x ↔ x = a ∨ x = b ∨ x = c := by
  constructor
  · rintro ⟨y, z, t⟩
    by_contra! hx
    obtain ⟨xa, xb, xc⟩ := hx
    -- `a` beats `x`, so `a` is one of `y`, `z`; the same holds for `b` and `c`
    have key : ∀ d, d ≠ u → d ≠ x → β u d x → ¬ β u x d → d = y := by
      intro d du dx w l
      by_contra dy
      by_cases dz : d = z
      · subst d
        exact l t.wac
      · exact t.la d du dx dy dz w
    have ha := key a h.ua (Ne.symm xa) (h.wa x t.ua xa xb xc) (h.la x t.ua xa xb xc)
    have hb := key b h.ub (Ne.symm xb) (h.wb x t.ua xa xb xc) (h.lb x t.ua xa xb xc)
    exact h.ab (ha.trans hb.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨b, c, h⟩
    · exact ⟨c, a, h.rotate⟩
    · exact ⟨a, b, h.rotate.rotate⟩

/-- The facts about the bits `β` that the two-slot argument uses. With `sink = some s` the good `s`
may beat all other goods at a base that has no top. -/
structure TwoSlot (H : Type*) (sink : Option H) where
  /-- With `u` held, the disputed good `x` is kept against the unwanted good `y`. -/
  β : H → H → H → Prop
  sad : ∀ u x x' y y' : H, x ≠ u → x' ≠ u → y ≠ u → y' ≠ u → x ≠ x' → x ≠ y → x ≠ y' →
    x' ≠ y → x' ≠ y' → y ≠ y' →
    (¬ β u x y ∨ ¬ β u x y') → (¬ β u x' y ∨ ¬ β u x' y') →
    (β u x y ∨ β u x' y) → (β u x y' ∨ β u x' y') → False
  e13 : ∀ x a b c : H, x ≠ a → x ≠ b → x ≠ c → a ≠ b → a ≠ c → b ≠ c →
    (¬ β a x b ∨ ¬ β a x c) → (¬ β b x a ∨ ¬ β b x c) → (¬ β c x a ∨ ¬ β c x b) →
    (β a x b ∨ β b x a) → (β a x c ∨ β c x a) → (β b x c ∨ β c x b) → False
  e31 : ∀ y a b c : H, y ≠ a → y ≠ b → y ≠ c → a ≠ b → a ≠ c → b ≠ c →
    (β a b y ∨ β a c y) → (β b a y ∨ β b c y) → (β c a y ∨ β c b y) →
    (¬ β a b y ∨ ¬ β b a y) → (¬ β a c y ∨ ¬ β c a y) → (¬ β b c y ∨ ¬ β c b y) → False
  e22 : ∀ x x' y y' : H, x ≠ x' → x ≠ y → x ≠ y' → x' ≠ y → x' ≠ y' → y ≠ y' →
    (¬ β x x' y ∨ ¬ β x x' y' ∨ ¬ β x' x y ∨ ¬ β x' x y') →
    (β y x y' ∨ β y x' y' ∨ β y' x y ∨ β y' x' y) →
    (¬ β y x y' ∨ β x x' y) → (¬ β y' x y ∨ β x x' y') →
    (¬ β y x' y' ∨ β x' x y) → (¬ β y' x' y ∨ β x' x y') → False
  un1 : ∀ x a b c : H, x ≠ a → x ≠ b → x ≠ c → a ≠ b → a ≠ c → b ≠ c →
    β c x a → β c x b → ¬ β a x b → ¬ β b x a → False
  un3 : ∀ y a b c : H, y ≠ a → y ≠ b → y ≠ c → a ≠ b → a ≠ c → b ≠ c →
    β a b y → β b a y → ¬ β c a y → ¬ β c b y → False
  top : ∀ u : H, (∃ a b c, IsTop β u a b c) ∨ ∃ s, sink = some s ∧ u ≠ s ∧
    (∀ y, y ≠ u → y ≠ s → β u s y) ∧ ∃ x, x ≠ u ∧ x ≠ s ∧ β u x s

/-! ## Certificates -/

/-- A recorded case analysis. Goods are numbered. The first six constructors name a violated
axiom, `split` distinguishes the two values of a bit, and `top v cs` runs through all
possibilities for the top at good `v`, with one entry of the list `cs` (built from `cons` and
`nil`) for each of them. If good `0` is the exceptional good, `sink v cs r` first treats the case
that it beats all others at `v`, with one entry of `cs` for each good that beats it, and then in `r`
the case that `v` has a top. -/
inductive Cert
  | sad (u x x' y y' : Nat)
  | e13 (x a b c : Nat)
  | e31 (y a b c : Nat)
  | e22 (x x' y y' : Nat)
  | un1 (x a b c : Nat)
  | un3 (y a b c : Nat)
  | split (u x y : Nat) (t f : Cert)
  | top (v : Nat) (cs : Cert)
  | sink (v : Nat) (cs r : Cert)
  | nil
  | cons (c rest : Cert)

/-- The bit `β u x y` as far as it is determined by the top `a, b, c` at `u`. -/
def topBit (a b c x y : Nat) : Option Bool :=
  bif x == a then some (!(y == b))
  else bif x == b then some (!(y == c))
  else bif x == c then some (!(y == a))
  else bif y == a || y == b || y == c then some false
  else none

/-- The bits determined by a list of known tops. -/
def topsBit : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Option Bool
  | [], _, _, _ => none
  | (v, a, b, c) :: r, u, x, y =>
    bif v == u then (topBit a b c x y).orElse fun _ => topsBit r u x y else topsBit r u x y

/-- The bits fixed by earlier case distinctions. -/
def decBit : List (Nat × Nat × Nat × Bool) → Nat → Nat → Nat → Option Bool
  | [], _, _, _ => none
  | (v, a, b, s) :: r, u, x, y =>
    bif v == u && (a == x && b == y) then some s else decBit r u x y

/-- The bits known because good `0` beats all others at the bases of a list. -/
def fullBit (l : List Nat) (u x : Nat) : Option Bool :=
  bif x == 0 && l.contains u then some true else none

/-- The state of a branch: the number of goods named so far, the known tops, the known bits, the
bases at which good `0` beats all others, and further bases that are known to have a top. -/
structure Branch where
  n : Nat
  tops : List (Nat × Nat × Nat × Nat)
  bits : List (Nat × Nat × Nat × Bool)
  full : List Nat
  tri : List Nat

def Branch.known (s : Branch) (u x y : Nat) : Option Bool :=
  (topsBit s.tops u x y).orElse fun _ => (fullBit s.full u x).orElse fun _ => decBit s.bits u x y

def Branch.yes (s : Branch) (u x y : Nat) : Bool :=
  match s.known u x y with
  | some true => true
  | _ => false

def Branch.no (s : Branch) (u x y : Nat) : Bool :=
  match s.known u x y with
  | some false => true
  | _ => false

def differ4 (n a b c d : Nat) : Bool :=
  Nat.blt a n && Nat.blt b n && Nat.blt c n && Nat.blt d n &&
    !(a == b) && !(a == c) && !(a == d) && !(b == c) && !(b == d) && !(c == d)

/-- Membership facts `(v, x, s)`: good `x` is (`s = true`) or is not in the top at `v`. -/
abbrev Member := Nat × Nat × Bool

def memberOk (mem : List Member) (v a b c : Nat) : Bool :=
  mem.all fun e => !(e.1 == v) || ((e.2.1 == a || e.2.1 == b || e.2.1 == c) == e.2.2)

/-- All possibilities for the top at `v`, up to rotation: `(a, b, c, n')` where the numbers
`≥ n` stand for new goods, `a` is the smallest of the three and `n'` is the new number of
goods. -/
def choices (mem : List Member) (n v : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (n + 1)).flatMap fun a =>
    bif a == v then [] else
    (List.range ((bif a == n then n + 1 else n) + 1)).flatMap fun b =>
      bif b == v || !(Nat.blt a b) then [] else
      (List.range ((bif b == (bif a == n then n + 1 else n) then
          (bif a == n then n + 1 else n) + 1 else (bif a == n then n + 1 else n)) + 1)).flatMap
        fun c =>
        bif c == v || !(Nat.blt a c) || c == b || !(memberOk mem v a b c) then [] else
        [(a, b, c,
          bif c == (bif b == (bif a == n then n + 1 else n) then
              (bif a == n then n + 1 else n) + 1 else (bif a == n then n + 1 else n)) then
            (bif b == (bif a == n then n + 1 else n) then
              (bif a == n then n + 1 else n) + 1 else (bif a == n then n + 1 else n)) + 1
          else (bif b == (bif a == n then n + 1 else n) then
              (bif a == n then n + 1 else n) + 1 else (bif a == n then n + 1 else n)))]

/-- All possibilities for a good that beats good `0` at `v`; the number `n` stands for a new
good. -/
def beaters (n v : Nat) : List (Nat × Nat × Nat × Nat) :=
  (List.range (n + 1)).flatMap fun x =>
    bif x == 0 || x == v then [] else [(x, 0, 0, bif x == n then n + 1 else n)]

/-- The branch for one possibility: a top at `v`, or (`b = true`) a good that beats good `0`. -/
def Branch.child (s : Branch) (b : Bool) (v : Nat) (p : Nat × Nat × Nat × Nat) : Branch :=
  bif b then ⟨p.2.2.2, s.tops, (v, p.1, 0, true) :: s.bits, v :: s.full, s.tri⟩
  else ⟨p.2.2.2, (v, p.1, p.2.1, p.2.2.1) :: s.tops, s.bits, s.full, s.tri⟩

/-- Verify a certificate. `ex` says whether good `0` is exceptional. The last argument is `none` for
a branch that has to be refuted and `some (b, v, l)` for a list of certificates that has to refute
the possibilities `l` for the top at `v` (or, if `b = true`, for a good that beats good `0`). -/
def check (ex : Bool) (mem : List Member) :
    Cert → Branch → Option (Bool × Nat × List (Nat × Nat × Nat × Nat)) → Bool
  | .sad u x x' y y', s, none =>
    Nat.blt u s.n && !(u == x) && !(u == x') && !(u == y) && !(u == y') &&
      differ4 s.n x x' y y' &&
      (s.no u x y || s.no u x y') && (s.no u x' y || s.no u x' y') &&
      (s.yes u x y || s.yes u x' y) && (s.yes u x y' || s.yes u x' y')
  | .e13 x a b c, s, none =>
    differ4 s.n x a b c &&
      (s.no a x b || s.no a x c) && (s.no b x a || s.no b x c) && (s.no c x a || s.no c x b) &&
      (s.yes a x b || s.yes b x a) && (s.yes a x c || s.yes c x a) &&
      (s.yes b x c || s.yes c x b)
  | .e31 y a b c, s, none =>
    differ4 s.n y a b c &&
      (s.yes a b y || s.yes a c y) && (s.yes b a y || s.yes b c y) &&
      (s.yes c a y || s.yes c b y) &&
      (s.no a b y || s.no b a y) && (s.no a c y || s.no c a y) && (s.no b c y || s.no c b y)
  | .e22 x x' y y', s, none =>
    differ4 s.n x x' y y' &&
      (s.no x x' y || (s.no x x' y' || (s.no x' x y || s.no x' x y'))) &&
      (s.yes y x y' || (s.yes y x' y' || (s.yes y' x y || s.yes y' x' y))) &&
      (s.no y x y' || s.yes x x' y) && (s.no y' x y || s.yes x x' y') &&
      (s.no y x' y' || s.yes x' x y) && (s.no y' x' y || s.yes x' x y')
  | .un1 x a b c, s, none =>
    differ4 s.n x a b c && s.yes c x a && s.yes c x b && s.no a x b && s.no b x a
  | .un3 y a b c, s, none =>
    differ4 s.n y a b c && s.yes a b y && s.yes b a y && s.no c a y && s.no c b y
  | .split u x y t f, s, none =>
    Nat.blt u s.n && Nat.blt x s.n && Nat.blt y s.n && !(u == x) && !(u == y) && !(x == y) &&
      check ex mem t ⟨s.n, s.tops, (u, x, y, true) :: s.bits, s.full, s.tri⟩ none &&
      check ex mem f ⟨s.n, s.tops, (u, x, y, false) :: s.bits, s.full, s.tri⟩ none
  | .top v cs, s, none =>
    Nat.blt v s.n &&
      (!ex || (v == 0 || (s.tri.contains v || mem.any fun e => e.1 == v && e.2.2))) &&
      check ex mem cs s (some (false, v, choices mem s.n v))
  | .sink v cs r, s, none =>
    ex && Nat.blt v s.n && !(v == 0) && check ex mem cs s (some (true, v, beaters s.n v)) &&
      check ex mem r ⟨s.n, s.tops, s.bits, s.full, v :: s.tri⟩ none
  | .nil, _, some (_, _, []) => true
  | .cons c r, s, some (b, v, p :: ps) =>
    check ex mem c (s.child b v p) none && check ex mem r s (some (b, v, ps))
  | _, _, _ => false

end BivaluedImpossibility
