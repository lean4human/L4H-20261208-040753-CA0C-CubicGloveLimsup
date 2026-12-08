import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Union
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

open Filter SimpleGraph

/-- A physical glove together with one of its two sides. -/
abbrev CubicGlove.Side (A : Type*) := A × Bool

def CubicGlove.flip {A : Type*} (a : CubicGlove.Side A) : CubicGlove.Side A :=
  (a.1, !a.2)

/-- The named sides of worn gloves are the inside sides. -/
inductive CubicGlove.Move (P A : Type*)
  | one (x y : P) (a : CubicGlove.Side A)
  | two (x y : P) (a b : CubicGlove.Side A) (distinct : a ≠ b)

open CubicGlove (Side flip Move)

def CubicGlove.Move.edge {P A : Type*} : Move P A → Sym2 P
  | .one x y _ | .two x y _ _ _ => s(x, y)

def CubicGlove.Move.touches {P A : Type*} : Move P A → Side A → P → Prop
  | .one x y a, s, p => (s = a ∧ p = x) ∨ (s = flip a ∧ p = y)
  | .two x y a b _, s, p => (s = a ∧ p = x) ∨ (s = b ∧ p = y)

noncomputable def CubicGlove.Move.gloves {P A : Type*} (move : Move P A) : Finset A := by
  classical
  exact match move with
  | .one _ _ a => {a.1}
  | .two _ _ a b _ => {a.1, b.1}

def CubicGlove.Move.Clean {P A : Type*}
    (move : Move P A) (before : Side A → Set P) : Prop :=
  ∀ s p, move.touches s p → before s ⊆ {p}

/-- All equations use the same before-state, including the union of outside labels. -/
def CubicGlove.Move.Transition {P A : Type*} :
    Move P A → (Side A → Set P) → (Side A → Set P) → Prop
  | .one x y a, before, after =>
    after a = before a ∪ {x} ∧
    after (flip a) = before (flip a) ∪ {y} ∧
    (∀ s, s ≠ a → s ≠ flip a → after s = before s)
  | .two x y a b _, before, after =>
    after a = before a ∪ {x} ∧
    after b = before b ∪ {y} ∧
    after (flip a) = before (flip a) ∪ before (flip b) ∧
    after (flip b) = before (flip a) ∪ before (flip b) ∧
    (∀ s, s ≠ a → s ≠ b → s ≠ flip a → s ≠ flip b → after s = before s)

/-- There is exactly one move per prescribed edge. -/
structure CubicGlove.Schedule {P : Type*} (G : SimpleGraph P)
    [Fintype G.edgeSet] (A : Type*) where
  move : Fin (Fintype.card G.edgeSet) → Move P A
  covers : ∀ e : G.edgeSet, ∃! i, (move i).edge = e.val

open CubicGlove (Schedule)

structure CubicGlove.Schedule.CleanTrace {P A : Type*} {G : SimpleGraph P}
    [Fintype G.edgeSet] (S : Schedule G A) where
  labels : Fin (Fintype.card G.edgeSet + 1) → Side A → Set P
  initial : labels 0 = fun _ => ∅
  step : ∀ i, (S.move i).Transition (labels i.castSucc) (labels i.succ)
  clean : ∀ i, (S.move i).Clean (labels i.castSucc)

noncomputable def CubicGlove.Schedule.used {P A : Type*} {G : SimpleGraph P}
    [Fintype G.edgeSet] (S : Schedule G A) : Finset A := by
  classical
  exact Finset.univ.biUnion (fun i => (S.move i).gloves)

noncomputable def CubicGlove.Schedule.cost {P A : Type*} {G : SimpleGraph P}
    [Fintype G.edgeSet] (S : Schedule G A) : ℕ :=
  S.used.card

def CubicGlove.gloveCosts {P : Type} (G : SimpleGraph P) [Fintype G.edgeSet] : Set ℕ :=
  {k | ∃ (A : Type) (S : Schedule G A), Nonempty S.CleanTrace ∧ S.cost = k}

noncomputable def CubicGlove.gloveNumber {P : Type} (G : SimpleGraph P)
    [Fintype G.edgeSet] : ℕ :=
  sInf (CubicGlove.gloveCosts G)

def CubicGlove.admissibleOrders : Set ℕ := {n | 4 ≤ n ∧ Even n}

noncomputable def CubicGlove.cubicGloveValues (n : ℕ) : Set ℕ := by
  classical
  exact {k | ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 ∧ CubicGlove.gloveNumber G = k}

noncomputable def CubicGlove.cubicGloveMax (n : ℕ) : ℕ :=
  sSup (CubicGlove.cubicGloveValues n)

noncomputable def CubicGlove.normalizedCubicGloveMax (n : ℕ) : ℝ :=
  (CubicGlove.cubicGloveMax n : ℝ) / n

def CubicGlove.admissibleAtTop : Filter ℕ :=
  atTop ⊓ 𝓟 CubicGlove.admissibleOrders

def wishpool_target_prop : Prop :=
  limsup CubicGlove.normalizedCubicGloveMax CubicGlove.admissibleAtTop = (1 / 2 : ℝ)
