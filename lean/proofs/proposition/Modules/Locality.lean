import Target
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
namespace Split
open Finset SimpleGraph
variable {V : Type} [Fintype V]
abbrev Spin (V : Type) := V → Bool
def sign (b : Bool) : ℤ := if b then 1 else -1
def bias (s : Spin V) : ℤ := ∑ v, sign (s v)
noncomputable def revOn (S : Finset V) (s : Spin V) : Spin V := by
  classical
  exact fun i => if i ∈ S then !(s i) else s i
omit [Fintype V] in
theorem revTwice (S : Finset V) (s : Spin V) : revOn S (revOn S s) = s := by
  classical
  funext i
  by_cases h : i ∈ S <;> simp [revOn,h]
noncomputable def reversePerm (S : Finset V) : Equiv.Perm (Spin V) :=
  ⟨revOn S,revOn S,revTwice S,revTwice S⟩
structure Rule (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) where
  act : Spin V → Spin V
  deps : V → Finset V
  small : ∀ i, (deps i).card ≤ k
  few : ∀ i, (univ.filter fun j => i ∈ deps j).card ≤ k
  same : ∀ s t i, (∀ j ∈ deps i, s j = t j) → act s i = act t i
  opp : ∀ s t i, (∀ j ∈ deps i, s j = !(t j)) → act s i = !(act t i)
end Split

namespace Split
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
def first (V : Type) [Fintype V] [DecidableEq V] : Rule V 1 where
  act := id
  deps i := {i}
  small := by simp
  few := by
    intro i
    have a : (univ.filter fun j : V => i ∈ ({j} : Finset V)) = {i} := by ext j; simp [eq_comm]
    rw [a,card_singleton]
  same s t i h := h i (by simp)
  opp s t i h := h i (by simp)

theorem cancel (R : Rule V k) (i j : V) (h : Disjoint (R.deps i) (R.deps j)) :
    ∑ s, sign (R.act s i) * sign (R.act s j) = 0 := by
  let f := fun s => sign (R.act s i) * sign (R.act s j)
  have e (s) : f (reversePerm (R.deps i) s) = -f s := by
    change f (revOn (R.deps i) s) = _
    have l := R.opp (revOn (R.deps i) s) s i (by intro x hx; simp [revOn,hx])
    have r := R.same (revOn (R.deps i) s) s j (by
      intro x hx
      have a := disjoint_left.mp h.symm hx
      simp [revOn,a])
    simp only [f,l,r]
    cases R.act s i <;> cases R.act s j <;> simp [sign]
  have a := Equiv.sum_comp (reversePerm (R.deps i)) f
  simp only [e,sum_neg_distrib] at a
  change ∑ s, f s = 0
  omega
end Split
