import Locality
namespace Split
open Finset SimpleGraph
variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def diff (s : Spin V) (i j : V) : ℤ := if s i = s j then 0 else 1
def out (s : Spin V) (i : V) := (G.neighborFinset i).filter fun j => s i ≠ s j
def bad (s : Spin V) := univ.filter fun i => 1 < (out G s i).card
def active (c : V → Fin 4) (a : Fin 4) (s : Spin V) :=
  (bad G s).filter fun i => c i = a
def energy (s : Spin V) : ℤ := ∑ i, ∑ j ∈ G.neighborFinset i, diff s i j
theorem cost (s : Spin V) (i : V) :
    ∑ j ∈ G.neighborFinset i, diff s i j = ((out G s i).card : ℤ) := by
  simp [diff,out,← sum_boole,ite_not]
theorem scale (hG : G.IsRegularOfDegree 3) (s : Spin V) :
    0 ≤ energy G s ∧ energy G s ≤ 3 * (Fintype.card V : ℤ) := by
  simp only [energy,cost]
  constructor
  · exact sum_nonneg fun _ _ => by omega
  calc
    _ ≤ ∑ _ : V, (3:ℤ) := by
      apply sum_le_sum
      intro i _
      have t : (out G s i).card ≤ (G.neighborFinset i).card := card_filter_le _ _
      rw [card_neighborFinset_eq_degree,hG i] at t
      omega
    _ = _ := by simp [mul_comm]
theorem swap (f : V → V → ℤ) :
    ∑ i, ∑ j ∈ G.neighborFinset i, f j i = ∑ i, ∑ j ∈ G.neighborFinset i, f i j := by
  have e (i : V) : G.neighborFinset i = univ.filter (G.Adj i) := by ext; simp
  simp only [e,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : G.Adj i j
  · simp [h,h.symm]
  · simp [h,mt Adj.symm h]
end Split
