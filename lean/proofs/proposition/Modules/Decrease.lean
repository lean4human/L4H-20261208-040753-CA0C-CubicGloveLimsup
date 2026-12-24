import Update
namespace Split
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem decrease (hG : G.IsRegularOfDegree 3) (c : V → Fin 4)
    (hc : ∀ i j, G.Adj i j → c i ≠ c j) (a : Fin 4) (s : Spin V) :
    energy G (update G c a s) + 2*((active G c a s).card : ℤ) ≤ energy G s := by
  let A := active G c a s
  let d := fun i j => if i ∈ A then 2 * diff s i j - 1 else 0
  have edge (i j : V) (e : j ∈ G.neighborFinset i) :
      diff s i j - diff (update G c a s) i j = d i j + d j i := by
    have ne : i ∈ A → j ∈ A → False := fun l r =>
      hc i j ((mem_neighborFinset _ _ _).mp e)
        ((mem_filter.mp l).2.trans (mem_filter.mp r).2.symm)
    change diff s i j - (if (if i ∈ A then !(s i) else s i) =
      (if j ∈ A then !(s j) else s j) then 0 else 1) = _
    unfold d diff
    by_cases l : i ∈ A <;> by_cases r : j ∈ A
    · exact (ne l r).elim
    all_goals cases s i <;> cases s j <;> simp [l,r]
  have net : energy G s - energy G (update G c a s) =
      2 * ∑ i, ∑ j ∈ G.neighborFinset i, d i j := by
    unfold energy
    rw [← sum_sub_distrib]
    calc
      _ = ∑ i, ∑ j ∈ G.neighborFinset i, (d i j + d j i) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_sub_distrib]
        exact sum_congr rfl (edge i)
      _ = _ := by simp only [sum_add_distrib,swap G d,two_mul]
  have lower (i : V) :
      (if i ∈ A then (1:ℤ) else 0) ≤ ∑ j ∈ G.neighborFinset i, d i j := by
    by_cases h : i ∈ A
    · have l : 1 < (out G s i).card := (mem_filter.mp (mem_filter.mp h).1).2
      simp only [d,ite_eq_left h,sum_sub_distrib,← mul_sum,cost,sum_const,card_neighborFinset_eq_degree,hG i]
      norm_num
      omega
    · simp [d,h]
  have b := sum_le_sum (s := univ) fun i _ => lower i
  simp only [sum_boole,filter_mem_eq_inter,univ_inter] at b
  change _ + 2*(A.card : ℤ) ≤ _
  omega
end Split
