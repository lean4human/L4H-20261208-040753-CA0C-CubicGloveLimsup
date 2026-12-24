import Decrease
namespace Split
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def mass (f : Spin V → Spin V) : ℤ := ∑ s, energy G (f s)
def defects (f : Spin V → Spin V) : ℤ := ∑ s, ((bad G (f s)).card : ℤ)
theorem chooseColor (c : V → Fin 4) (f : Spin V → Spin V) :
    ∃ a, defects G f ≤ 4 * ∑ s, ((active G c a (f s)).card : ℤ) := by
  let d := fun a => ∑ s, ((active G c a (f s)).card : ℤ)
  have total : ∑ a, d a = defects G f := by
    unfold d defects
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [active,← sum_boole]
    rw [sum_comm]
    simp
  obtain ⟨a,_,h⟩ := exists_max_image univ d univ_nonempty
  have u := sum_le_sum h
  simp only [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  exact ⟨a,by simpa [d] using u⟩

theorem improve (hG : G.IsRegularOfDegree 3) {k : ℕ} (R : Rule V k) :
    ∃ Q : Rule V (4*k), 2 * mass G Q.act + defects G R.act ≤ 2 * mass G R.act := by
  obtain ⟨c,hc⟩ := colors G hG
  obtain ⟨a,ha⟩ := chooseColor G c R.act
  refine ⟨advance G hG c a R,?_⟩
  have z := sum_le_sum (s := univ) fun s _ => decrease G hG c hc a (R.act s)
  simp only [sum_add_distrib,← mul_sum] at z
  unfold mass
  change 2 * (∑ s, energy G (update G c a (R.act s))) + _ ≤ _
  omega
end Split
