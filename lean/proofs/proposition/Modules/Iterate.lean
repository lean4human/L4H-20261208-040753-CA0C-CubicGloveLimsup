import Average
namespace Split
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem iterate (hG : G.IsRegularOfDegree 3) (t : ℕ) (ht : 0 < t) {k : ℕ} (R : Rule V k) :
    ∃ j ≤ 4^t*k, ∃ Q : Rule V j, (t:ℤ) * defects G Q.act ≤ 2 * mass G R.act := by
  induction t generalizing k with
  | zero => omega
  | succ t ih =>
    obtain ⟨P,hP⟩ := improve G hG R
    have hn : 0 ≤ mass G P.act := sum_nonneg fun s _ => (scale G hG _).1
    have hp : 1 ≤ 4^(t+1) := Nat.one_le_pow _ _ (by decide)
    have hk : k ≤ 4^(t+1)*k := Nat.le_mul_of_pos_left k hp
    by_cases a : ((t+1:ℕ):ℤ) * defects G R.act ≤ 2 * mass G R.act
    · exact ⟨k,hk,R,a⟩
    have b : 0 < t := by
      by_contra! e
      have u : t = 0 := by omega
      subst t
      simp only [Nat.zero_add,Nat.cast_one,one_mul] at a
      omega
    obtain ⟨j,l,Q,q⟩ := ih b P
    refine ⟨j,by simpa only [pow_succ,mul_assoc] using l,Q,?_⟩
    push_cast at a ⊢
    have e : defects G Q.act ≤ defects G R.act := by
      apply le_of_mul_le_mul_left _ (show 0 < (t:ℤ) by omega)
      linarith
    linarith

theorem many (hG : G.IsRegularOfDegree 3) (t : ℕ) (ht : 0 < t) :
    ∃ j ≤ 4^t, ∃ Q : Rule V j,
      (t:ℤ) * defects G Q.act ≤ 6 * Fintype.card V * Fintype.card (Spin V) := by
  obtain ⟨j,l,Q,q⟩ := iterate G hG t ht (first V)
  refine ⟨j,by simpa using l,Q,?_⟩
  have h := sum_le_sum (s := univ) fun s _ => (scale G hG ((first V).act s)).2
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  unfold mass at q
  linarith
end Split
