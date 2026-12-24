import Iterate
import Mathlib.Tactic.Positivity
namespace Split
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem joint (hG : G.IsRegularOfDegree 3) (t : ℕ) (ht : 0 < t)
    (hn : t^2 * (4^t)^2 ≤ Fintype.card V) :
    ∃ s : Spin V, (t:ℤ) * (bad G s).card ≤ 7 * Fintype.card V ∧
      (t:ℤ) * |bias s| ≤ 3 * Fintype.card V := by
  obtain ⟨k,hk,R,hr⟩ := many G hG t ht
  let n : ℤ := Fintype.card V
  let m : ℤ := Fintype.card (Spin V)
  have nn : 0 < n := by
    have : 0 < t^2 * (4^t)^2 := by positivity
    unfold n; omega
  have mm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  have cap : (t:ℤ)^2 * (k*k : ℤ) ≤ n := by
    have u : t^2 * (k*k) ≤ Fintype.card V :=
      le_trans (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul hk hk)) hn
    unfold n
    exact_mod_cast u
  let f := fun s : Spin V => n * ((t:ℤ) * (bad G (R.act s)).card) + (t:ℤ)^2 * (bias (R.act s))^2
  have total : ∑ s, f s ≤ 7*n^2*m := by
    simp only [f,sum_add_distrib,← mul_sum]
    have a := mul_le_mul_of_nonneg_left hr nn.le
    have b := mul_le_mul_of_nonneg_left (variance R) (sq_nonneg (t:ℤ))
    have c := mul_le_mul_of_nonneg_right cap (mul_nonneg nn.le mm.le)
    unfold defects at a
    unfold n m at *
    linarith
  obtain ⟨s,_,hs⟩ := exists_min_image univ f univ_nonempty
  have av := (sum_le_sum hs).trans total
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm (7*n^2)] at av
  have small : f s ≤ 7*n^2 := le_of_mul_le_mul_left av mm
  have pos : 0 ≤ n * ((t:ℤ) * (bad G (R.act s)).card) := by positivity
  have sq := mul_nonneg (sq_nonneg (t:ℤ)) (sq_nonneg (bias (R.act s)))
  unfold f at small
  refine ⟨R.act s,?_,?_⟩
  · apply le_of_mul_le_mul_left _ nn
    change _ ≤ n * (7*n)
    linarith
  · change _ ≤ 3*n
    have a : ((t:ℤ)*|bias (R.act s)|)^2 ≤ (3*n)^2 := by
      rw [mul_pow,sq_abs]
      nlinarith [sq_nonneg n]
    nlinarith
end Split
