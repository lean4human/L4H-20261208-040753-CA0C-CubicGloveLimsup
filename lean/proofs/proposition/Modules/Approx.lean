import Repair
namespace Split
open SimpleGraph
open scoped Classical
theorem approximate (δ : ℝ) (p : 0 < δ) : ∃ N : ℕ, ∀ n : ℕ, Even n → N ≤ n →
    ∀ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 →
      ∃ s : Spin (Fin n), (side s false).card = (side s true).card ∧
        ((bad G s).card : ℝ) ≤ δ * n := by
  classical
  obtain ⟨t,ht⟩ := exists_nat_gt (13 / δ)
  have lt : 13 < (t:ℝ) * δ := (div_lt_iff₀ p).mp ht
  have pos : 0 < (t:ℝ) := lt_trans (by positivity) ht
  refine ⟨t^2 * (4^t)^2,?_⟩
  intro n ev hn G hG
  obtain ⟨s,e,l⟩ := finite G hG t (by exact_mod_cast pos) (by simpa using hn) (by simpa using ev)
  refine ⟨s,e,?_⟩
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc (t:ℝ) δ]
  apply le_trans _ (mul_le_mul_of_nonneg_right lt.le (Nat.cast_nonneg n))
  rw [Fintype.card_fin] at l
  exact_mod_cast l
end Split
