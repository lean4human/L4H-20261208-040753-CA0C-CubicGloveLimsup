import Locality
open Finset
namespace Split
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}
omit [Fintype V] in
theorem unionSize (s : Finset V) (f : V → Finset V) {a b : ℕ}
    (hs : s.card ≤ a) (hf : ∀ x, (f x).card ≤ b) :
    (s.biUnion f).card ≤ a*b := by
  calc
    _ ≤ ∑ x ∈ s, (f x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ s, b := sum_le_sum fun i _ => hf i
    _ ≤ a*b := by simpa using Nat.mul_le_mul_right b hs

theorem variance (R : Rule V k) :
    ∑ s, (bias (R.act s))^2 ≤ (Fintype.card V : ℤ) * (k*k) * Fintype.card (Spin V) := by
  let g := fun i j s => sign (R.act s i) * sign (R.act s j)
  let m : ℤ := Fintype.card (Spin V)
  have hm : 0 ≤ m := by unfold m; omega
  have line (i : V) : ∑ j, ∑ s, g i j s ≤ (k:ℤ)*k*m := by
    let S := (R.deps i).biUnion fun x => univ.filter fun j => x ∈ R.deps j
    have size : S.card ≤ k*k := unionSize _ _ (R.small i) R.few
    have vanish (j : V) (h : j ∉ S) : ∑ s, g i j s = 0 := by
      apply cancel
      exact disjoint_left.mpr fun x hx hy => h (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,hy⟩⟩)
    rw [← sum_subset (subset_univ S) (fun j _ hj => vanish j hj)]
    calc
      _ ≤ ∑ _ ∈ S, m := by
        apply sum_le_sum
        intro j _
        have a (s : Spin V) : g i j s ≤ 1 := by
          unfold g
          cases R.act s i <;> cases R.act s j <;> decide
        simpa [m] using (sum_le_sum (s := univ) fun s _ => a s)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) hm
  calc
    _ = ∑ i, ∑ j, ∑ s, g i j s := by
      simp only [bias,pow_two,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => mul_comm _ _
    _ ≤ ∑ _ : V, (k:ℤ)*k*m := sum_le_sum fun i _ => line i
    _ = _ := by simp [m,mul_assoc]
end Split
