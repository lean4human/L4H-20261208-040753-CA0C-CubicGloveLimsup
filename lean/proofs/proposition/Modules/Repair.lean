import Joint
import Balance
namespace Split
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
theorem damage (hG : G.IsRegularOfDegree 3) (s : Spin V) (A : Finset V) :
    (bad G (revOn A s)).card ≤ (bad G s).card + A.card * 4 := by
  have a : bad G (revOn A s) ⊆ bad G s ∪ A.biUnion (near G) := by
    intro i hi
    by_cases h : i ∈ A.biUnion (near G)
    · exact mem_union_right _ h
    have fixed (j : V) (e : j ∈ near G i) : revOn A s j = s j := by
      have l : j ∉ A := fun t => h (mem_biUnion.mpr ⟨j,t,nearSym G e⟩)
      simp [revOn,l]
    have u : out G (revOn A s) i = out G s i := by
      ext j
      simp only [out,mem_filter]
      by_cases r : j ∈ G.neighborFinset i
      · rw [fixed i (by simp [near]),fixed j (mem_insert_of_mem r)]
      · simp [r]
    apply mem_union_left
    simpa only [bad,mem_filter,u] using hi
  exact (card_le_card a).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (unionSize A _ le_rfl (nearSize G hG)) _))

theorem finite (hG : G.IsRegularOfDegree 3) (t : ℕ) (ht : 0 < t)
    (hn : t^2 * (4^t)^2 ≤ Fintype.card V) (ev : Even (Fintype.card V)) :
    ∃ s : Spin V, (side s false).card = (side s true).card ∧
      t * (bad G s).card ≤ 13 * Fintype.card V := by
  obtain ⟨s,m,b⟩ := joint G hG t ht hn
  obtain ⟨A,e,r⟩ := balance s ev
  refine ⟨revOn A s,r,?_⟩
  rw [← e] at b
  have d := Nat.mul_le_mul_left t (damage G hG s A)
  rw [Nat.mul_add,← Nat.mul_assoc] at d
  rw [show (t:ℤ) * (2*A.card) = 2 * (t*A.card) by ring] at b
  have u : 2*(t*A.card) ≤ 3 * Fintype.card V := by exact_mod_cast b
  have v : t*(bad G s).card ≤ 7 * Fintype.card V := by exact_mod_cast m
  omega
end Split
