import Locality
open Finset SimpleGraph
namespace Split
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
def near (i : V) := insert i (G.neighborFinset i)
theorem nearIff (i j : V) : j ∈ near G i ↔ j = i ∨ G.Adj i j := by
  simp [near]
theorem nearSym {i j : V} (h : j ∈ near G i) : i ∈ near G j := by
  rw [nearIff] at h ⊢
  exact h.imp Eq.symm Adj.symm
theorem nearSize (hG : G.IsRegularOfDegree 3) (i : V) : (near G i).card ≤ 4 := by
  rw [near,card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,hG i]

theorem colors (hG : G.IsRegularOfDegree 3) :
    ∃ c : V → Fin 4, ∀ i j, G.Adj i j → c i ≠ c j := by
  suffices ∀ s : Finset V, ∃ c : V → Fin 4, ∀ i ∈ s, ∀ j ∈ s, G.Adj i j → c i ≠ c j by
    obtain ⟨c,h⟩ := this univ
    exact ⟨c,fun i j => h i (mem_univ _) j (mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨c,h⟩ := ih
    have t : ((G.neighborFinset x).image c).card < (univ : Finset (Fin 4)).card := by
      have a := card_image_le (s := G.neighborFinset x) (f := c)
      rw [card_neighborFinset_eq_degree,hG x] at a
      simpa using Nat.lt_succ_of_le a
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card t
    have a (v : V) (b : G.Adj x v) : c v ≠ z :=
      fun e => hz (mem_image.mpr ⟨v,(mem_neighborFinset _ _ _).mpr b,e⟩)
    refine ⟨fun i => if i = x then z else c i,?_⟩
    intro i hi j hj e
    rcases mem_insert.mp hi with rfl|u
    · simpa [e.ne.symm] using (a _ e).symm
    rcases mem_insert.mp hj with rfl|v
    · simpa [e.ne] using a _ e.symm
    have r : i ≠ x := by rintro rfl; contradiction
    have l : j ≠ x := by rintro rfl; contradiction
    simpa [r,l] using h i u j v e
end Split
