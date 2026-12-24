import Flip
import Variance
import Palette
namespace Split
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
def update (c : V → Fin 4) (a : Fin 4) (s : Spin V) (i : V) :=
  if i ∈ active G c a s then !(s i) else s i

def advance (hG : G.IsRegularOfDegree 3) (c : V → Fin 4) (a : Fin 4) (R : Rule V k) :
    Rule V (4*k) where
  act s := update G c a (R.act s)
  deps i := (near G i).biUnion R.deps
  small i := unionSize _ _ (nearSize G hG i) R.small
  few i := by
    let t := univ.filter fun j => i ∈ R.deps j
    have h := unionSize t (near G) (R.few i) (nearSize G hG)
    rw [Nat.mul_comm] at h
    refine le_trans (card_le_card ?_) h
    intro j hj
    obtain ⟨x,hx,g⟩ := mem_biUnion.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,g⟩,nearSym G hx⟩
  same s t i h := by
    have e (j : V) (g : j ∈ near G i) := R.same s t j fun x hx =>
      h x (mem_biUnion.mpr ⟨j,g,hx⟩)
    have z := e i (by simp [near])
    have u : out G (R.act s) i = out G (R.act t) i := by
      ext j
      simp only [out,mem_filter]
      by_cases l : j ∈ G.neighborFinset i
      · rw [z,e j (mem_insert_of_mem l)]
      · simp [l]
    simp only [update,active,bad,mem_filter,u,z]
  opp s t i h := by
    have e (j : V) (g : j ∈ near G i) := R.opp s t j fun x hx =>
      h x (mem_biUnion.mpr ⟨j,g,hx⟩)
    have z := e i (by simp [near])
    have u : out G (R.act s) i = out G (R.act t) i := by
      ext j
      simp only [out,mem_filter]
      by_cases l : j ∈ G.neighborFinset i
      · rw [z,e j (mem_insert_of_mem l)]
        simp
      · simp [l]
    simp only [update,active,bad,mem_filter,u,z]
    split <;> simp_all
end Split
