import Locality
namespace Split
open Finset
variable {V : Type} [Fintype V] [DecidableEq V]
def side (s : Spin V) (b : Bool) := univ.filter fun i => s i = b
omit [DecidableEq V] in
theorem sides (s : Spin V) (b : Bool) :
    (side s b).card + (side s (!b)).card = Fintype.card V := by
  have u : side s (!b) = univ.filter (fun i => ¬s i = b) := by
    ext i
    unfold side
    cases b <;> cases h : s i <;> simp [h]
  rw [u,side,card_filter_add_card_filter_not,card_univ]
omit [DecidableEq V] in
theorem biasSide (s : Spin V) : bias s = ((side s true).card : ℤ) - (side s false).card := by
  have a (i : V) : sign (s i) = (if s i = true then (1:ℤ) else 0) -
      (if s i = false then (1:ℤ) else 0) := by cases s i <;> decide
  simp only [bias,a,sum_sub_distrib,sum_boole,side]

omit [DecidableEq V] in
theorem balance (s : Spin V) (ev : Even (Fintype.card V)) :
    ∃ A : Finset V, 2*(A.card : ℤ) = |bias s| ∧
      (side (revOn A s) false).card = (side (revOn A s) true).card := by
  classical
  obtain ⟨n,hn⟩ := ev
  have h := sides s true
  change (side s true).card + (side s false).card = _ at h
  obtain ⟨b,hb⟩ : ∃ b, n ≤ (side s b).card := by
    by_cases t : n ≤ (side s true).card
    · exact ⟨true,t⟩
    exact ⟨false,by omega⟩
  obtain ⟨A,hA,r⟩ := exists_subset_card_eq (show (side s b).card - n ≤ (side s b).card by omega)
  have e : side (revOn A s) b = side s b \ A := by
    ext i
    by_cases t : i ∈ A
    · have p := (mem_filter.mp (hA t)).2
      cases b <;> simp [side,revOn,t,p]
    · have a : revOn A s i = s i := by simp [revOn,t]
      simp only [side,mem_filter,mem_sdiff,a,t,not_false_eq_true,and_true]
  have w := congrArg card e
  rw [card_sdiff_of_subset hA] at w
  have q := sides (revOn A s) true
  change (side (revOn A s) true).card + (side (revOn A s) false).card = Fintype.card V at q
  refine ⟨A,?_,?_⟩
  · rw [biasSide,abs_eq_max_neg]
    cases b <;> omega
  · cases b <;> omega
end Split
