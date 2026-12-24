/- Adapted from The Omega Institute, trureturing, Apache-2.0.
   D5/S3/Combinatorics/CleanHandshake/Model.lean at 613e258f8109ffb0bc0fd08e9a920a1cb4090cbe
   License in docs/licenses/trureturing-Apache-2.0.txt.
   Modified to use the admitted CubicGlove definitions and only the required lemmas. -/
import Target
import Mathlib.Order.Monotone.Basic
namespace CubicGlove
open SimpleGraph
variable {P A : Type*}
@[simp] theorem flip_ne (a : Side A) : flip a ≠ a := by
  rcases a with ⟨g, b⟩
  intro h
  have hb := congrArg Prod.snd h
  cases b <;> cases hb

namespace Move
theorem mem_gloves_iff (move : Move P A) (g : A) :
    g ∈ move.gloves ↔ ∃ (s : Side A) (p : P), s.1 = g ∧ move.touches s p := by
  classical
  cases move with
  | one x y a =>
    simp only [gloves, Finset.mem_singleton, touches]
    constructor
    · rintro rfl
      exact ⟨a, x, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨s, p, hs, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> exact hs.symm
  | two x y a b hab =>
    simp only [gloves, Finset.mem_insert, Finset.mem_singleton, touches]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨a, x, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, y, rfl, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨s, p, hs, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
      · exact Or.inl hs.symm
      · exact Or.inr hs.symm

theorem Transition.subset {move : Move P A} {before after : Side A → Set P}
    (h : move.Transition before after) (s : Side A) : before s ⊆ after s := by
  cases move with
  | one x y a =>
    rcases h with ⟨ha, hb, hrest⟩
    by_cases hsa : s = a
    · rw [hsa, ha]
      exact Set.subset_union_left
    by_cases hsb : s = flip a
    · rw [hsb, hb]
      exact Set.subset_union_left
    rw [hrest s hsa hsb]
  | two x y a b hab =>
    rcases h with ⟨ha, hb, hfa, hfb, hrest⟩
    by_cases hsa : s = a
    · rw [hsa, ha]
      exact Set.subset_union_left
    by_cases hsb : s = b
    · rw [hsb, hb]
      exact Set.subset_union_left
    by_cases hsfa : s = flip a
    · rw [hsfa, hfa]
      exact Set.subset_union_left
    by_cases hsfb : s = flip b
    · rw [hsfb, hfb]
      exact Set.subset_union_right
    rw [hrest s hsa hsb hsfa hsfb]

theorem Transition.mem_of_touches {move : Move P A} {before after : Side A → Set P}
    (h : move.Transition before after) {s : Side A} {p : P} (ht : move.touches s p) :
    p ∈ after s := by
  cases move with
  | one x y a =>
    rcases h with ⟨ha, hb, _⟩
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ha]; exact Or.inr rfl
    · rw [hb]; exact Or.inr rfl
  | two x y a b hab =>
    rcases h with ⟨ha, hb, _⟩
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ha]; exact Or.inr rfl
    · rw [hb]; exact Or.inr rfl

end Move
namespace Schedule

variable {H : SimpleGraph P} [Fintype H.edgeSet]

theorem mem_used_iff (S : Schedule H A) (g : A) :
    g ∈ S.used ↔ ∃ i s p, s.1 = g ∧ (S.move i).touches s p := by
  classical
  simp [used, Move.mem_gloves_iff]

theorem CleanTrace.monotone {S : Schedule H A} (T : S.CleanTrace) (s : Side A) :
    Monotone (fun i => T.labels i s) :=
  Fin.monotone_iff_le_succ.2 (fun i => (T.step i).subset s)

theorem CleanTrace.touch_unique {S : Schedule H A} (T : S.CleanTrace) {s : Side A}
    {i j : Fin (Fintype.card H.edgeSet)} {x y : P}
    (hx : (S.move i).touches s x) (hy : (S.move j).touches s y) : x = y := by
  have precedes (i j : Fin (Fintype.card H.edgeSet)) (hij : i < j) (x y : P)
      (hx : (S.move i).touches s x) (hy : (S.move j).touches s y) : x = y := by
    have ht : i.succ ≤ j.castSucc := by simpa [Fin.le_def] using hij
    exact T.clean j s y hy (T.monotone s ht ((T.step i).mem_of_touches hx))
  rcases lt_trichotomy i j with h | rfl | h
  · exact precedes i j h x y hx hy
  · cases hi : S.move i with
    | one x y a =>
      rw [hi, Move.touches] at hx hy
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hy with ⟨he, rfl⟩ | ⟨he, rfl⟩
      · rfl
      · exact ((flip_ne _) he.symm).elim
      · exact ((flip_ne _) he).elim
      · rfl
    | two a b t u htu =>
      rw [hi, Move.touches] at hx hy
      rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases hy with ⟨he, rfl⟩ | ⟨he, rfl⟩
      · rfl
      · exact (htu he).elim
      · exact (htu he.symm).elim
      · rfl
  · exact (precedes j i h y x hy hx).symm

end Schedule

end CubicGlove
