import Target
import Approx
import Limit
open CubicGlove

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  apply normalizedCubicGloveMax_limsup
  intro δ hδ _
  obtain ⟨N,hN⟩ := Split.approximate δ hδ
  refine ⟨N,?_⟩
  intro n hn h G hG
  obtain ⟨s,e,b⟩ := hN n hn.2 h G hG
  exact ⟨s,e,b⟩
