import Mathlib
import Target
import LevProof.Final

open scoped BigOperators

theorem Lev.visits_eq {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (σ : Fin (Fintype.card G) ≃ G) :
    levVisits (fun i => σ i) D = LevProof.dcount D σ := by
  unfold levVisits LevProof.dcount
  have hfun : levPartial (fun i => σ i) = LevProof.psum σ := by
    funext t
    unfold levPartial LevProof.psum
    rw [Finset.sum_filter]
  rw [hfun]

theorem wishpool_solution : wishpool_target_prop := by
  intro d₀ hd₀
  obtain ⟨n₀, hn₀⟩ := LevProof.miss_bound d₀ hd₀
  refine ⟨1, 34 + 3 * Real.log d₀, n₀, ?_⟩
  intro G _ _ _ hn D hD
  have key := hn₀ G hn D hD
  unfold levMissProb
  simp_rw [Lev.visits_eq]
  exact key
