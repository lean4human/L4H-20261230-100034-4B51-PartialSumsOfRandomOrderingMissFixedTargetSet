import Mathlib

open scoped BigOperators

def levPartial {G : Type} [AddCommGroup G] {n : ℕ} (x : Fin n → G) (t : ℕ) : G :=
  ∑ i : Fin n, if i.val < t then x i else 0

def levVisits {G : Type} [AddCommGroup G] [DecidableEq G] {n : ℕ} (x : Fin n → G)
    (D : Finset G) : ℕ :=
  ((Finset.Ico 1 n).filter fun t => levPartial x t ∈ D).card

noncomputable def levMissProb (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) : ℝ :=
  (((Finset.univ : Finset (Fin (Fintype.card G) ≃ G)).filter fun σ =>
      levVisits (fun i => σ i) D = 0).card : ℝ) / (Nat.factorial (Fintype.card G) : ℝ)

def wishpool_target_prop : Prop :=
  ∀ d₀ : ℕ, 1 ≤ d₀ → ∃ (C K : ℝ) (n₀ : ℕ),
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G → ∀ D : Finset G, D.card = d₀ →
      |levMissProb G D - Real.exp (-(d₀ : ℝ))| ≤
        C / (Fintype.card G : ℝ) *
          Real.exp (K * Real.log (Fintype.card G : ℝ) /
            Real.log (Real.log (Fintype.card G : ℝ)))
