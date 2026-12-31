import Mathlib
import LevProof.Multi
import LevProof.AsympR

open scoped BigOperators

namespace LevProof

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {n : ℕ}

theorem zero_prob_D (hG : Fintype.card G = n) (hn1 : 1 ≤ n) (D : Finset G) (hd : 1 ≤ D.card)
    (h R : ℕ) (hR : 2 * D.card ≤ R + 2)
    (hn : 8 * h ≤ n) (M Dq : ℝ) (hM : M = (Fintype.card (Fin n ≃ G) : ℝ))
    (hD : Dq = (n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h +
      ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n) :
    |∑ σ : Fin n ≃ G, (if dcount D σ = 0 then (1 : ℝ) else 0) -
        M * Real.exp (-(D.card : ℝ))| ≤
      M * ((D.card : ℝ) ^ (R + 1) * (((R : ℝ) + 2) * Dq + 3 / ((R + 1).factorial : ℝ))) := by
  have hM0 : (0 : ℝ) ≤ M := by rw [hM]; exact Nat.cast_nonneg _
  have hd1 : (1 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hd
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hDq0 : (0 : ℝ) ≤ Dq := by rw [hD]; positivity
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (D.card : ℝ) ^ (R + 1) := ⟨_, rfl⟩
  have hP0 : (0 : ℝ) ≤ P := by rw [hP]; positivity
  have hpow : ∀ r : ℕ, r ≤ R + 1 → (D.card : ℝ) ^ r ≤ P := by
    intro r hr
    rw [hP]
    exact pow_le_pow_right₀ hd1 hr
  have hMD0 : (0 : ℝ) ≤ M * Dq := mul_nonneg hM0 hDq0
  have hA : ∀ r : ℕ, r ≤ R + 1 →
      |∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ) -
        (D.card : ℝ) ^ r * (M / (r.factorial : ℝ))| ≤ P * (M * Dq) := by
    intro r hr
    have h1 := AD_bound hG hn1 D hd h R r hr hn
    rw [← hM, ← hD] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hpow r hr) hMD0)
  have hB := dzero_sum_bonferroni (n := n) D R
  have hE := exp_series_D D.card R hR
  rw [← hP] at hE
  have hlast : ∑ σ : Fin n ≃ G, ((dcount D σ).choose (R + 1) : ℝ) ≤
      P * (M / ((R + 1).factorial : ℝ)) + P * (M * Dq) := by
    have h1 := abs_le.mp (hA (R + 1) le_rfl)
    rw [← hP] at h1
    linarith [h1.2]
  have hsecond : |∑ r ∈ Finset.range (R + 1),
        (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ) -
      ∑ r ∈ Finset.range (R + 1),
        (-1 : ℝ) ^ r * ((D.card : ℝ) ^ r * (M / (r.factorial : ℝ)))| ≤
      ((R : ℝ) + 1) * (P * (M * Dq)) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range (R + 1),
          ((-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ) -
            (-1 : ℝ) ^ r * ((D.card : ℝ) ^ r * (M / (r.factorial : ℝ))))|
        ≤ ∑ r ∈ Finset.range (R + 1),
          |(-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ) -
            (-1 : ℝ) ^ r * ((D.card : ℝ) ^ r * (M / (r.factorial : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (R + 1), P * (M * Dq) := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hA r (Nat.le_of_lt (Finset.mem_range.mp hr))
      _ = ((R : ℝ) + 1) * (P * (M * Dq)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hthird : |∑ r ∈ Finset.range (R + 1),
        (-1 : ℝ) ^ r * ((D.card : ℝ) ^ r * (M / (r.factorial : ℝ))) -
      M * Real.exp (-(D.card : ℝ))| ≤ M * (2 * (P / ((R + 1).factorial : ℝ))) := by
    have heq : ∑ r ∈ Finset.range (R + 1),
          (-1 : ℝ) ^ r * ((D.card : ℝ) ^ r * (M / (r.factorial : ℝ))) -
        M * Real.exp (-(D.card : ℝ)) =
        M * (∑ r ∈ Finset.range (R + 1),
          (-1 : ℝ) ^ r * ((D.card : ℝ) ^ r / (r.factorial : ℝ)) -
            Real.exp (-(D.card : ℝ))) := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [heq, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_left hE hM0
  have t1 := abs_sub_le (∑ σ : Fin n ≃ G, (if dcount D σ = 0 then (1 : ℝ) else 0))
    (∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ))
    (M * Real.exp (-(D.card : ℝ)))
  have t2 := abs_sub_le
    (∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ))
    (∑ r ∈ Finset.range (R + 1),
      (-1 : ℝ) ^ r * ((D.card : ℝ) ^ r * (M / (r.factorial : ℝ))))
    (M * Real.exp (-(D.card : ℝ)))
  have hfin : P * (M / ((R + 1).factorial : ℝ)) + P * (M * Dq) +
      ((R : ℝ) + 1) * (P * (M * Dq)) + M * (2 * (P / ((R + 1).factorial : ℝ))) =
      M * (P * (((R : ℝ) + 2) * Dq + 3 / ((R + 1).factorial : ℝ))) := by ring
  rw [← hP, ← hfin]
  linarith

theorem card_pow_le (d R : ℕ) (hd : 1 ≤ d) (y : ℝ) (hy : (R : ℝ) + 1 ≤ 3 * y) :
    (d : ℝ) ^ (R + 1) ≤ Real.exp (3 * Real.log d * y) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  have hlog : (0 : ℝ) ≤ Real.log d := Real.log_nonneg hd1
  have h1 : (d : ℝ) ^ (R + 1) = Real.exp (((R + 1 : ℕ) : ℝ) * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hdpos]
  rw [h1]
  refine Real.exp_le_exp.mpr ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hy hlog]

theorem miss_bound (d₀ : ℕ) (hd₀ : 1 ≤ d₀) : ∃ n₀ : ℕ,
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G → ∀ D : Finset G, D.card = d₀ →
      |((Finset.univ.filter fun σ : Fin (Fintype.card G) ≃ G => dcount D σ = 0).card : ℝ) /
          (Nat.factorial (Fintype.card G) : ℝ) - Real.exp (-(d₀ : ℝ))| ≤
        1 / (Fintype.card G : ℝ) *
          Real.exp ((34 + 3 * Real.log d₀) * Real.log (Fintype.card G : ℝ) /
            Real.log (Real.log (Fintype.card G : ℝ))) := by
  refine ⟨⌈max (Real.exp 3000) (Real.exp (Real.exp (2 * (d₀ : ℝ))))⌉₊, ?_⟩
  intro G _ _ _ hn0 D hDc
  have hge : max (Real.exp 3000) (Real.exp (Real.exp (2 * (d₀ : ℝ)))) ≤
      (Fintype.card G : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn0)
  have hge1 : Real.exp 3000 ≤ (Fintype.card G : ℝ) := (le_max_left _ _).trans hge
  have hge2 : Real.exp (Real.exp (2 * (d₀ : ℝ))) ≤ (Fintype.card G : ℝ) :=
    (le_max_right _ _).trans hge
  have hn1 : 1 ≤ Fintype.card G := Fintype.card_pos
  have hnpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hn1
  obtain ⟨h, R, h8, hR1, hR2, hbd⟩ := asymp_params_R (Fintype.card G) hge1
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (Fintype.card G : ℝ) := ⟨_, rfl⟩
  obtain ⟨l, hldef⟩ : ∃ l : ℝ, l = Real.log L := ⟨_, rfl⟩
  rw [← hLdef, ← hldef] at hR1 hR2 hbd ⊢
  have hL1 : Real.exp (2 * (d₀ : ℝ)) ≤ L := by
    rw [hLdef]; exact (Real.le_log_iff_exp_le hnpos).mpr hge2
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (Real.exp_pos _) hL1
  have hl1 : 2 * (d₀ : ℝ) ≤ l := by
    rw [hldef]; exact (Real.le_log_iff_exp_le hLpos).mpr hL1
  have hd1 : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd₀
  have hlpos : (0 : ℝ) < l := by linarith
  have hLl : L = Real.exp l := by rw [hldef, Real.exp_log hLpos]
  have hlsq : l * l ≤ 2 * L := by
    have := Real.quadratic_le_exp_of_nonneg hlpos.le
    rw [← hLl] at this
    nlinarith
  have hlx : l ≤ 2 * L / l := by rw [le_div_iff₀ hlpos]; exact hlsq
  have hy2 : (2 : ℝ) ≤ L / l := by
    rw [le_div_iff₀ hlpos]
    have h1 := Real.add_one_le_exp (l / 2)
    have h2 : Real.exp (l / 2) * Real.exp (l / 2) = L := by
      rw [← Real.exp_add, hLl]
      congr 1
      ring
    nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ l / 2 + 1) h1, sq_nonneg (l / 2 - 1)]
  have hRd : 2 * D.card ≤ R + 2 := by
    rw [hDc]
    have : (2 : ℝ) * (d₀ : ℝ) ≤ (R : ℝ) + 2 := by linarith
    exact_mod_cast this
  have hR3 : (R : ℝ) + 1 ≤ 3 * (L / l) := by
    have : 2 * L / l = 2 * (L / l) := by ring
    linarith
  have hcardM : Fintype.card (Fin (Fintype.card G) ≃ G) = Nat.factorial (Fintype.card G) := by
    rw [Fintype.card_equiv (Fintype.equivFin G).symm, Fintype.card_fin]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Fintype.card (Fin (Fintype.card G) ≃ G) : ℝ) := ⟨_, rfl⟩
  have hMf : (Nat.factorial (Fintype.card G) : ℝ) = M := by rw [hM, hcardM]
  have hMpos : (0 : ℝ) < M := by
    rw [← hMf]; exact_mod_cast Nat.factorial_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((R : ℝ) + 2) *
      (((Fintype.card G : ℕ) : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h +
        ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) /
          ((Fintype.card G : ℕ) : ℝ)) + 3 / ((R + 1).factorial : ℝ) := ⟨_, rfl⟩
  rw [← hE] at hbd
  have key := zero_prob_D (G := G) (n := Fintype.card G) rfl hn1 D (by rw [hDc]; exact hd₀)
    h R hRd h8 M _ hM rfl
  rw [← hE, hDc] at key
  have hE0 : (0 : ℝ) ≤ E := by rw [hE]; positivity
  have hEle : E ≤ Real.exp (34 * L / l) / (Fintype.card G : ℝ) := by
    rw [le_div_iff₀ hnpos]
    linarith
  have hP := card_pow_le d₀ R hd₀ (L / l) hR3
  have hZ : ((Finset.univ.filter fun σ : Fin (Fintype.card G) ≃ G => dcount D σ = 0).card : ℝ) =
      ∑ σ : Fin (Fintype.card G) ≃ G, (if dcount D σ = 0 then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
  rw [hZ, hMf]
  have hdiv : (∑ σ : Fin (Fintype.card G) ≃ G, (if dcount D σ = 0 then (1 : ℝ) else 0)) / M -
      Real.exp (-(d₀ : ℝ)) =
      (∑ σ : Fin (Fintype.card G) ≃ G, (if dcount D σ = 0 then (1 : ℝ) else 0) -
        M * Real.exp (-(d₀ : ℝ))) / M := by
    field_simp
  rw [hdiv, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
  refine key.trans ?_
  rw [mul_comm M]
  refine mul_le_mul_of_nonneg_right ?_ hMpos.le
  have hexp : Real.exp ((34 + 3 * Real.log d₀) * L / l) =
      Real.exp (3 * Real.log d₀ * (L / l)) * Real.exp (34 * L / l) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  calc (d₀ : ℝ) ^ (R + 1) * E
      ≤ Real.exp (3 * Real.log d₀ * (L / l)) *
        (Real.exp (34 * L / l) / (Fintype.card G : ℝ)) :=
        mul_le_mul hP hEle hE0 (Real.exp_pos _).le
    _ = 1 / (Fintype.card G : ℝ) *
        (Real.exp (3 * Real.log d₀ * (L / l)) * Real.exp (34 * L / l)) := by ring

end LevProof
