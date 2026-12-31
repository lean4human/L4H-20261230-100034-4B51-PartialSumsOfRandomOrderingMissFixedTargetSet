import Mathlib

open scoped BigOperators

namespace LevProof

theorem exp_eight_le_R : Real.exp 8 ≤ 3000 := by
  have h1 : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 8 ≤ (2.7182818286 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 8
  rw [h1]
  refine h2.trans ?_
  norm_num

theorem asymp_params_R (n : ℕ) (hn : Real.exp 3000 ≤ (n : ℝ)) :
    ∃ h R : ℕ, 8 * h ≤ n ∧ 2 * Real.log n / Real.log (Real.log n) ≤ (R : ℝ) ∧
      (R : ℝ) < 2 * Real.log n / Real.log (Real.log n) + 1 ∧
      1 + (n : ℝ) * (((R : ℝ) + 2) * ((n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h +
        ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n) +
        3 / ((R + 1).factorial : ℝ)) ≤
      Real.exp (34 * Real.log n / Real.log (Real.log n)) := by
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hne : (n : ℝ) ≠ 0 := hnpos.ne'
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log n := ⟨_, rfl⟩
  have hL : (3000 : ℝ) ≤ L := by
    rw [hLdef]; exact (Real.le_log_iff_exp_le hnpos).mpr hn
  have hnL : (n : ℝ) = Real.exp L := by rw [hLdef, Real.exp_log hnpos]
  have hLpos : (0 : ℝ) < L := by linarith
  obtain ⟨l, hldef⟩ : ∃ l : ℝ, l = Real.log L := ⟨_, rfl⟩
  have hl8 : (8 : ℝ) ≤ l := by
    rw [hldef]; exact (Real.le_log_iff_exp_le hLpos).mpr (exp_eight_le_R.trans hL)
  have hLl : L = Real.exp l := by rw [hldef, Real.exp_log hLpos]
  have hlpos : (0 : ℝ) < l := by linarith
  have hlsq : l * l ≤ 2 * L := by
    have := Real.quadratic_le_exp_of_nonneg hlpos.le
    rw [← hLl] at this
    nlinarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 2 * L / l := ⟨_, rfl⟩
  have hlx : l ≤ x := by rw [hxdef, le_div_iff₀ hlpos]; exact hlsq
  have hxL : x ≤ L := by rw [hxdef, div_le_iff₀ hlpos]; nlinarith
  have hxl : x * (l / 2) = L := by rw [hxdef]; field_simp
  have hx0 : (0 : ℝ) < x := by linarith
  have hLexp : L ≤ Real.exp x := by rw [hLl]; exact Real.exp_le_exp.mpr hlx
  have hlogl : Real.log l ≤ l / 2 - 1 := by
    rw [Real.log_le_iff_le_exp hlpos]
    have := Real.quadratic_le_exp_of_nonneg (x := l / 2 - 1) (by linarith)
    nlinarith
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌈x⌉₊ := ⟨_, rfl⟩
  have hR1 : x ≤ (R : ℝ) := by rw [hRdef]; exact Nat.le_ceil x
  have hR2 : (R : ℝ) < x + 1 := by rw [hRdef]; exact Nat.ceil_lt_add_one hx0.le
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = ⌈L⌉₊ := ⟨_, rfl⟩
  have hc1 : L ≤ (c : ℝ) := by rw [hcdef]; exact Nat.le_ceil L
  have hc2 : (c : ℝ) < L + 1 := by rw [hcdef]; exact Nat.ceil_lt_add_one hLpos.le
  have hRr0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  refine ⟨4 * (R + 3) * c, R, ?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [← hLdef, ← hldef, ← hxdef]; exact hR1
  · rw [← hLdef, ← hldef, ← hxdef]; exact hR2
  rotate_left
  · have hexp3 : L ^ 3 / 6 ≤ Real.exp L := by
      have h4 := Real.sum_le_exp_of_nonneg hLpos.le 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h4
      norm_num [Nat.factorial] at h4
      nlinarith [sq_nonneg L]
    have h1 : ((R : ℝ) + 3) * c ≤ (L + 5) * (L + 1) :=
      mul_le_mul (by linarith) hc2.le hc0 (by linarith)
    have h2 : (L + 5) * (L + 1) ≤ 4 * L ^ 2 := by nlinarith
    have h3 : 128 * L ^ 2 ≤ L ^ 3 / 6 := by
      nlinarith [mul_nonneg (sq_nonneg L) (by linarith : (0 : ℝ) ≤ L - 768)]
    have hfin : ((8 * (4 * (R + 3) * c) : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      rw [hnL]
      linarith
    exact_mod_cast hfin
  · have hk : x ≤ (R : ℝ) + 1 := by linarith
    have hkpos : (0 : ℝ) < (R : ℝ) + 1 := by linarith
    have hFpos : (0 : ℝ) < ((R + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hF : (n : ℝ) ≤ ((R + 1).factorial : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg hkpos.le (R + 2)
      have hterm : ((R : ℝ) + 1) ^ (R + 1) / ((R + 1).factorial : ℝ) ≤
          ∑ i ∈ Finset.range (R + 2), ((R : ℝ) + 1) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => ((R : ℝ) + 1) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
      have h1 : ((R : ℝ) + 1) ^ (R + 1) ≤
          Real.exp ((R : ℝ) + 1) * ((R + 1).factorial : ℝ) := by
        rw [← div_le_iff₀ hFpos]; exact hterm.trans hsum
      have h2 : ((R : ℝ) + 1) ^ (R + 1) =
          Real.exp (((R : ℝ) + 1) * Real.log ((R : ℝ) + 1)) := by
        have hcast : (((R + 1 : ℕ) : ℝ)) * Real.log ((R : ℝ) + 1) =
            ((R : ℝ) + 1) * Real.log ((R : ℝ) + 1) := by push_cast; ring
        rw [← hcast, Real.exp_nat_mul, Real.exp_log hkpos]
      have hlogk : l / 2 + 1 ≤ Real.log ((R : ℝ) + 1) := by
        have ha : Real.log x ≤ Real.log ((R : ℝ) + 1) := Real.log_le_log hx0 hk
        have hb : Real.log x = Real.log 2 + Real.log L - Real.log l := by
          rw [hxdef, Real.log_div (by positivity) hlpos.ne',
            Real.log_mul (by norm_num) hLpos.ne']
        have hc : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        rw [← hldef] at hb
        linarith
      have h3 : L ≤ ((R : ℝ) + 1) * Real.log ((R : ℝ) + 1) - ((R : ℝ) + 1) := by
        have hm : x * (l / 2) ≤ ((R : ℝ) + 1) * (Real.log ((R : ℝ) + 1) - 1) :=
          mul_le_mul hk (by linarith) (by linarith) hkpos.le
        rw [hxl] at hm
        linarith
      have h4 : Real.exp L * Real.exp ((R : ℝ) + 1) ≤
          ((R + 1).factorial : ℝ) * Real.exp ((R : ℝ) + 1) := by
        rw [← Real.exp_add, mul_comm ((R + 1).factorial : ℝ)]
        calc Real.exp (L + ((R : ℝ) + 1))
            ≤ Real.exp (((R : ℝ) + 1) * Real.log ((R : ℝ) + 1)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = ((R : ℝ) + 1) ^ (R + 1) := h2.symm
          _ ≤ _ := h1
      rw [hnL]
      exact le_of_mul_le_mul_right h4 (Real.exp_pos _)
    have hD3 : (3 / 4 : ℝ) ^ (4 * (R + 3) * c) ≤ Real.exp (-(((R : ℝ) + 3) * c)) := by
      have h34 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
        have := Real.add_one_le_exp (-(1 / 4 : ℝ)); linarith
      calc (3 / 4 : ℝ) ^ (4 * (R + 3) * c)
          ≤ (Real.exp (-(1 / 4))) ^ (4 * (R + 3) * c) :=
            pow_le_pow_left₀ (by norm_num) h34 _
        _ = Real.exp (-(((R : ℝ) + 3) * c)) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hB2 : (n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ (4 * (R + 3) * c) * n ≤ 1 := by
      have e1 : (n : ℝ) ^ (R + 1) * n = Real.exp (((R : ℝ) + 2) * L) := by
        rw [← pow_succ, hnL, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc (n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ (4 * (R + 3) * c) * n
          = (n : ℝ) ^ (R + 1) * n * (3 / 4 : ℝ) ^ (4 * (R + 3) * c) := by ring
        _ = Real.exp (((R : ℝ) + 2) * L) * (3 / 4 : ℝ) ^ (4 * (R + 3) * c) := by rw [e1]
        _ ≤ Real.exp (((R : ℝ) + 2) * L) * Real.exp (-(((R : ℝ) + 3) * c)) :=
            mul_le_mul_of_nonneg_left hD3 (Real.exp_pos _).le
        _ = Real.exp (((R : ℝ) + 2) * L + -(((R : ℝ) + 3) * c)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by
            nlinarith [mul_le_mul_of_nonneg_left hc1 (by linarith : (0 : ℝ) ≤ (R : ℝ) + 3)])
        _ = 1 := Real.exp_zero
    have hh : ((4 * (R + 3) * c : ℕ) : ℝ) + 1 ≤ 9 * (((R : ℝ) + 3) * L) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hc2.le (by linarith : (0 : ℝ) ≤ (R : ℝ) + 3),
        mul_nonneg (by linarith : (0 : ℝ) ≤ (R : ℝ) + 3) (by linarith : (0 : ℝ) ≤ L - 3000)]
    have hB4 : (n : ℝ) / ((R + 1).factorial : ℝ) ≤ 1 := (div_le_one hFpos).mpr hF
    have hQ0 : (0 : ℝ) ≤ (R : ℝ) + 3 := by linarith
    have hQexp : (R : ℝ) + 3 ≤ Real.exp ((R : ℝ) + 3) := by
      have := Real.add_one_le_exp ((R : ℝ) + 3); linarith
    have p1 : ((R : ℝ) + 3) ^ 4 ≤ Real.exp (4 * ((R : ℝ) + 3)) := by
      calc ((R : ℝ) + 3) ^ 4 ≤ (Real.exp ((R : ℝ) + 3)) ^ 4 := pow_le_pow_left₀ hQ0 hQexp 4
        _ = Real.exp (4 * ((R : ℝ) + 3)) := by rw [← Real.exp_nat_mul]; norm_num
    have p2 : (3 : ℝ) ^ (R + 1) ≤ Real.exp (2 * ((R : ℝ) + 3)) := by
      have h3e : (3 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      calc (3 : ℝ) ^ (R + 1) ≤ (Real.exp 2) ^ (R + 1) := pow_le_pow_left₀ (by norm_num) h3e _
        _ = Real.exp (((R + 1 : ℕ) : ℝ) * 2) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (2 * ((R : ℝ) + 3)) := Real.exp_le_exp.mpr (by push_cast; linarith)
    have p9 : (9 : ℝ) ≤ Real.exp 4 := by
      have := Real.quadratic_le_exp_of_nonneg (x := (4 : ℝ)) (by norm_num)
      norm_num at this
      linarith
    have p3pos : (0 : ℝ) ≤ (3 : ℝ) ^ (R + 1) := by positivity
    have prod : 9 * ((R : ℝ) + 3) ^ 4 * L * 3 ^ (R + 1) ≤
        Real.exp 4 * Real.exp (4 * ((R : ℝ) + 3)) * Real.exp x *
          Real.exp (2 * ((R : ℝ) + 3)) := by
      have q1 : 9 * ((R : ℝ) + 3) ^ 4 ≤ Real.exp 4 * Real.exp (4 * ((R : ℝ) + 3)) :=
        mul_le_mul p9 p1 (by positivity) (Real.exp_pos _).le
      have q2 : 9 * ((R : ℝ) + 3) ^ 4 * L ≤
          Real.exp 4 * Real.exp (4 * ((R : ℝ) + 3)) * Real.exp x :=
        mul_le_mul q1 hLexp hLpos.le (by positivity)
      exact mul_le_mul q2 p2 p3pos (by positivity)
    have hEtot : Real.exp 4 * Real.exp (4 * ((R : ℝ) + 3)) * Real.exp x *
        Real.exp (2 * ((R : ℝ) + 3)) =
        Real.exp (4 + 4 * ((R : ℝ) + 3) + x + 2 * ((R : ℝ) + 3)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]
    have hsmall : (R : ℝ) + 3 + 3 ≤ Real.exp (4 + 4 * ((R : ℝ) + 3) + x + 2 * ((R : ℝ) + 3)) := by
      have h1 := Real.add_one_le_exp ((R : ℝ) + 3 + 2)
      have h2 : Real.exp ((R : ℝ) + 3 + 2) ≤
          Real.exp (4 + 4 * ((R : ℝ) + 3) + x + 2 * ((R : ℝ) + 3)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have hT3 : ((R : ℝ) + 2) * ((((4 * (R + 3) * c : ℕ) : ℝ) + 1) *
        (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1))) ≤
        9 * ((R : ℝ) + 3) ^ 4 * L * 3 ^ (R + 1) := by
      have a1 : ((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1) ≤
          ((R : ℝ) + 3) * ((R : ℝ) + 3) * 3 ^ (R + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hQ0) p3pos
      have a2 : (((4 * (R + 3) * c : ℕ) : ℝ) + 1) *
          (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) ≤
          9 * (((R : ℝ) + 3) * L) * (((R : ℝ) + 3) * ((R : ℝ) + 3) * 3 ^ (R + 1)) :=
        mul_le_mul hh a1 (by positivity) (by positivity)
      have a3 : ((R : ℝ) + 2) * ((((4 * (R + 3) * c : ℕ) : ℝ) + 1) *
          (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1))) ≤
          ((R : ℝ) + 3) *
            (9 * (((R : ℝ) + 3) * L) * (((R : ℝ) + 3) * ((R : ℝ) + 3) * 3 ^ (R + 1))) :=
        mul_le_mul (by linarith) a2 (by positivity) hQ0
      calc _ ≤ _ := a3
        _ = 9 * ((R : ℝ) + 3) ^ 4 * L * 3 ^ (R + 1) := by ring
    have halg : ∀ A P B Fi : ℝ, (n : ℝ) * (A * (P + B / n) + Fi) =
        A * (P * n) + A * B + n * Fi := by
      intro A P B Fi
      have hc : (n : ℝ) * (B / n) = B := by field_simp
      calc (n : ℝ) * (A * (P + B / n) + Fi)
          = A * (P * n) + A * ((n : ℝ) * (B / n)) + n * Fi := by ring
        _ = A * (P * n) + A * B + n * Fi := by rw [hc]
    have hexpand : (n : ℝ) * (((R : ℝ) + 2) * ((n : ℝ) ^ (R + 1) *
          (3 / 4 : ℝ) ^ (4 * (R + 3) * c) +
        (((4 * (R + 3) * c : ℕ) : ℝ) + 1) *
          (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n) +
        3 / ((R + 1).factorial : ℝ)) =
        ((R : ℝ) + 2) * ((n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ (4 * (R + 3) * c) * n) +
        ((R : ℝ) + 2) * ((((4 * (R + 3) * c : ℕ) : ℝ) + 1) *
          (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1))) +
        3 * ((n : ℝ) / ((R + 1).factorial : ℝ)) := by
      rw [halg]
      ring
    have hT2 : ((R : ℝ) + 2) * ((n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ (4 * (R + 3) * c) * n) ≤
        (R : ℝ) + 2 := by
      have := mul_le_mul_of_nonneg_left hB2 (by linarith : (0 : ℝ) ≤ (R : ℝ) + 2)
      linarith
    have hexponent : 1 + (4 + 4 * ((R : ℝ) + 3) + x + 2 * ((R : ℝ) + 3)) ≤ 34 * L / l := by
      have : 34 * L / l = 17 * x := by rw [hxdef]; ring
      rw [this]
      linarith
    rw [hexpand, ← hLdef, ← hldef]
    calc 1 + (((R : ℝ) + 2) * ((n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ (4 * (R + 3) * c) * n) +
          ((R : ℝ) + 2) * ((((4 * (R + 3) * c : ℕ) : ℝ) + 1) *
            (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1))) +
          3 * ((n : ℝ) / ((R + 1).factorial : ℝ)))
        ≤ 2 * Real.exp (4 + 4 * ((R : ℝ) + 3) + x + 2 * ((R : ℝ) + 3)) := by
          rw [← hEtot]
          rw [← hEtot] at hsmall
          linarith
      _ ≤ Real.exp 1 * Real.exp (4 + 4 * ((R : ℝ) + 3) + x + 2 * ((R : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (1 + (4 + 4 * ((R : ℝ) + 3) + x + 2 * ((R : ℝ) + 3))) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (34 * L / l) := Real.exp_le_exp.mpr hexponent

end LevProof
