import Mathlib
import LevProof.Tuple
import LevProof.Moment

open scoped BigOperators

namespace LevProof

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {n : ℕ}

def hitf (n : ℕ) (T : Finset ℕ) (f : ℕ → G) : ℕ :=
  (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t).card

theorem hitf_dev (hG : Fintype.card G = n) (hn1 : 1 ≤ n) (f : ℕ → G) (h r : ℕ) (hn : 8 * h ≤ n)
    (T : Finset ℕ) (hT : T ∈ Finset.powersetCard r (Finset.Ico 1 n)) :
    |(hitf n T f : ℝ) - (Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r| ≤
      (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) +
        (if ¬ goodT n h T then
          ((r : ℝ) + 1) ^ r * ((Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r) else 0) := by
  obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnr : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  have hM0 : (0 : ℝ) ≤ (Fintype.card (Fin n ≃ G) : ℝ) := Nat.cast_nonneg _
  by_cases hgood : goodT n h T
  · rw [if_neg (not_not.mpr hgood), add_zero]
    obtain ⟨hlo, hhi, hsep⟩ := hgood
    have key := good_estimate_f (n := n) f T h hlo hhi hsep hn
    rw [hG, hTc] at key
    exact key
  · rw [if_pos hgood]
    have hany := any_bound_f (n := n) f T hTS
    rw [hTc] at hany
    have hany' : (hitf n T f : ℝ) * (n : ℝ) ^ r ≤
        ((r : ℝ) + 1) ^ r * (Fintype.card (Fin n ≃ G) : ℝ) := by
      unfold hitf
      exact_mod_cast hany
    have h1 : (hitf n T f : ℝ) ≤
        ((r : ℝ) + 1) ^ r * ((Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r) := by
      rw [← mul_div_assoc, le_div_iff₀ hnr]
      exact hany'
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hone : (1 : ℝ) ≤ ((r : ℝ) + 1) ^ r := one_le_pow₀ (by linarith)
    have hw0 : (0 : ℝ) ≤ (Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r := div_nonneg hM0 hnr.le
    have h2 := le_mul_of_one_le_left hw0 hone
    have h3 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) := by positivity
    have h4 : (0 : ℝ) ≤ (hitf n T f : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith

theorem gen_moment (hn1 : 1 ≤ n) (M : ℝ) (hMnn : 0 ≤ M) (h r : ℕ)
    (H : Finset ℕ → ℝ)
    (hH : ∀ T ∈ Finset.powersetCard r (Finset.Ico 1 n),
      |H T - M / (n : ℝ) ^ r| ≤ (3 / 4 : ℝ) ^ h * M +
        (if ¬ goodT n h T then ((r : ℝ) + 1) ^ r * (M / (n : ℝ) ^ r) else 0)) :
    |∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), H T -
        ((n - 1).choose r : ℝ) * (M / (n : ℝ) ^ r)| ≤
      M *
        ((n : ℝ) ^ r * (3 / 4 : ℝ) ^ h + (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r / n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnr : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  have hM0 : (0 : ℝ) ≤ M := hMnn
  have hcardPS : (Finset.powersetCard r (Finset.Ico 1 n)).card = (n - 1).choose r := by
    rw [Finset.card_powersetCard, Nat.card_Ico]
  have hC : ((n - 1).choose r : ℝ) ≤ (n : ℝ) ^ r := by
    have : (n - 1).choose r ≤ n ^ r :=
      calc (n - 1).choose r ≤ r.factorial * (n - 1).choose r :=
            Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
        _ = (n - 1).descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ (n - 1) ^ r := Nat.descFactorial_le_pow _ _
        _ ≤ n ^ r := Nat.pow_le_pow_left (Nat.sub_le n 1) r
    exact_mod_cast this
  have hb : (((Finset.powersetCard r (Finset.Ico 1 n)).filter
      (fun T => ¬ goodT n h T)).card : ℝ) * (r.factorial : ℝ) * (n : ℝ) ≤
      (h : ℝ) * r * ((r : ℝ) + 2) * (n : ℝ) ^ r := by
    exact_mod_cast bad_card_le n h r
  have hp : ((r : ℝ) + 1) ^ r ≤ 3 ^ r * (r.factorial : ℝ) := by
    exact_mod_cast succ_pow_le_three_pow_factorial r
  have hb0 : (0 : ℝ) ≤ (((Finset.powersetCard r (Finset.Ico 1 n)).filter
      (fun T => ¬ goodT n h T)).card : ℝ) := Nat.cast_nonneg _
  have key : (((Finset.powersetCard r (Finset.Ico 1 n)).filter
      (fun T => ¬ goodT n h T)).card : ℝ) * ((r : ℝ) + 1) ^ r * (n : ℝ) ≤
      (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r * (n : ℝ) ^ r := by
    calc (((Finset.powersetCard r (Finset.Ico 1 n)).filter
          (fun T => ¬ goodT n h T)).card : ℝ) * ((r : ℝ) + 1) ^ r * (n : ℝ)
        ≤ (((Finset.powersetCard r (Finset.Ico 1 n)).filter
          (fun T => ¬ goodT n h T)).card : ℝ) * (3 ^ r * (r.factorial : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hb0) hnpos.le
      _ = 3 ^ r * ((((Finset.powersetCard r (Finset.Ico 1 n)).filter
          (fun T => ¬ goodT n h T)).card : ℝ) * (r.factorial : ℝ) * (n : ℝ)) := by ring
      _ ≤ 3 ^ r * ((h : ℝ) * r * ((r : ℝ) + 2) * (n : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r * (n : ℝ) ^ r := by ring
  have key2 : (((Finset.powersetCard r (Finset.Ico 1 n)).filter
      (fun T => ¬ goodT n h T)).card : ℝ) * ((r : ℝ) + 1) ^ r / (n : ℝ) ^ r ≤
      (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r / n := by
    rw [div_le_div_iff₀ hnr hnpos]
    exact key
  have hrew : ∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), H T -
      ((n - 1).choose r : ℝ) * (M / (n : ℝ) ^ r) =
      ∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n),
        (H T - M / (n : ℝ) ^ r) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcardPS, nsmul_eq_mul]
  rw [hrew]
  calc |∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n),
        (H T - M / (n : ℝ) ^ r)|
      ≤ ∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n),
        |H T - M / (n : ℝ) ^ r| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n),
        ((3 / 4 : ℝ) ^ h * M +
          (if ¬ goodT n h T then
            ((r : ℝ) + 1) ^ r * (M / (n : ℝ) ^ r) else 0)) :=
        Finset.sum_le_sum fun T hT => hH T hT
    _ = ((n - 1).choose r : ℝ) * ((3 / 4 : ℝ) ^ h * M) +
        (((Finset.powersetCard r (Finset.Ico 1 n)).filter (fun T => ¬ goodT n h T)).card : ℝ) *
          (((r : ℝ) + 1) ^ r * (M / (n : ℝ) ^ r)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardPS, nsmul_eq_mul, Finset.sum_ite,
          Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ r * ((3 / 4 : ℝ) ^ h * M) +
        M * ((h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r / n) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hC (by positivity)) ?_
        calc (((Finset.powersetCard r (Finset.Ico 1 n)).filter
              (fun T => ¬ goodT n h T)).card : ℝ) *
              (((r : ℝ) + 1) ^ r * (M / (n : ℝ) ^ r))
            = M *
              ((((Finset.powersetCard r (Finset.Ico 1 n)).filter
                (fun T => ¬ goodT n h T)).card : ℝ) * ((r : ℝ) + 1) ^ r / (n : ℝ) ^ r) := by ring
          _ ≤ M * ((h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r / n) :=
              mul_le_mul_of_nonneg_left key2 hM0
    _ = M *
        ((n : ℝ) ^ r * (3 / 4 : ℝ) ^ h + (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r / n) := by ring

theorem gen_A (hn1 : 1 ≤ n) (M : ℝ) (hMnn : 0 ≤ M) (h R r : ℕ) (hr : r ≤ R + 1)
    (H : Finset ℕ → ℝ)
    (hH : ∀ T ∈ Finset.powersetCard r (Finset.Ico 1 n),
      |H T - M / (n : ℝ) ^ r| ≤ (3 / 4 : ℝ) ^ h * M +
        (if ¬ goodT n h T then ((r : ℝ) + 1) ^ r * (M / (n : ℝ) ^ r) else 0)) :
    |∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), H T -
        M / (r.factorial : ℝ)| ≤
      M *
        ((n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h +
          ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnr : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  have hM0 : (0 : ℝ) ≤ M := hMnn
  have hf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hf1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hr' : (r : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast hr
  have hmd := gen_moment hn1 M hMnn h r H hH
  obtain ⟨e1, e2⟩ := elem_target n r hn1
  have hsecond : |((n - 1).choose r : ℝ) * (M / (n : ℝ) ^ r) -
      M / (r.factorial : ℝ)| ≤
      M *
        ((r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ) * (r.factorial : ℝ))) := by
    have heq : ((n - 1).choose r : ℝ) * (M / (n : ℝ) ^ r) -
        M / (r.factorial : ℝ) =
        -(M *
          (1 / (r.factorial : ℝ) - ((n - 1).choose r : ℝ) / (n : ℝ) ^ r)) := by ring
    rw [heq, abs_neg, abs_of_nonneg (mul_nonneg hM0 e1)]
    exact mul_le_mul_of_nonneg_left e2 hM0
  have h3 : (3 : ℝ) ^ r ≤ 3 ^ (R + 1) := pow_le_pow_right₀ (by norm_num) hr
  have h3one : (1 : ℝ) ≤ 3 ^ (R + 1) := one_le_pow₀ (by norm_num)
  have hnpow : (n : ℝ) ^ r ≤ (n : ℝ) ^ (R + 1) := pow_le_pow_right₀ hn1' hr
  have a1 : (r : ℝ) * ((r : ℝ) + 2) ≤ ((R : ℝ) + 1) * ((R : ℝ) + 3) := by nlinarith
  have a2 : (r : ℝ) * ((r : ℝ) + 2) * 3 ^ r ≤ ((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1) :=
    mul_le_mul a1 h3 (by positivity) (by positivity)
  have a3 : (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r ≤
      (h : ℝ) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) := by
    calc (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r = (h : ℝ) * ((r : ℝ) * ((r : ℝ) + 2) * 3 ^ r) := by
          ring
      _ ≤ (h : ℝ) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) :=
          mul_le_mul_of_nonneg_left a2 hh0
  have b1 : (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ) * (r.factorial : ℝ)) ≤
      (r : ℝ) * ((r : ℝ) + 1) / n := by
    apply div_le_div_of_nonneg_left (by positivity) hnpos
    nlinarith
  have b2 : (r : ℝ) * ((r : ℝ) + 1) ≤ ((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1) := by
    have : (r : ℝ) * ((r : ℝ) + 1) ≤ ((R : ℝ) + 1) * ((R : ℝ) + 3) := by nlinarith
    exact this.trans (le_mul_of_one_le_right (by positivity) h3one)
  have c1 : (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r / n ≤
      (h : ℝ) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n :=
    div_le_div_of_nonneg_right a3 hnpos.le
  have c2 : (r : ℝ) * ((r : ℝ) + 1) / n ≤ ((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1) / n :=
    div_le_div_of_nonneg_right b2 hnpos.le
  have c3 : (n : ℝ) ^ r * (3 / 4 : ℝ) ^ h ≤ (n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h :=
    mul_le_mul_of_nonneg_right hnpow (by positivity)
  have htri : |∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), H T -
      M / (r.factorial : ℝ)| ≤
      |∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), H T -
        ((n - 1).choose r : ℝ) * (M / (n : ℝ) ^ r)| +
      |((n - 1).choose r : ℝ) * (M / (n : ℝ) ^ r) -
        M / (r.factorial : ℝ)| := abs_sub_le _ _ _
  have hsum : (n : ℝ) ^ r * (3 / 4 : ℝ) ^ h + (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r / n +
      (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ) * (r.factorial : ℝ)) ≤
      (n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h +
          ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n := by
    have : ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n =
        (h : ℝ) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n +
        ((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1) / n := by ring
    rw [this]
    linarith
  calc |∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), H T -
        M / (r.factorial : ℝ)|
      ≤ M *
          ((n : ℝ) ^ r * (3 / 4 : ℝ) ^ h + (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r / n) +
        M *
          ((r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ) * (r.factorial : ℝ))) :=
        htri.trans (add_le_add hmd hsecond)
    _ = M *
          ((n : ℝ) ^ r * (3 / 4 : ℝ) ^ h + (h : ℝ) * r * ((r : ℝ) + 2) * 3 ^ r / n +
            (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ) * (r.factorial : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum hM0

end LevProof
