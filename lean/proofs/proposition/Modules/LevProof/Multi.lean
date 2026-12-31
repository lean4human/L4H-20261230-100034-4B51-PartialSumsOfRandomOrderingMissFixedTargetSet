import Mathlib
import LevProof.Generic

open scoped BigOperators

namespace LevProof

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {n : ℕ}

def dcount (D : Finset G) (σ : Fin n ≃ G) : ℕ :=
  ((Finset.Ico 1 n).filter (fun t => psum σ t ∈ D)).card

def extf (T : Finset ℕ) (F : T → G) : ℕ → G :=
  fun t => if h : t ∈ T then F ⟨t, h⟩ else 0

def hitD (n : ℕ) (D : Finset G) (T : Finset ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t ∈ D).card

theorem dchoose_sum_eq (D : Finset G) (r : ℕ) :
    ∑ σ : Fin n ≃ G, ((dcount D σ).choose r) =
      ∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), hitD n D T := by
  have h1 : ∀ σ : Fin n ≃ G,
      (dcount D σ).choose r =
      ∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n),
        if (∀ t ∈ T, psum σ t ∈ D) then 1 else 0 := by
    intro σ
    unfold dcount
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext T
    rw [Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hsub, hc⟩
      exact ⟨⟨fun t ht => (Finset.mem_filter.mp (hsub ht)).1, hc⟩,
        fun t ht => (Finset.mem_filter.mp (hsub ht)).2⟩
    · rintro ⟨⟨hsub, hc⟩, hall⟩
      exact ⟨fun t ht => Finset.mem_filter.mpr ⟨hsub ht, hall t ht⟩, hc⟩
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold hitD
  rw [Finset.card_filter]

theorem ind_split (D : Finset G) (T : Finset ℕ) (σ : Fin n ≃ G) :
    (if ∀ t ∈ T, psum σ t ∈ D then 1 else 0 : ℕ) =
      ∑ F ∈ Fintype.piFinset (fun _ : T => D),
        if (∀ t ∈ T, psum σ t = extf T F t) then 1 else 0 := by
  have h0 : ∀ t : T, ∑ d ∈ D, (if psum σ t.val = d then 1 else 0 : ℕ) =
      if psum σ t.val ∈ D then 1 else 0 := by
    intro t
    rw [Finset.sum_ite_eq]
  have h1 : (if ∀ t ∈ T, psum σ t ∈ D then 1 else 0 : ℕ) =
      ∏ t : T, ∑ d ∈ D, (if psum σ t.val = d then 1 else 0 : ℕ) := by
    simp_rw [h0]
    rw [Finset.prod_ite_zero]
    simp
  rw [h1, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.prod_ite_zero]
  have hiff : (∀ i ∈ (Finset.univ : Finset T), psum σ i.val = F i) ↔
      ∀ t ∈ T, psum σ t = extf T F t := by
    constructor
    · intro hh t ht
      unfold extf
      rw [dif_pos ht]
      exact hh ⟨t, ht⟩ (Finset.mem_univ _)
    · intro hh i _
      have h2 := hh i.val i.2
      unfold extf at h2
      rw [dif_pos i.2] at h2
      exact h2
  by_cases hc : ∀ t ∈ T, psum σ t = extf T F t
  · rw [if_pos hc, if_pos (hiff.mpr hc)]
    simp
  · rw [if_neg hc, if_neg (fun hh => hc (hiff.mp hh))]

theorem hitD_eq (D : Finset G) (T : Finset ℕ) :
    hitD n D T = ∑ F ∈ Fintype.piFinset (fun _ : T => D), hitf n T (extf T F) := by
  unfold hitD hitf
  rw [Finset.card_filter]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact ind_split D T σ

theorem hitD_dev (hG : Fintype.card G = n) (hn1 : 1 ≤ n) (D : Finset G) (hd : 1 ≤ D.card)
    (h r : ℕ) (hn : 8 * h ≤ n)
    (T : Finset ℕ) (hT : T ∈ Finset.powersetCard r (Finset.Ico 1 n)) :
    |(hitD n D T : ℝ) / (D.card : ℝ) ^ r - (Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r| ≤
      (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) +
        (if ¬ goodT n h T then
          ((r : ℝ) + 1) ^ r * ((Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r) else 0) := by
  obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hT
  have hdpos : (0 : ℝ) < (D.card : ℝ) ^ r := by
    have : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hd
    positivity
  have hcard : ((Fintype.piFinset (fun _ : T => D)).card : ℝ) = (D.card : ℝ) ^ r := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hTc]
    push_cast
    rfl
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) +
        (if ¬ goodT n h T then
          ((r : ℝ) + 1) ^ r * ((Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r) else 0) := ⟨_, rfl⟩
  rw [← hB]
  have hsum : |∑ F ∈ Fintype.piFinset (fun _ : T => D),
      ((hitf n T (extf T F) : ℝ) - (Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r)| ≤
      (D.card : ℝ) ^ r * B := by
    calc |∑ F ∈ Fintype.piFinset (fun _ : T => D),
          ((hitf n T (extf T F) : ℝ) - (Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r)|
        ≤ ∑ F ∈ Fintype.piFinset (fun _ : T => D),
          |(hitf n T (extf T F) : ℝ) - (Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _F ∈ Fintype.piFinset (fun _ : T => D), B := by
          refine Finset.sum_le_sum fun F _ => ?_
          rw [hB]
          exact hitf_dev hG hn1 (extf T F) h r hn T hT
      _ = (D.card : ℝ) ^ r * B := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have heq : (hitD n D T : ℝ) / (D.card : ℝ) ^ r -
      (Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r =
      (∑ F ∈ Fintype.piFinset (fun _ : T => D),
      ((hitf n T (extf T F) : ℝ) - (Fintype.card (Fin n ≃ G) : ℝ) / (n : ℝ) ^ r)) /
        (D.card : ℝ) ^ r := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hitD_eq]
    push_cast
    field_simp
  rw [heq, abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos]
  linarith

theorem AD_bound (hG : Fintype.card G = n) (hn1 : 1 ≤ n) (D : Finset G) (hd : 1 ≤ D.card)
    (h R r : ℕ) (hr : r ≤ R + 1) (hn : 8 * h ≤ n) :
    |∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ) -
        (D.card : ℝ) ^ r * ((Fintype.card (Fin n ≃ G) : ℝ) / (r.factorial : ℝ))| ≤
      (D.card : ℝ) ^ r * ((Fintype.card (Fin n ≃ G) : ℝ) *
        ((n : ℝ) ^ (R + 1) * (3 / 4 : ℝ) ^ h +
          ((h : ℝ) + 1) * (((R : ℝ) + 1) * ((R : ℝ) + 3) * 3 ^ (R + 1)) / n)) := by
  have hdpos : (0 : ℝ) < (D.card : ℝ) ^ r := by
    have : (0 : ℝ) < (D.card : ℝ) := by exact_mod_cast hd
    positivity
  have key := gen_A (n := n) hn1 (Fintype.card (Fin n ≃ G) : ℝ) (Nat.cast_nonneg _) h R r hr
    (fun T => (hitD n D T : ℝ) / (D.card : ℝ) ^ r)
    (fun T hT => hitD_dev hG hn1 D hd h r hn T hT)
  have hsum : ∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ) =
      (D.card : ℝ) ^ r *
        ∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), (hitD n D T : ℝ) / (D.card : ℝ) ^ r := by
    have h1 := dchoose_sum_eq (n := n) D r
    have h2 : ∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ) =
        ∑ T ∈ Finset.powersetCard r (Finset.Ico 1 n), (hitD n D T : ℝ) := by
      exact_mod_cast h1
    rw [h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    field_simp
  rw [hsum, ← mul_sub, abs_mul, abs_of_pos hdpos]
  exact mul_le_mul_of_nonneg_left key hdpos.le

theorem exp_series_D (d R : ℕ) (hR : 2 * d ≤ R + 2) :
    |∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ((d : ℝ) ^ r / (r.factorial : ℝ)) -
        Real.exp (-(d : ℝ))| ≤ 2 * ((d : ℝ) ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
  have hx : ‖((-(d : ℝ) : ℝ) : ℂ)‖ = (d : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (Nat.cast_nonneg d)]
  have hR' : (2 : ℝ) * d ≤ (R : ℝ) + 2 := by exact_mod_cast hR
  have h := Complex.exp_bound' (x := ((-(d : ℝ) : ℝ) : ℂ)) (n := R + 1) (by
    rw [hx, div_le_iff₀ (by positivity)]
    push_cast
    linarith)
  have hc : Complex.exp ((-(d : ℝ) : ℝ) : ℂ) -
      ∑ m ∈ Finset.range (R + 1), ((-(d : ℝ) : ℝ) : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp (-(d : ℝ)) -
        ∑ m ∈ Finset.range (R + 1), (-(d : ℝ)) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc, Complex.norm_real, hx, Real.norm_eq_abs] at h
  have hs : ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ((d : ℝ) ^ r / (r.factorial : ℝ)) =
      ∑ m ∈ Finset.range (R + 1), (-(d : ℝ)) ^ m / (m.factorial : ℝ) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [neg_pow]
    ring
  rw [hs, abs_sub_comm]
  refine h.trans (le_of_eq ?_)
  ring

theorem dzero_sum_bonferroni (D : Finset G) (R : ℕ) :
    |∑ σ : Fin n ≃ G, (if dcount D σ = 0 then (1 : ℝ) else 0) -
        ∑ r ∈ Finset.range (R + 1),
          (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ)| ≤
      ∑ σ : Fin n ≃ G, ((dcount D σ).choose (R + 1) : ℝ) := by
  have hrew : ∑ σ : Fin n ≃ G, (if dcount D σ = 0 then (1 : ℝ) else 0) -
      ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ∑ σ : Fin n ≃ G, ((dcount D σ).choose r : ℝ) =
      ∑ σ : Fin n ≃ G, ((if dcount D σ = 0 then (1 : ℝ) else 0) -
        ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * ((dcount D σ).choose r : ℝ)) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
  rw [hrew]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => bonferroni _ R)

end LevProof
