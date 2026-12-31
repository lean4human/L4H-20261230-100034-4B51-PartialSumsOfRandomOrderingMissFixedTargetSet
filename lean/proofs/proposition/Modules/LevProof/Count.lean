import Mathlib

open scoped BigOperators

namespace LevProof

theorem desc_bounds (n : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    ((n - 1).descFactorial r : ℝ) ≤ (n : ℝ) ^ r ∧
    (2 * (n : ℝ) - (r : ℝ) * ((r : ℝ) + 1)) * (n : ℝ) ^ r ≤
      2 * (n : ℝ) * ((n - 1).descFactorial r : ℝ) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨h1, h2⟩ := ih
    have hd0 : (0 : ℝ) ≤ ((n - 1).descFactorial r : ℝ) := by positivity
    have hN : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    have hm0 : (0 : ℝ) ≤ ((n - 1 - r : ℕ) : ℝ) := by positivity
    have hmle : ((n - 1 - r : ℕ) : ℝ) ≤ (n : ℝ) := by
      have : n - 1 - r ≤ n := by omega
      exact_mod_cast this
    have hmge : (n : ℝ) - ((r : ℝ) + 1) ≤ ((n - 1 - r : ℕ) : ℝ) := by
      by_cases h : r + 1 ≤ n
      · have : n - 1 - r = n - (r + 1) := by omega
        rw [this, Nat.cast_sub h]; push_cast; linarith
      · have h' : (n : ℝ) < (r : ℝ) + 1 := by
          have : n < r + 1 := by omega
          exact_mod_cast this
        linarith
    rw [Nat.descFactorial_succ]
    push_cast
    rw [pow_succ]
    set d : ℝ := ((n - 1).descFactorial r : ℝ) with hd
    set N : ℝ := (n : ℝ) ^ r with hNdef
    set m : ℝ := ((n - 1 - r : ℕ) : ℝ) with hmdef
    constructor
    · nlinarith [mul_le_mul hmle h1 hd0 (by linarith : (0 : ℝ) ≤ (n : ℝ))]
    · by_cases hc : (r : ℝ) + 1 ≤ (n : ℝ)
      · have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
        have e1 : 2 * (n : ℝ) * d * ((n : ℝ) - ((r : ℝ) + 1)) ≤ 2 * (n : ℝ) * d * m :=
          mul_le_mul_of_nonneg_left hmge (by positivity)
        have e2 : (2 * (n : ℝ) - (r : ℝ) * ((r : ℝ) + 1)) * N * ((n : ℝ) - ((r : ℝ) + 1)) ≤
            2 * (n : ℝ) * d * ((n : ℝ) - ((r : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right h2 (by linarith)
        have e3 : (0 : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) ^ 2 * N := by positivity
        nlinarith [e1, e2, e3]
      · rw [not_le] at hc
        have hr0 : (0 : ℝ) ≤ (r : ℝ) := by positivity
        have e1 : (0 : ℝ) ≤ 2 * (n : ℝ) * (m * d) := by positivity
        have e2 : (2 * (n : ℝ) - ((r : ℝ) + 1) * ((r : ℝ) + 1 + 1)) ≤ 0 := by nlinarith
        have e3 : (2 * (n : ℝ) - ((r : ℝ) + 1) * ((r : ℝ) + 1 + 1)) * (N * (n : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg e2 (by positivity)
        linarith

theorem elem_target : ∀ n r : ℕ, 1 ≤ n →
    0 ≤ 1 / (Nat.factorial r : ℝ) - (Nat.choose (n - 1) r : ℝ) / (n : ℝ) ^ r ∧
    1 / (Nat.factorial r : ℝ) - (Nat.choose (n - 1) r : ℝ) / (n : ℝ) ^ r ≤
      (r : ℝ) * ((r : ℝ) + 1) / (2 * (n : ℝ) * (Nat.factorial r : ℝ)) := by
  intro n r hn
  obtain ⟨h1, h2⟩ := desc_bounds n hn r
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hf : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hN : (0 : ℝ) < (n : ℝ) ^ r := by positivity
  have hc : (Nat.choose (n - 1) r : ℝ) = ((n - 1).descFactorial r : ℝ) / (Nat.factorial r : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp
  rw [hc]
  constructor
  · rw [sub_nonneg, div_div, div_le_div_iff₀ (by positivity) hf]
    nlinarith
  · rw [div_div, div_sub_div _ _ hf.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have key : (0 : ℝ) ≤ (r : ℝ) * ((r : ℝ) + 1) * (n : ℝ) ^ r -
        2 * (n : ℝ) * ((n : ℝ) ^ r - ((n - 1).descFactorial r : ℝ)) := by linarith
    have key2 := mul_nonneg (mul_pos hf hf).le key
    nlinarith [key2]

theorem alt_choose_succ (Y R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), (-1 : ℤ) ^ r * ((Y + 1).choose r : ℤ) =
      (-1) ^ R * (Y.choose R : ℤ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ Y R]
    push_cast
    ring

theorem bonferroni (Y R : ℕ) :
    |(if Y = 0 then (1 : ℝ) else 0) -
        ∑ r ∈ Finset.range (R + 1), (-1 : ℝ) ^ r * (Y.choose r : ℝ)| ≤
      (Y.choose (R + 1) : ℝ) := by
  cases Y with
  | zero =>
    simp [Finset.sum_range_succ', Nat.choose_zero_succ]
  | succ y =>
    have h := congrArg (fun z : ℤ => (z : ℝ)) (alt_choose_succ y R)
    push_cast at h
    have hne : ¬ (y + 1 = 0) := by omega
    rw [if_neg hne, h, zero_sub, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _)]
    have : y.choose R ≤ (y + 1).choose (R + 1) := by
      rw [Nat.choose_succ_succ]; exact Nat.le_add_right _ _
    exact_mod_cast this

theorem succ_pow_le (m : ℕ) (hm : 0 < m) : (m + 1) ^ m ≤ 3 * m ^ m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (1 + 1 / (m : ℝ)) ≤ Real.exp (1 / (m : ℝ)) := by
    have := Real.add_one_le_exp (1 / (m : ℝ)); linarith
  have h2 : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp (1 / (m : ℝ)) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  have h3 : Real.exp (1 / (m : ℝ)) ^ m = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h4 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h5 : ((m : ℝ) + 1) ^ m = (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m := by
    rw [← mul_pow]; congr 1; field_simp
  have h6 : ((m : ℝ) + 1) ^ m ≤ 3 * (m : ℝ) ^ m := by
    rw [h5]
    exact mul_le_mul_of_nonneg_right (by rw [h3] at h2; linarith) (by positivity)
  exact_mod_cast h6

theorem succ_pow_le_three_pow_factorial (r : ℕ) : (r + 1) ^ r ≤ 3 ^ r * r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := succ_pow_le (r + 1) (Nat.succ_pos r)
    calc (r + 1 + 1) ^ (r + 1) ≤ 3 * (r + 1) ^ (r + 1) := h
      _ = 3 * ((r + 1) * (r + 1) ^ r) := by rw [pow_succ]; ring
      _ ≤ 3 * ((r + 1) * (3 ^ r * r.factorial)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = 3 ^ (r + 1) * (r + 1).factorial := by rw [Nat.factorial_succ]; ring

theorem card_superset_le (S A : Finset ℕ) (r : ℕ) :
    ((Finset.powersetCard r S).filter (fun T => A ⊆ T)).card * r.factorial * S.card ^ A.card ≤
      r ^ A.card * S.card ^ r := by
  by_cases hA : A.card ≤ r
  · have hinj : ((Finset.powersetCard r S).filter (fun T => A ⊆ T)).card ≤
        (Finset.powersetCard (r - A.card) S).card := by
      refine Finset.card_le_card_of_injOn (fun T => T \ A) ?_ ?_
      · intro T hT
        have hT' : T ∈ (Finset.powersetCard r S).filter (fun T => A ⊆ T) := hT
        obtain ⟨hTp, hAT⟩ := Finset.mem_filter.mp hT'
        obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hTp
        show T \ A ∈ Finset.powersetCard (r - A.card) S
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans hTS, ?_⟩
        rw [Finset.card_sdiff_of_subset hAT, hTc]
      · intro T hT T' hT' heq
        have h1 : T ∈ (Finset.powersetCard r S).filter (fun T => A ⊆ T) := hT
        have h2 : T' ∈ (Finset.powersetCard r S).filter (fun T => A ⊆ T) := hT'
        have hAT := (Finset.mem_filter.mp h1).2
        have hAT' := (Finset.mem_filter.mp h2).2
        have heq' : T \ A = T' \ A := heq
        rw [← Finset.sdiff_union_of_subset hAT, ← Finset.sdiff_union_of_subset hAT', heq']
    rw [Finset.card_powersetCard] at hinj
    have hfac : r.factorial ≤ r ^ A.card * (r - A.card).factorial := by
      calc r.factorial = (r - A.card).factorial * r.descFactorial A.card :=
            (Nat.factorial_mul_descFactorial hA).symm
        _ ≤ (r - A.card).factorial * r ^ A.card :=
            Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow r A.card)
        _ = r ^ A.card * (r - A.card).factorial := Nat.mul_comm _ _
    have hch : (r - A.card).factorial * S.card.choose (r - A.card) ≤ S.card ^ (r - A.card) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
    calc ((Finset.powersetCard r S).filter (fun T => A ⊆ T)).card * r.factorial * S.card ^ A.card
        ≤ S.card.choose (r - A.card) * (r ^ A.card * (r - A.card).factorial) * S.card ^ A.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hinj hfac)
      _ = r ^ A.card * ((r - A.card).factorial * S.card.choose (r - A.card)) * S.card ^ A.card := by
          ring
      _ ≤ r ^ A.card * S.card ^ (r - A.card) * S.card ^ A.card :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hch)
      _ = r ^ A.card * S.card ^ r := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hA]
  · have hempty : (Finset.powersetCard r S).filter (fun T => A ⊆ T) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT hAT
      have := Finset.card_le_card hAT
      rw [(Finset.mem_powersetCard.mp hT).2] at this
      exact hA this
    rw [hempty]
    simp

def goodT (n h : ℕ) (T : Finset ℕ) : Prop :=
  (∀ t ∈ T, h ≤ t) ∧ (∀ t ∈ T, t + h ≤ n) ∧
    (∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → t + h ≤ t' ∨ t' + h ≤ t)

instance (n h : ℕ) : DecidablePred (goodT n h) := fun T => by
  unfold goodT
  infer_instance

theorem edge_card_le (n h : ℕ) :
    ((Finset.range n).filter (fun a => a < h ∨ n < a + h)).card ≤ 2 * h := by
  have hsub : (Finset.range n).filter (fun a => a < h ∨ n < a + h) ⊆
      Finset.range h ∪ Finset.Icc (n + 1 - h) n := by
    intro a ha
    obtain ⟨han, hcase⟩ := Finset.mem_filter.mp ha
    have han' := Finset.mem_range.mp han
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  calc ((Finset.range n).filter (fun a => a < h ∨ n < a + h)).card
      ≤ (Finset.range h ∪ Finset.Icc (n + 1 - h) n).card := Finset.card_le_card hsub
    _ ≤ (Finset.range h).card + (Finset.Icc (n + 1 - h) n).card := Finset.card_union_le _ _
    _ ≤ 2 * h := by
        rw [Finset.card_range, Nat.card_Icc]; omega

theorem close_card_le (n h : ℕ) :
    ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h)).card ≤ n * h := by
  have hinj : ((Finset.range n ×ˢ Finset.range n).filter
      (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h)).card ≤
      (Finset.range n ×ˢ Finset.range h).card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => (p.1, p.2 - p.1)) ?_ ?_
    · intro p hp
      have hp' : p ∈ (Finset.range n ×ˢ Finset.range n).filter
          (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h) := hp
      obtain ⟨hpm, hp1, hp2⟩ := Finset.mem_filter.mp hp'
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpm
      show (p.1, p.2 - p.1) ∈ Finset.range n ×ˢ Finset.range h
      rw [Finset.mem_product]
      exact ⟨ha, Finset.mem_range.mpr (by omega)⟩
    · intro p hp q hq heq
      have hp' : p ∈ (Finset.range n ×ˢ Finset.range n).filter
          (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h) := hp
      have hq' : q ∈ (Finset.range n ×ˢ Finset.range n).filter
          (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h) := hq
      obtain ⟨-, hp1, -⟩ := Finset.mem_filter.mp hp'
      obtain ⟨-, hq1, -⟩ := Finset.mem_filter.mp hq'
      have heq' : (p.1, p.2 - p.1) = (q.1, q.2 - q.1) := heq
      have e1 : p.1 = q.1 := (Prod.mk.inj heq').1
      have e2 : p.2 - p.1 = q.2 - q.1 := (Prod.mk.inj heq').2
      exact Prod.ext e1 (by omega)
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at hinj
  exact hinj

theorem bad_card_le (n h r : ℕ) :
    ((Finset.powersetCard r (Finset.Ico 1 n)).filter (fun T => ¬ goodT n h T)).card *
      r.factorial * n ≤ h * r * (r + 2) * n ^ r := by
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    simp
  have hsub : (Finset.powersetCard r (Finset.Ico 1 n)).filter (fun T => ¬ goodT n h T) ⊆
      (((Finset.range n).filter (fun a => a < h ∨ n < a + h)).biUnion
        (fun a => (Finset.powersetCard r (Finset.range n)).filter (fun T => {a} ⊆ T))) ∪
      (((Finset.range n ×ˢ Finset.range n).filter
        (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h)).biUnion
        (fun p => (Finset.powersetCard r (Finset.range n)).filter
          (fun T => ({p.1, p.2} : Finset ℕ) ⊆ T))) := by
    intro T hT
    obtain ⟨hTp, hbad⟩ := Finset.mem_filter.mp hT
    obtain ⟨hTS, hTc⟩ := Finset.mem_powersetCard.mp hTp
    have hTU : T ∈ Finset.powersetCard r (Finset.range n) := by
      refine Finset.mem_powersetCard.mpr ⟨?_, hTc⟩
      intro t ht
      have := Finset.mem_Ico.mp (hTS ht)
      exact Finset.mem_range.mpr this.2
    have hlt : ∀ t ∈ T, t < n := fun t ht => (Finset.mem_Ico.mp (hTS ht)).2
    rw [Finset.mem_union]
    by_cases hedge : ∃ t ∈ T, t < h ∨ n < t + h
    · left
      obtain ⟨t, ht, hc⟩ := hedge
      refine Finset.mem_biUnion.mpr ⟨t, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt t ht), hc⟩
      · exact Finset.mem_filter.mpr ⟨hTU, Finset.singleton_subset_iff.mpr ht⟩
    · right
      have hpair : ∃ t ∈ T, ∃ t' ∈ T, t < t' ∧ t' < t + h := by
        by_contra hno
        apply hbad
        refine ⟨?_, ?_, ?_⟩
        · intro t ht
          by_contra hc
          exact hedge ⟨t, ht, Or.inl (by omega)⟩
        · intro t ht
          by_contra hc
          exact hedge ⟨t, ht, Or.inr (by omega)⟩
        · intro t ht t' ht' hne
          by_contra hc
          rcases Nat.lt_or_gt_of_ne hne with hl | hl
          · exact hno ⟨t, ht, t', ht', hl, by omega⟩
          · exact hno ⟨t', ht', t, ht, hl, by omega⟩
      obtain ⟨t, ht, t', ht', h1, h2⟩ := hpair
      refine Finset.mem_biUnion.mpr ⟨(t, t'), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (hlt t ht), Finset.mem_range.mpr (hlt t' ht')⟩, h1, h2⟩
      · refine Finset.mem_filter.mpr ⟨hTU, ?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with hx1 | hx1
        · rw [hx1]; exact ht
        · rw [Finset.mem_singleton.mp hx1]; exact ht'
  have hE : (∑ a ∈ (Finset.range n).filter (fun a => a < h ∨ n < a + h),
      ((Finset.powersetCard r (Finset.range n)).filter (fun T => {a} ⊆ T)).card) *
      r.factorial * n ≤ 2 * h * (r * n ^ r) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    calc ∑ a ∈ (Finset.range n).filter (fun a => a < h ∨ n < a + h),
          ((Finset.powersetCard r (Finset.range n)).filter (fun T => {a} ⊆ T)).card *
            r.factorial * n
        ≤ ∑ _a ∈ (Finset.range n).filter (fun a => a < h ∨ n < a + h), r * n ^ r := by
          refine Finset.sum_le_sum fun a _ => ?_
          have := card_superset_le (Finset.range n) {a} r
          rw [Finset.card_singleton, Finset.card_range, pow_one, pow_one] at this
          exact this
      _ = ((Finset.range n).filter (fun a => a < h ∨ n < a + h)).card * (r * n ^ r) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * h * (r * n ^ r) := Nat.mul_le_mul_right _ (edge_card_le n h)
  have hC : (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
        (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h),
      ((Finset.powersetCard r (Finset.range n)).filter
        (fun T => ({p.1, p.2} : Finset ℕ) ⊆ T)).card) * r.factorial * n ^ 2 ≤
      n * h * (r ^ 2 * n ^ r) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    calc ∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
            (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h),
          ((Finset.powersetCard r (Finset.range n)).filter
            (fun T => ({p.1, p.2} : Finset ℕ) ⊆ T)).card * r.factorial * n ^ 2
        ≤ ∑ _p ∈ (Finset.range n ×ˢ Finset.range n).filter
            (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h), r ^ 2 * n ^ r := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlt := (Finset.mem_filter.mp hp).2.1
          have := card_superset_le (Finset.range n) {p.1, p.2} r
          rw [Finset.card_pair (Nat.ne_of_lt hlt), Finset.card_range] at this
          exact this
      _ = ((Finset.range n ×ˢ Finset.range n).filter
            (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h)).card * (r ^ 2 * n ^ r) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * h * (r ^ 2 * n ^ r) := Nat.mul_le_mul_right _ (close_card_le n h)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcard2 := hcard.trans (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
  refine Nat.le_of_mul_le_mul_right ?_ hnpos
  calc ((Finset.powersetCard r (Finset.Ico 1 n)).filter (fun T => ¬ goodT n h T)).card *
        r.factorial * n * n
      ≤ ((∑ a ∈ (Finset.range n).filter (fun a => a < h ∨ n < a + h),
          ((Finset.powersetCard r (Finset.range n)).filter (fun T => {a} ⊆ T)).card) +
        (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
          (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h),
          ((Finset.powersetCard r (Finset.range n)).filter
            (fun T => ({p.1, p.2} : Finset ℕ) ⊆ T)).card)) * r.factorial * n * n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard2))
    _ = (∑ a ∈ (Finset.range n).filter (fun a => a < h ∨ n < a + h),
          ((Finset.powersetCard r (Finset.range n)).filter (fun T => {a} ⊆ T)).card) *
          r.factorial * n * n +
        (∑ p ∈ (Finset.range n ×ˢ Finset.range n).filter
          (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 < p.1 + h),
          ((Finset.powersetCard r (Finset.range n)).filter
            (fun T => ({p.1, p.2} : Finset ℕ) ⊆ T)).card) * r.factorial * n ^ 2 := by ring
    _ ≤ 2 * h * (r * n ^ r) * n + n * h * (r ^ 2 * n ^ r) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hE) hC
    _ = h * r * (r + 2) * n ^ r * n := by ring

end LevProof
