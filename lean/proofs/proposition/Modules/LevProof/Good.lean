import Mathlib
import LevProof.Pair

open scoped BigOperators

namespace LevProof

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {n : ℕ}

def psum (σ : Fin n ≃ G) (t : ℕ) : G :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), σ i

theorem psum_swap_same (σ : Fin n ≃ G) (p q : Fin n) (t : ℕ) (h : p.val < t ↔ q.val < t) :
    psum ((Equiv.swap p q).trans σ) t = psum σ t := by
  unfold psum
  refine Finset.sum_equiv (Equiv.swap p q) ?_ ?_
  · intro i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]; exact h
    · rw [h2]; exact h.symm
    · rfl
  · intro i _
    simp

theorem psum_swap_cross (σ : Fin n ≃ G) (p q : Fin n) (t : ℕ) (hp : p.val < t)
    (hq : ¬ q.val < t) :
    psum ((Equiv.swap p q).trans σ) t + σ p = psum σ t + σ q := by
  unfold psum
  have hpm : p ∈ Finset.univ.filter (fun i : Fin n => i.val < t) := by simp [hp]
  rw [← Finset.add_sum_erase _ (fun i => ((Equiv.swap p q).trans σ) i) hpm,
    ← Finset.add_sum_erase _ (fun i => σ i) hpm]
  have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.val < t)).erase p,
      ((Equiv.swap p q).trans σ) i =
      ∑ i ∈ (Finset.univ.filter (fun i : Fin n => i.val < t)).erase p, σ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hip : i ≠ p := Finset.ne_of_mem_erase hi
    have hit : i.val < t := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
    have hiq : i ≠ q := fun h => hq (h ▸ hit)
    simp [Equiv.swap_apply_of_ne_of_ne hip hiq]
  rw [hrest]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left]
  abel

theorem indicator_fourier (x g : G) :
    (if x = g then (1 : ℂ) else 0) =
      (Fintype.card G : ℂ)⁻¹ * ∑ ψ : AddChar G ℂ, ψ (x - g) := by
  have hN : (Fintype.card G : ℂ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this.ne'
  rw [AddChar.sum_apply_eq_ite]
  by_cases h : x = g
  · simp [h, hN]
  · have h' : x - g ≠ 0 := sub_ne_zero.mpr h
    simp [h, h']

theorem nontrivial_coeff_bound (g : G) (T : Finset ℕ) (h : ℕ)
    (hlo : ∀ t ∈ T, h ≤ t) (hhi : ∀ t ∈ T, t + h ≤ n)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → t + h ≤ t' ∨ t' + h ≤ t)
    (hn : 8 * h ≤ n) (Ψ : T → AddChar G ℂ) (t0 : T) (hΨ : Ψ t0 ≠ 1) :
    ‖∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - g)‖ ≤
      (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) := by
  have ht0lo := hlo t0.val t0.2
  have ht0hi := hhi t0.val t0.2
  let p : Fin h → Fin n := fun k => ⟨t0.val - 1 - k.val, by have := k.isLt; omega⟩
  let q : Fin h → Fin n := fun k => ⟨t0.val + k.val, by have := k.isLt; omega⟩
  have hpv : ∀ k : Fin h, (p k).val = t0.val - 1 - k.val := fun k => rfl
  have hqv : ∀ k : Fin h, (q k).val = t0.val + k.val := fun k => rfl
  have key := twisted_sum_bound (P := Fin n) (G := G) (Ψ t0) hΨ p q (Finset.univ : Finset (Fin h))
    (by
      intro i _ j _ heq
      have := congrArg Fin.val heq
      rw [hpv, hqv] at this
      have := i.isLt
      omega)
    (by
      intro i _ j _ hij heq
      have := congrArg Fin.val heq
      rw [hpv, hpv] at this
      have := i.isLt
      have := j.isLt
      exact hij (Fin.ext (by omega)))
    (by
      intro i _ j _ hij heq
      have := congrArg Fin.val heq
      rw [hqv, hqv] at this
      exact hij (Fin.ext (by omega)))
    (by simpa using hn)
    (fun σ => ∏ t : T, Ψ t (psum σ t.val - g))
    (by
      intro σ
      rw [norm_prod]
      refine le_of_eq (Finset.prod_eq_one fun t _ => ?_)
      exact AddChar.norm_apply _ _)
    (by
      intro k _ σ
      have hk := k.isLt
      rw [← Finset.mul_prod_erase Finset.univ
          (fun t : T => Ψ t (psum ((Equiv.swap (p k) (q k)).trans σ) t.val - g))
          (Finset.mem_univ t0),
        ← Finset.mul_prod_erase Finset.univ (fun t : T => Ψ t (psum σ t.val - g))
          (Finset.mem_univ t0)]
      have hrest : ∏ t ∈ (Finset.univ : Finset T).erase t0,
            Ψ t (psum ((Equiv.swap (p k) (q k)).trans σ) t.val - g) =
          ∏ t ∈ (Finset.univ : Finset T).erase t0, Ψ t (psum σ t.val - g) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        have htne : t.val ≠ t0.val := fun hh => (Finset.ne_of_mem_erase ht) (Subtype.ext hh)
        have hs := hsep t.val t.2 t0.val t0.2 htne
        rw [psum_swap_same σ (p k) (q k) t.val (by rw [hpv, hqv]; omega)]
      have hcross := psum_swap_cross σ (p k) (q k) t0.val (by rw [hpv]; omega)
        (by rw [hqv]; omega)
      have hmain : Ψ t0 (psum ((Equiv.swap (p k) (q k)).trans σ) t0.val - g) * Ψ t0 (σ (p k)) =
          Ψ t0 (psum σ t0.val - g) * Ψ t0 (σ (q k)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        calc psum ((Equiv.swap (p k) (q k)).trans σ) t0.val - g + σ (p k)
            = psum ((Equiv.swap (p k) (q k)).trans σ) t0.val + σ (p k) - g := by abel
          _ = psum σ t0.val + σ (q k) - g := by rw [hcross]
          _ = psum σ t0.val - g + σ (q k) := by abel
      rw [hrest]
      linear_combination
        (∏ t ∈ (Finset.univ : Finset T).erase t0, Ψ t (psum σ t.val - g)) * hmain)
  simpa using key


theorem hit_card_fourier (g : G) (T : Finset ℕ) :
    ((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = g).card : ℂ) =
      ((Fintype.card G : ℂ)⁻¹) ^ T.card *
        ∑ Ψ : T → AddChar G ℂ, ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - g) := by
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : (if ∀ t ∈ T, psum σ t = g then (1 : ℂ) else 0) =
      ∏ t ∈ T, (if psum σ t = g then (1 : ℂ) else 0) := by
    rw [Finset.prod_ite_zero]
    simp
  rw [h1]
  simp_rw [indicator_fourier]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [← Finset.prod_coe_sort T (fun t => ∑ ψ : AddChar G ℂ, ψ (psum σ t - g))]
  rw [Finset.prod_univ_sum (fun _ : T => (Finset.univ : Finset (AddChar G ℂ)))
    (fun (t : T) ψ => ψ (psum σ t.val - g))]
  rw [Fintype.piFinset_univ]

theorem good_tuple_estimate (g : G) (T : Finset ℕ) (h : ℕ)
    (hlo : ∀ t ∈ T, h ≤ t) (hhi : ∀ t ∈ T, t + h ≤ n)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → t + h ≤ t' ∨ t' + h ≤ t)
    (hn : 8 * h ≤ n) :
    |((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = g).card : ℝ) -
        (Fintype.card (Fin n ≃ G) : ℝ) / (Fintype.card G : ℝ) ^ T.card| ≤
      (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hNne : (Fintype.card G : ℂ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this.ne'
  have hc := hit_card_fourier (n := n) g T
  have hone : ∑ σ : Fin n ≃ G, ∏ t : T, (1 : T → AddChar G ℂ) t (psum σ t.val - g) =
      (Fintype.card (Fin n ≃ G) : ℂ) := by
    simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : T → AddChar G ℂ)), hone] at hc
  have hZ : ‖∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
      ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - g)‖ ≤
      (Fintype.card G : ℝ) ^ T.card * ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ)) := by
    have hcardle : (((Finset.univ : Finset (T → AddChar G ℂ)).erase 1).card : ℝ) ≤
        (Fintype.card G : ℝ) ^ T.card := by
      have h1 : ((Finset.univ : Finset (T → AddChar G ℂ)).erase 1).card ≤
          Fintype.card (T → AddChar G ℂ) := by
        rw [← Finset.card_univ]
        exact Finset.card_le_card (Finset.erase_subset _ _)
      have h2 : Fintype.card (T → AddChar G ℂ) = Fintype.card G ^ T.card := by
        rw [Fintype.card_fun, AddChar.card_eq, Fintype.card_coe]
      rw [h2] at h1
      exact_mod_cast h1
    calc ‖∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
          ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - g)‖
        ≤ ∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
          ‖∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - g)‖ := norm_sum_le _ _
      _ ≤ ∑ _Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
          ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ)) := by
          refine Finset.sum_le_sum fun Ψ hΨ => ?_
          obtain ⟨t0, ht0⟩ := Function.ne_iff.mp (Finset.ne_of_mem_erase hΨ)
          exact nontrivial_coeff_bound g T h hlo hhi hsep hn Ψ t0 ht0
      _ = (((Finset.univ : Finset (T → AddChar G ℂ)).erase 1).card : ℝ) *
          ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card G : ℝ) ^ T.card * ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardle (by positivity)
  have hdiff : (((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = g).card : ℝ) -
        (Fintype.card (Fin n ≃ G) : ℝ) / (Fintype.card G : ℝ) ^ T.card : ℝ) =
      ‖((Fintype.card G : ℂ)⁻¹) ^ T.card *
        ∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
          ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - g)‖ ∨
      |((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = g).card : ℝ) -
        (Fintype.card (Fin n ≃ G) : ℝ) / (Fintype.card G : ℝ) ^ T.card| =
      ‖((Fintype.card G : ℂ)⁻¹) ^ T.card *
        ∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
          ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - g)‖ := by
    right
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    push_cast
    rw [hc, div_eq_mul_inv, ← inv_pow]
    ring
  rcases hdiff with hd | hd
  · rw [hd, abs_of_nonneg (norm_nonneg _)]
    rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    calc ((Fintype.card G : ℝ)⁻¹) ^ T.card * ‖∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
            ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - g)‖
        ≤ ((Fintype.card G : ℝ)⁻¹) ^ T.card *
          ((Fintype.card G : ℝ) ^ T.card * ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ))) :=
          mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]
  · rw [hd, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    calc ((Fintype.card G : ℝ)⁻¹) ^ T.card * ‖∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
            ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - g)‖
        ≤ ((Fintype.card G : ℝ)⁻¹) ^ T.card *
          ((Fintype.card G : ℝ) ^ T.card * ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ))) :=
          mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]

end LevProof
