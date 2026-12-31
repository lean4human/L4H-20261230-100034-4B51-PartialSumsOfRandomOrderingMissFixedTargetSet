import Mathlib
import LevProof.Bad

open scoped BigOperators

namespace LevProof

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {n : ℕ}

theorem coeff_bound_f (f : ℕ → G) (T : Finset ℕ) (h : ℕ)
    (hlo : ∀ t ∈ T, h ≤ t) (hhi : ∀ t ∈ T, t + h ≤ n)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → t + h ≤ t' ∨ t' + h ≤ t)
    (hn : 8 * h ≤ n) (Ψ : T → AddChar G ℂ) (t0 : T) (hΨ : Ψ t0 ≠ 1) :
    ‖∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - f t.val)‖ ≤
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
    (fun σ => ∏ t : T, Ψ t (psum σ t.val - f t.val))
    (by
      intro σ
      rw [norm_prod]
      refine le_of_eq (Finset.prod_eq_one fun t _ => ?_)
      exact AddChar.norm_apply _ _)
    (by
      intro k _ σ
      have hk := k.isLt
      rw [← Finset.mul_prod_erase Finset.univ
          (fun t : T => Ψ t (psum ((Equiv.swap (p k) (q k)).trans σ) t.val - f t.val))
          (Finset.mem_univ t0),
        ← Finset.mul_prod_erase Finset.univ (fun t : T => Ψ t (psum σ t.val - f t.val))
          (Finset.mem_univ t0)]
      have hrest : ∏ t ∈ (Finset.univ : Finset T).erase t0,
            Ψ t (psum ((Equiv.swap (p k) (q k)).trans σ) t.val - f t.val) =
          ∏ t ∈ (Finset.univ : Finset T).erase t0, Ψ t (psum σ t.val - f t.val) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        have htne : t.val ≠ t0.val := fun hh => (Finset.ne_of_mem_erase ht) (Subtype.ext hh)
        have hs := hsep t.val t.2 t0.val t0.2 htne
        rw [psum_swap_same σ (p k) (q k) t.val (by rw [hpv, hqv]; omega)]
      have hcross := psum_swap_cross σ (p k) (q k) t0.val (by rw [hpv]; omega)
        (by rw [hqv]; omega)
      have hmain : Ψ t0 (psum ((Equiv.swap (p k) (q k)).trans σ) t0.val - f t0.val) * Ψ t0 (σ (p k)) =
          Ψ t0 (psum σ t0.val - f t0.val) * Ψ t0 (σ (q k)) := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        calc psum ((Equiv.swap (p k) (q k)).trans σ) t0.val - f t0.val + σ (p k)
            = psum ((Equiv.swap (p k) (q k)).trans σ) t0.val + σ (p k) - f t0.val := by abel
          _ = psum σ t0.val + σ (q k) - f t0.val := by rw [hcross]
          _ = psum σ t0.val - f t0.val + σ (q k) := by abel
      rw [hrest]
      linear_combination
        (∏ t ∈ (Finset.univ : Finset T).erase t0, Ψ t (psum σ t.val - f t.val)) * hmain)
  simpa using key

theorem hitf_fourier (f : ℕ → G) (T : Finset ℕ) :
    ((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t).card : ℂ) =
      ((Fintype.card G : ℂ)⁻¹) ^ T.card *
        ∑ Ψ : T → AddChar G ℂ, ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - f t.val) := by
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : (if ∀ t ∈ T, psum σ t = f t then (1 : ℂ) else 0) =
      ∏ t ∈ T, (if psum σ t = f t then (1 : ℂ) else 0) := by
    rw [Finset.prod_ite_zero]
    simp
  rw [h1]
  simp_rw [indicator_fourier]
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [← Finset.prod_coe_sort T (fun t => ∑ ψ : AddChar G ℂ, ψ (psum σ t - f t))]
  rw [Finset.prod_univ_sum (fun _ : T => (Finset.univ : Finset (AddChar G ℂ)))
    (fun (t : T) ψ => ψ (psum σ t.val - f t.val))]
  rw [Fintype.piFinset_univ]

theorem good_estimate_f (f : ℕ → G) (T : Finset ℕ) (h : ℕ)
    (hlo : ∀ t ∈ T, h ≤ t) (hhi : ∀ t ∈ T, t + h ≤ n)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t ≠ t' → t + h ≤ t' ∨ t' + h ≤ t)
    (hn : 8 * h ≤ n) :
    |((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t).card : ℝ) -
        (Fintype.card (Fin n ≃ G) : ℝ) / (Fintype.card G : ℝ) ^ T.card| ≤
      (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hNne : (Fintype.card G : ℂ) ≠ 0 := by
    have : 0 < Fintype.card G := Fintype.card_pos
    exact_mod_cast this.ne'
  have hc := hitf_fourier (n := n) f T
  have hone : ∑ σ : Fin n ≃ G, ∏ t : T, (1 : T → AddChar G ℂ) t (psum σ t.val - f t.val) =
      (Fintype.card (Fin n ≃ G) : ℂ) := by
    simp
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : T → AddChar G ℂ)), hone] at hc
  have hZ : ‖∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
      ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - f t.val)‖ ≤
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
          ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - f t.val)‖
        ≤ ∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
          ‖∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - f t.val)‖ := norm_sum_le _ _
      _ ≤ ∑ _Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
          ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ)) := by
          refine Finset.sum_le_sum fun Ψ hΨ => ?_
          obtain ⟨t0, ht0⟩ := Function.ne_iff.mp (Finset.ne_of_mem_erase hΨ)
          exact coeff_bound_f f T h hlo hhi hsep hn Ψ t0 ht0
      _ = (((Finset.univ : Finset (T → AddChar G ℂ)).erase 1).card : ℝ) *
          ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Fintype.card G : ℝ) ^ T.card * ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardle (by positivity)
  have hdiff : (((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t).card : ℝ) -
        (Fintype.card (Fin n ≃ G) : ℝ) / (Fintype.card G : ℝ) ^ T.card : ℝ) =
      ‖((Fintype.card G : ℂ)⁻¹) ^ T.card *
        ∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
          ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - f t.val)‖ ∨
      |((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t).card : ℝ) -
        (Fintype.card (Fin n ≃ G) : ℝ) / (Fintype.card G : ℝ) ^ T.card| =
      ‖((Fintype.card G : ℂ)⁻¹) ^ T.card *
        ∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
          ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - f t.val)‖ := by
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
            ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - f t.val)‖
        ≤ ((Fintype.card G : ℝ)⁻¹) ^ T.card *
          ((Fintype.card G : ℝ) ^ T.card * ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ))) :=
          mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]
  · rw [hd, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    calc ((Fintype.card G : ℝ)⁻¹) ^ T.card * ‖∑ Ψ ∈ (Finset.univ : Finset (T → AddChar G ℂ)).erase 1,
            ∑ σ : Fin n ≃ G, ∏ t : T, Ψ t (psum σ t.val - f t.val)‖
        ≤ ((Fintype.card G : ℝ)⁻¹) ^ T.card *
          ((Fintype.card G : ℝ) ^ T.card * ((3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ))) :=
          mul_le_mul_of_nonneg_left hZ (by positivity)
      _ = (3 / 4 : ℝ) ^ h * (Fintype.card (Fin n ≃ G) : ℝ) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hNpos.ne', one_pow, one_mul]

theorem any_bound_f (f : ℕ → G) (T : Finset ℕ) (hT : T ⊆ Finset.Ico 1 n) :
    (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t).card * n ^ T.card ≤
      (T.card + 1) ^ T.card * Fintype.card (Fin n ≃ G) := by
  classical
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hTe : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      have := Finset.mem_Ico.mp (hT ht)
      omega
    subst hTe
    simp
  have hTmem : ∀ t ∈ T, 1 ≤ t ∧ t < n := fun t ht => Finset.mem_Ico.mp (hT ht)
  have hnT : n ∉ T := fun h => by have := (hTmem n h).2; omega
  have h0T : 0 ∉ T := fun h => by have := (hTmem 0 h).1; omega
  set Tp : Finset ℕ := insert n T with hTp
  have hTpc : Tp.card = T.card + 1 := Finset.card_insert_of_notMem hnT
  have hTpmem : ∀ s ∈ Tp, 1 ≤ s ∧ s ≤ n := by
    intro s hs
    rcases Finset.mem_insert.mp hs with h | h
    · omega
    · have := hTmem s h; omega
  have hTpT : ∀ s ∈ Tp, s < n → s ∈ T := by
    intro s hs hlt
    rcases Finset.mem_insert.mp hs with h | h
    · omega
    · exact h
  have hcover : ∀ i : Fin n, ∃ s ∈ Tp, i ∈ blockT n T s := by
    intro i
    have hne : (Tp.filter (fun u => i.val < u)).Nonempty :=
      ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, i.isLt⟩⟩
    refine ⟨(Tp.filter (fun u => i.val < u)).min' hne, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).1
    · have hmin := Finset.min'_mem _ hne
      have hlt := (Finset.mem_filter.mp hmin).2
      have hsTp := (Finset.mem_filter.mp hmin).1
      simp only [blockT, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hlt⟩
      by_contra hcon
      have hgt : i.val < prevT T ((Tp.filter (fun u => i.val < u)).min' hne) := not_le.mp hcon
      have hpl := prevT_lt T ((Tp.filter (fun u => i.val < u)).min' hne) (by omega)
      rcases prevT_mem T ((Tp.filter (fun u => i.val < u)).min' hne) (by omega) with h | h
      · omega
      · have hmem : prevT T ((Tp.filter (fun u => i.val < u)).min' hne) ∈
            Tp.filter (fun u => i.val < u) :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem h, hgt⟩
        have := Finset.min'_le _ _ hmem
        omega
  obtain ⟨sm, hsm, hmax⟩ := Finset.exists_max_image Tp (fun s => (blockT n T s).card)
    ⟨n, Finset.mem_insert_self _ _⟩
  have hbig : n ≤ (T.card + 1) * (blockT n T sm).card := by
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ Tp.biUnion (blockT n T) := by
      intro i _
      obtain ⟨s, hs, his⟩ := hcover i
      exact Finset.mem_biUnion.mpr ⟨s, hs, his⟩
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ, Fintype.card_fin] at h2
    calc n ≤ (Tp.biUnion (blockT n T)).card := h2
      _ ≤ ∑ s ∈ Tp, (blockT n T s).card := Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Tp, (blockT n T sm).card := Finset.sum_le_sum hmax
      _ = (T.card + 1) * (blockT n T sm).card := by
          rw [Finset.sum_const, smul_eq_mul, hTpc]
  have hnonempty : ∀ s ∈ Tp, (blockT n T s).Nonempty := by
    intro s hs
    have h1 := hTpmem s hs
    have hpl := prevT_lt T s (by omega)
    refine ⟨⟨prevT T s, by omega⟩, ?_⟩
    simp only [blockT, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_refl _, hpl⟩
  have hdisj : ∀ s ∈ Tp, ∀ s' ∈ Tp, s ≠ s' → Disjoint (blockT n T s) (blockT n T s') := by
    have haux : ∀ s ∈ Tp, ∀ s' ∈ Tp, s < s' → Disjoint (blockT n T s) (blockT n T s') := by
      intro s hs s' hs' hlt
      have h1 := hTpmem s' hs'
      have hsT : s ∈ T := hTpT s hs (by omega)
      have hle := le_prevT T s' s (Finset.mem_insert_of_mem hsT) hlt
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [blockT, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      omega
    intro s hs s' hs' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact haux s hs s' hs' h
    · exact (haux s' hs' s hs h).symm
  let u : ℕ → G := fun s =>
    (if s ∈ T then f s else ∑ x : G, x) - (if prevT T s ∈ T then f (prevT T s) else 0)
  have hsub : (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t) ⊆
      (Finset.univ.filter fun σ : Fin n ≃ G =>
        ∀ s ∈ Tp.erase sm, ∑ a ∈ blockT n T s, σ a = u s) := by
    intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro s hs
    have hsTp := Finset.mem_of_mem_erase hs
    have h1 := hTpmem s hsTp
    have hpl := prevT_lt T s (by omega)
    have hsplit := psum_split σ (prevT T s) s hpl.le
    have hA : psum σ s = if s ∈ T then f s else ∑ x : G, x := by
      by_cases hsT : s ∈ T
      · rw [if_pos hsT]; exact hσ' s hsT
      · rw [if_neg hsT]
        have hsn : s = n := by
          by_contra hne
          exact hsT (hTpT s hsTp (by omega))
        rw [hsn]; exact psum_full σ
    have hB : psum σ (prevT T s) = if prevT T s ∈ T then f (prevT T s) else 0 := by
      by_cases hpT : prevT T s ∈ T
      · rw [if_pos hpT]; exact hσ' _ hpT
      · rw [if_neg hpT]
        rcases prevT_mem T s (by omega) with h | h
        · rw [h]; exact psum_zero σ
        · exact absurd h hpT
    simp only [u, blockT]
    rw [← hA, ← hB, hsplit]
    abel
  have hpeel := block_peel_bound (P := Fin n) (G := G) (blockT n T) (blockT n T sm) u
    (Tp.erase sm)
    (fun s hs => hnonempty s (Finset.mem_of_mem_erase hs))
    (fun s hs => hdisj s (Finset.mem_of_mem_erase hs) sm hsm (Finset.ne_of_mem_erase hs))
    (fun s hs s' hs' hne =>
      hdisj s (Finset.mem_of_mem_erase hs) s' (Finset.mem_of_mem_erase hs') hne)
  have hIc : (Tp.erase sm).card = T.card := by
    rw [Finset.card_erase_of_mem hsm, hTpc]
    rfl
  rw [hIc] at hpeel
  have hcardle := Finset.card_le_card hsub
  calc (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t).card * n ^ T.card
      ≤ (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t).card *
        ((T.card + 1) * ((blockT n T sm).card + 1)) ^ T.card := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
        calc n ≤ (T.card + 1) * (blockT n T sm).card := hbig
          _ ≤ (T.card + 1) * ((blockT n T sm).card + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = (T.card + 1) ^ T.card *
        ((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = f t).card *
          ((blockT n T sm).card + 1) ^ T.card) := by
        rw [mul_pow]; ring
    _ ≤ (T.card + 1) ^ T.card *
        ((Finset.univ.filter fun σ : Fin n ≃ G =>
          ∀ s ∈ Tp.erase sm, ∑ a ∈ blockT n T s, σ a = u s).card *
          ((blockT n T sm).card + 1) ^ T.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcardle)
    _ ≤ (T.card + 1) ^ T.card * Fintype.card (Fin n ≃ G) := Nat.mul_le_mul_left _ hpeel


end LevProof
