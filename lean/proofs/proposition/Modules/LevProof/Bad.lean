import Mathlib
import LevProof.Block
import LevProof.Good

open scoped BigOperators

namespace LevProof

variable {G : Type} [Fintype G] [DecidableEq G] [AddCommGroup G] {n : ℕ}

def prevT (T : Finset ℕ) (s : ℕ) : ℕ := ((insert 0 T).filter (fun u => u < s)).sup id

theorem prevT_lt (T : Finset ℕ) (s : ℕ) (hs : 0 < s) : prevT T s < s := by
  unfold prevT
  rw [Finset.sup_lt_iff (by simpa using hs)]
  intro b hb
  exact (Finset.mem_filter.mp hb).2

theorem le_prevT (T : Finset ℕ) (s u : ℕ) (hu : u ∈ insert 0 T) (hus : u < s) :
    u ≤ prevT T s := by
  unfold prevT
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hu, hus⟩)

theorem prevT_mem (T : Finset ℕ) (s : ℕ) (hs : 0 < s) : prevT T s = 0 ∨ prevT T s ∈ T := by
  unfold prevT
  have hne : ((insert 0 T).filter (fun u => u < s)).Nonempty := ⟨0, by simp [hs]⟩
  obtain ⟨b, hb, hbe⟩ := Finset.exists_mem_eq_sup _ hne id
  rw [hbe]
  have hb' := (Finset.mem_filter.mp hb).1
  rcases Finset.mem_insert.mp hb' with h | h
  · left; exact h
  · right; exact h

def blockT (n : ℕ) (T : Finset ℕ) (s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => prevT T s ≤ i.val ∧ i.val < s)

theorem psum_split (σ : Fin n ≃ G) (a s : ℕ) (has : a ≤ s) :
    psum σ s = psum σ a +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < s), σ i := by
  unfold psum
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    omega

theorem psum_zero (σ : Fin n ≃ G) : psum σ 0 = 0 := by
  simp [psum]

theorem psum_full (σ : Fin n ≃ G) : psum σ n = ∑ x : G, x := by
  unfold psum
  rw [Finset.filter_true_of_mem (fun i _ => i.isLt)]
  exact Equiv.sum_comp σ (fun x => x)

theorem any_tuple_bound (g : G) (T : Finset ℕ) (hT : T ⊆ Finset.Ico 1 n) :
    (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = g).card * n ^ T.card ≤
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
  -- cover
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
  -- block properties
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
    (if s ∈ T then g else ∑ x : G, x) - (if prevT T s ∈ T then g else 0)
  have hsub : (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = g) ⊆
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
    have hA : psum σ s = if s ∈ T then g else ∑ x : G, x := by
      by_cases hsT : s ∈ T
      · rw [if_pos hsT]; exact hσ' s hsT
      · rw [if_neg hsT]
        have hsn : s = n := by
          by_contra hne
          exact hsT (hTpT s hsTp (by omega))
        rw [hsn]; exact psum_full σ
    have hB : psum σ (prevT T s) = if prevT T s ∈ T then g else 0 := by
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
  calc (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = g).card * n ^ T.card
      ≤ (Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = g).card *
        ((T.card + 1) * ((blockT n T sm).card + 1)) ^ T.card := by
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
        calc n ≤ (T.card + 1) * (blockT n T sm).card := hbig
          _ ≤ (T.card + 1) * ((blockT n T sm).card + 1) :=
              Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ = (T.card + 1) ^ T.card *
        ((Finset.univ.filter fun σ : Fin n ≃ G => ∀ t ∈ T, psum σ t = g).card *
          ((blockT n T sm).card + 1) ^ T.card) := by
        rw [mul_pow]; ring
    _ ≤ (T.card + 1) ^ T.card *
        ((Finset.univ.filter fun σ : Fin n ≃ G =>
          ∀ s ∈ Tp.erase sm, ∑ a ∈ blockT n T s, σ a = u s).card *
          ((blockT n T sm).card + 1) ^ T.card) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcardle)
    _ ≤ (T.card + 1) ^ T.card * Fintype.card (Fin n ≃ G) := Nat.mul_le_mul_left _ hpeel

end LevProof
