import Mathlib
import LevProof.Swap

open scoped BigOperators

namespace LevProof

variable {P G : Type} [Fintype P] [DecidableEq P] [Fintype G] [DecidableEq G]

theorem block_peel_step [AddCommGroup G] (B0 : Finset P) (R : Finset P) (u0 : G)
    (E : (P ≃ G) → Prop) [DecidablePred E]
    (hB0 : B0.Nonempty) (hdisj : Disjoint B0 R)
    (hE : ∀ f ∈ B0, ∀ q ∈ insert f R, ∀ σ : P ≃ G, E ((Equiv.swap f q).trans σ) ↔ E σ) :
    (Finset.univ.filter fun σ : P ≃ G => (∑ a ∈ B0, σ a = u0) ∧ E σ).card * (R.card + 1) ≤
      (Finset.univ.filter fun σ : P ≃ G => E σ).card := by
  classical
  obtain ⟨f, hf⟩ := hB0
  have hfR : f ∉ R := fun h => (Finset.disjoint_left.mp hdisj hf) h
  have hJc : (insert f R).card = R.card + 1 := Finset.card_insert_of_notMem hfR
  have hcount : ∀ q ∈ insert f R,
      (Finset.univ.filter fun σ : P ≃ G => (∑ a ∈ B0, σ a = u0) ∧ E σ).card =
        ∑ σ : P ≃ G, if ((∑ a ∈ B0, ((Equiv.swap f q).trans σ) a = u0) ∧
          E ((Equiv.swap f q).trans σ)) then 1 else 0 := by
    intro q _
    rw [sum_perm_comp (Equiv.swap f q)
      (fun σ : P ≃ G => if ((∑ a ∈ B0, σ a = u0) ∧ E σ) then 1 else 0), Finset.card_filter]
  have hsumq : ∀ q ∈ insert f R, ∀ σ : P ≃ G,
      ∑ a ∈ B0, ((Equiv.swap f q).trans σ) a = σ q + ∑ a ∈ B0.erase f, σ a := by
    intro q hq σ
    rw [← Finset.add_sum_erase B0 _ hf]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun a ha => ?_
      have haf : a ≠ f := Finset.ne_of_mem_erase ha
      have haB : a ∈ B0 := Finset.mem_of_mem_erase ha
      have haq : a ≠ q := by
        rcases Finset.mem_insert.mp hq with h | h
        · rw [h]; exact haf
        · exact fun h' => (Finset.disjoint_left.mp hdisj haB) (h' ▸ h)
      simp [Equiv.swap_apply_of_ne_of_ne haf haq]
  rw [← hJc]
  calc (Finset.univ.filter fun σ : P ≃ G => (∑ a ∈ B0, σ a = u0) ∧ E σ).card * (insert f R).card
      = ∑ q ∈ insert f R, (Finset.univ.filter fun σ : P ≃ G => (∑ a ∈ B0, σ a = u0) ∧ E σ).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ q ∈ insert f R, ∑ σ : P ≃ G, if ((∑ a ∈ B0, ((Equiv.swap f q).trans σ) a = u0) ∧
          E ((Equiv.swap f q).trans σ)) then 1 else 0 := Finset.sum_congr rfl hcount
    _ = ∑ σ : P ≃ G, ∑ q ∈ insert f R, if ((∑ a ∈ B0, ((Equiv.swap f q).trans σ) a = u0) ∧
          E ((Equiv.swap f q).trans σ)) then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ σ : P ≃ G, if E σ then 1 else 0 := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [← Finset.card_filter]
        by_cases hEσ : E σ
        · rw [if_pos hEσ]
          refine Finset.card_le_one.mpr ?_
          intro q hq q' hq'
          obtain ⟨hqJ, hq1, -⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqJ', hq1', -⟩ := Finset.mem_filter.mp hq'
          rw [hsumq q hqJ σ] at hq1
          rw [hsumq q' hqJ' σ] at hq1'
          have : σ q = σ q' := add_right_cancel (hq1.trans hq1'.symm)
          exact σ.injective this
        · rw [if_neg hEσ]
          refine le_of_eq (Finset.card_eq_zero.mpr ?_)
          refine Finset.filter_eq_empty_iff.mpr ?_
          intro q hq hcon
          exact hEσ ((hE f hf q hq σ).mp hcon.2)
    _ = (Finset.univ.filter fun σ : P ≃ G => E σ).card := by rw [Finset.card_filter]

theorem block_peel_bound [AddCommGroup G] {ι : Type} [DecidableEq ι]
    (B : ι → Finset P) (R : Finset P) (u : ι → G) (I : Finset ι) :
    (∀ i ∈ I, (B i).Nonempty) →
    (∀ i ∈ I, Disjoint (B i) R) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) →
    (Finset.univ.filter fun σ : P ≃ G => ∀ i ∈ I, ∑ a ∈ B i, σ a = u i).card *
      (R.card + 1) ^ I.card ≤ Fintype.card (P ≃ G) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro _ _ _
    simp
  | insert i0 I hi0 ih =>
    intro hne hR hdis
    have hmem : ∀ i ∈ I, i ∈ insert i0 I := fun i hi => Finset.mem_insert_of_mem hi
    have h0 : i0 ∈ insert i0 I := Finset.mem_insert_self _ _
    have hnei : ∀ i ∈ I, i ≠ i0 := fun i hi h => hi0 (h ▸ hi)
    have ihb := ih (fun i hi => hne i (hmem i hi)) (fun i hi => hR i (hmem i hi))
      (fun i hi j hj => hdis i (hmem i hi) j (hmem j hj))
    have hfilter : (Finset.univ.filter fun σ : P ≃ G => ∀ i ∈ insert i0 I, ∑ a ∈ B i, σ a = u i) =
        (Finset.univ.filter fun σ : P ≃ G =>
          (∑ a ∈ B i0, σ a = u i0) ∧ ∀ i ∈ I, ∑ a ∈ B i, σ a = u i) := by
      refine Finset.filter_congr fun σ _ => ?_
      rw [Finset.forall_mem_insert]
    have hstep := block_peel_step (B i0) R (u i0)
      (fun σ : P ≃ G => ∀ i ∈ I, ∑ a ∈ B i, σ a = u i) (hne i0 h0) (hR i0 h0)
      (by
        intro f hf q hq σ
        have hkey : ∀ i ∈ I, ∑ a ∈ B i, ((Equiv.swap f q).trans σ) a = ∑ a ∈ B i, σ a := by
          intro i hi
          refine Finset.sum_congr rfl fun a ha => ?_
          have haf : a ≠ f := fun h =>
            (Finset.disjoint_left.mp (hdis i (hmem i hi) i0 h0 (hnei i hi)) ha) (h ▸ hf)
          have haq : a ≠ q := by
            rcases Finset.mem_insert.mp hq with h | h
            · rw [h]; exact haf
            · exact fun h' => (Finset.disjoint_left.mp (hR i (hmem i hi)) ha) (h' ▸ h)
          simp [Equiv.swap_apply_of_ne_of_ne haf haq]
        constructor
        · intro h i hi
          rw [← hkey i hi]; exact h i hi
        · intro h i hi
          rw [hkey i hi]; exact h i hi)
    rw [hfilter, Finset.card_insert_of_notMem hi0, pow_succ]
    calc (Finset.univ.filter fun σ : P ≃ G =>
            (∑ a ∈ B i0, σ a = u i0) ∧ ∀ i ∈ I, ∑ a ∈ B i, σ a = u i).card *
          ((R.card + 1) ^ I.card * (R.card + 1))
        = (Finset.univ.filter fun σ : P ≃ G =>
            (∑ a ∈ B i0, σ a = u i0) ∧ ∀ i ∈ I, ∑ a ∈ B i, σ a = u i).card * (R.card + 1) *
          (R.card + 1) ^ I.card := by ring
      _ ≤ (Finset.univ.filter fun σ : P ≃ G => ∀ i ∈ I, ∑ a ∈ B i, σ a = u i).card *
          (R.card + 1) ^ I.card := Nat.mul_le_mul_right _ hstep
      _ ≤ Fintype.card (P ≃ G) := ihb

end LevProof
