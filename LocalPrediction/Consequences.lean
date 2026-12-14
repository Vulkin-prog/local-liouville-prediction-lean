module

public import LocalPrediction.BasisData
public import LocalPrediction.Cube

/-! # Exact matching and two sequences in the support -/
open Finset
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

/-- Corollary 5.1, the exact finite matching identity. Greedy deletion works
even when the minority class is unknown. -/
theorem match_errors {R C : Type} (S : Finset R) (a : R → Bool) (B : R → C) :
    ∃ M P, matching S a B M ∧ errors S a B P = M.card ∧ ∀ Q, M.card ≤ errors S a B Q := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∃ x ∈ S, ∃ y ∈ S, a x = false ∧ a y = true ∧ B x = B y
    · obtain ⟨x,hx,y,hy,h0,h1,he⟩ := h
      have hn : y ≠ x := by rintro rfl; simp [h0] at h1
      have hy' := mem_erase.mpr ⟨hn,hy⟩
      let S' := (S.erase x).erase y
      obtain ⟨M,P,⟨hc,hi⟩,hp,hq⟩ := ih S' (ssubset_trans (erase_ssubset hy') (erase_ssubset hx))
      have hf (q : R × R) (hq : q ∈ M) : q.1 ≠ x ∧ q.2 ≠ y :=
        ⟨(mem_erase.mp (mem_erase.mp (hc q hq).1).2).1,(mem_erase.mp (hc q hq).2.1).1⟩
      have hxy : (x,y) ∉ M := fun hm => (hf _ hm).1 rfl
      have hu : S' ⊆ S := (erase_subset ..).trans (erase_subset ..)
      have ee (Q : C → Bool) : errors S a B Q = errors S' a B Q + 1 := by
        unfold errors
        rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ hy']
        rw [h0,h1,he]
        cases Q (B y) <;> simp [S']
      refine ⟨insert (x,y) M,P,⟨?_,?_⟩,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact ⟨hx,hy,h0,h1,he⟩
        exact ⟨hu (hc q hq).1,hu (hc q hq).2.1,(hc q hq).2.2⟩
      · intro q hq z hz h
        rcases mem_insert.mp hq with rfl|hq <;> rcases mem_insert.mp hz with rfl|hz
        · rfl
        · exact False.elim (h.elim (Ne.symm (hf z hz).1) (Ne.symm (hf z hz).2))
        · exact False.elim (h.elim (hf q hq).1 (hf q hq).2)
        exact hi q hq z hz h
      · rw [card_insert_of_notMem hxy,ee,hp]
      intro Q
      rw [card_insert_of_notMem hxy,ee]
      exact Nat.add_le_add_right (hq Q) _
    · let P (c : C) := decide (∃ x ∈ S, a x = true ∧ B x = c)
      refine ⟨∅,P,by simp [matching],?_,fun _ => Nat.zero_le _⟩
      rw [card_empty]
      apply sum_eq_zero
      intro x hx
      have he : a x = P (B x) := by
        cases hh : a x
        · have hs : ¬∃ y ∈ S, a y = true ∧ B y = B x := by
            rintro ⟨y,hy,hy',e⟩
            exact h ⟨x,hx,y,hy,hh,hy',e.symm⟩
          simp [P,hs]
        have hs : ∃ y ∈ S, a y = true ∧ B y = B x := ⟨x,hx,hh,rfl⟩
        simp [P,hs]
      rw [ite_eq_left he]

/-- Compactness step of Corollary 5.2. The coordinate set may be uncountable.
The two disjoint compact sets can be the two central-sign slices of the support. -/
theorem support_pair {I A : Type} [TopologicalSpace A] [T2Space A] (i : I)
    (S R : Set (I → A)) (hs : IsCompact S) (hr : IsCompact R)
    (hd : ∀ x ∈ S, ∀ y ∈ R, x i ≠ y i)
    (h : ∀ F : Finset I, ∃ x ∈ S, ∃ y ∈ R, ∀ j ∈ F, j ≠ i → x j = y j) :
    ∃ x ∈ S, ∃ y ∈ R, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by
  let t (j : I) := {z : (I → A) × (I → A) | j ≠ i → z.1 j = z.2 j}
  have ht (j : I) : IsClosed (t j) := by
    by_cases e : j = i
    · simp [t,e]
    simpa [t,e] using (isClosed_eq ((continuous_apply j).comp
      (continuous_fst (X:=I → A) (Y:=I → A))) ((continuous_apply j).comp continuous_snd))
  have hi : ∀ F : Finset I, (S ×ˢ R ∩ ⋂ j ∈ F, t j).Nonempty := by
    intro F
    obtain ⟨x,hx,y,hy,hxy⟩ := h F
    exact ⟨(x,y),⟨hx,hy⟩,Set.mem_iInter₂.mpr hxy⟩
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,he⟩ := (hs.prod hr).inter_iInter_nonempty t ht hi
  exact ⟨x,hx,y,hy,hd x hx y hy,Set.mem_iInter.mp he⟩

end
end LocalPrediction
end
