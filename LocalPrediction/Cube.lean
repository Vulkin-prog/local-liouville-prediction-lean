module

public import LocalPrediction.BasisData

/-! # Projections and a local proof of the support bound -/
open Finset
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {ι : Type} {G F : Finset ι} {A B : Finset (Word ι)} {w v : Word ι} {i j : ι}

theorem keep_keep (h : G ⊆ F) (w : Word ι) :
    keep G (keep F w) = keep G w := by
  ext j
  by_cases hj : j ∈ G
  · simp [keep,hj,h hj]
  · simp [keep,hj]

theorem projected (h : G ⊆ F) (A : Finset (Word ι)) :
    project (project A F) G = project A G := by
  simp [project,image_image,Function.comp_def,keep_keep h]

theorem supported (hw : w ∈ project A G) (hj : j ∉ G) : w j = false := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  simp [keep,hj]

theorem turn_turn (i : ι) (w : Word ι) : turn i (turn i w) = w := by
  ext j
  by_cases e : j = i <;> simp [turn,e]

theorem turn_ne (i : ι) (w : Word ι) : turn i w ≠ w := by
  intro h
  have t := congrFun h i
  simp [turn] at t

theorem keep_turn (G : Finset ι) (w : Word ι) (i : ι) :
    keep (G.erase i) (turn i w) = keep (G.erase i) w := by
  ext j
  by_cases e : j = i <;> simp [keep,turn,e]

theorem delete_edge (hv : turn i w ∈ B) (G : Finset ι) :
    project (B.erase w) (G.erase i) = project B (G.erase i) := by
  apply Subset.antisymm (image_subset_image (erase_subset _ _))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  by_cases e : x = w
  · subst x
    exact mem_image.mpr ⟨turn i w,mem_erase.mpr ⟨turn_ne _ _,hv⟩,keep_turn _ _ _⟩
  exact mem_image.mpr ⟨x,mem_erase.mpr ⟨e,hx⟩,rfl⟩

theorem unique_edge (hw : w ∈ B) (hv : turn i w ∈ B)
    (hc : B.card ≤ (project B (G.erase i)).card + 1)
    (hz : v ∈ B) (ht : turn i v ∈ B) : v = w ∨ v = turn i w := by
  by_contra! h
  have ht' : turn i v ≠ w := by
    intro e
    exact h.2 ((turn_turn i v).symm.trans (congrArg (turn i) e))
  rw [← delete_edge hv G, ← delete_edge (mem_erase.mpr ⟨ht',ht⟩) G] at hc
  have a : (project ((B.erase w).erase v) (G.erase i)).card ≤ ((B.erase w).erase v).card :=
    card_image_le
  rw [card_erase_of_mem (mem_erase.mpr ⟨h.1,hz⟩),card_erase_of_mem hw] at a
  have b := card_pos.mpr (show (B.erase w).Nonempty from ⟨v,mem_erase.mpr ⟨h.1,hz⟩⟩)
  rw [card_erase_of_mem hw] at b
  omega

theorem lift_edge (hw : w ∈ project A G)
    (hj : j ∈ dirs (G.erase i) (project A (G.erase i)) (keep (G.erase i) w)) :
    j ∈ dirs G (project A G) w ∨ j ∈ dirs G (project A G) (turn i w) := by
  obtain ⟨hj,hv⟩ := mem_filter.mp hj
  obtain ⟨hne,hjg⟩ := mem_erase.mp hj
  rw [← projected (erase_subset i G)] at hv
  obtain ⟨z,hz,hz'⟩ := mem_image.mp hv
  have ho : ∀ l, l ≠ i → z l = turn j w l := by
    intro l hl
    by_cases hm : l ∈ G
    · have eq := congrFun hz' l
      simpa [keep,turn,hl,hm] using eq
    · have hn : l ≠ j := by rintro rfl; contradiction
      simp [turn,hn,supported hz hm,supported hw hm]
  by_cases e : z i = w i
  · left
    refine mem_filter.mpr ⟨hjg,?_⟩
    convert hz using 1
    ext l
    by_cases hl : l = i
    · simp [turn,hl,hne.symm,e]
    exact (ho l hl).symm
  right
  refine mem_filter.mpr ⟨hjg,?_⟩
  convert hz using 1
  ext l
  by_cases hl : l = i
  · have ee : z i = !(w i) := by cases h1 : z i <;> cases h2 : w i <;> simp_all only [Bool.not_true, Bool.not_false, ne_eq, not_true_eq_false]
    simp [turn,hl,hne.symm,ee]
  simpa [turn,hl] using (ho l hl).symm
theorem vertex_charge (h : (dirs G B w).Nonempty) : 2 ≤ ∑ i ∈ G, charge G B w i := by
  let c := if (dirs G B w).card = 1 then 2 else 1
  have he : ∑ i ∈ G, charge G B w i = ∑ _i ∈ dirs G B w, c := by
    change (∑ i ∈ G, if i ∈ dirs G B w then c else 0) = _
    rw [← sum_filter]
    have eq : G.filter (· ∈ dirs G B w) = dirs G B w := by
      ext i
      simp [dirs]
    rw [eq]
  rw [he,sum_const,smul_eq_mul]
  have hx := card_pos.mpr h
  dsimp [c]
  split <;> omega

theorem direction_charge (hi : i ∈ G)
    (hc : (project A G).card ≤ (project A (G.erase i)).card + 1)
    (hr : ∀ x ∈ project A (G.erase i),
      (dirs (G.erase i) (project A (G.erase i)) x).Nonempty) :
    ∑ w ∈ project A G, charge G (project A G) w i ≤ 3 := by
  rw [← projected (erase_subset i G)] at hc
  by_cases e : ∃ w ∈ project A G, turn i w ∈ project A G
  · obtain ⟨w,hw,hv⟩ := e
    have hu : {turn i w,w} ⊆ project A G := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    rw [← sum_subset hu]
    · rw [sum_pair (turn_ne _ _)]
      have hm : keep (G.erase i) w ∈ project A (G.erase i) := by
        rw [← projected (erase_subset i G)]
        exact mem_image_of_mem _ hw
      obtain ⟨j,hj⟩ := hr _ hm
      have hji := (mem_erase.mp (mem_filter.mp hj).1).1
      have h1 : i ∈ dirs G (project A G) w := mem_filter.mpr ⟨hi,hv⟩
      have h2 : i ∈ dirs G (project A G) (turn i w) :=
        mem_filter.mpr ⟨hi,by rwa [turn_turn]⟩
      simp only [charge,ite_eq_left h1,ite_eq_left h2]
      rcases lift_edge hw hj with a|a
      · have : 1 < (dirs G (project A G) w).card :=
          one_lt_card.mpr ⟨_,a,_,h1,hji⟩
        split_ifs <;> omega
      · have : 1 < (dirs G (project A G) (turn i w)).card :=
          one_lt_card.mpr ⟨_,a,_,h2,hji⟩
        split_ifs <;> omega
    · intro z hz hn
      have ho : i ∉ dirs G (project A G) z := by
        intro hd
        rcases unique_edge hw hv hc hz (mem_filter.mp hd).2 with rfl|e'
        · exact hn (by simp)
        exact hn (by simp [e'])
      simp [charge,ho]
  · push Not at e
    rw [sum_eq_zero]
    · omega
    intro w hw
    simp [charge,dirs,e w hw]

/-- Every admissible projection has at least twice as many words as sites.
The proof counts local charges, without a cycle or forest argument. -/
theorem support_bound (h : rich A F) (hG : G ⊆ F) (hg : 2 ≤ G.card) :
    2 * G.card ≤ (project A G).card := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases b : G.card = 2
    · rw [b]
      exact h.1 G hG b
    have key (i : ι) (hi : i ∈ G) :
        2 * G.card ≤ (project A (G.erase i)).card + 2 := by
      have hci := card_erase_of_mem hi
      have he := ih _ (erase_ssubset hi) ((erase_subset i G).trans hG) (by omega)
      omega
    by_contra! hv
    have ct : 2 * (project A G).card ≤ 3 * G.card := calc
      _ = ∑ _ ∈ project A G, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ w ∈ project A G, ∑ i ∈ G, charge G (project A G) w i :=
          sum_le_sum fun w hw => vertex_charge (h.2 G hG hg w hw)
      _ = ∑ i ∈ G, ∑ w ∈ project A G, charge G (project A G) w i := sum_comm
      _ ≤ ∑ _ ∈ G, 3 := by
        refine sum_le_sum fun i hi => direction_charge hi ?_ ?_
        · have := key i hi
          omega
        · exact h.2 _ ((erase_subset i G).trans hG) (by rw [card_erase_of_mem hi]; omega)
      _ = 3 * G.card := by simp [Nat.mul_comm]
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < G.card by omega)
    have hlow := key i hi
    rw [← projected (erase_subset i G)] at hlow
    have hle : (project (project A G) (G.erase i)).card ≤ (project A G).card :=
      card_image_le
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (project A G).card by omega)
    obtain ⟨j,hj⟩ := h.2 G hG hg w hw
    obtain ⟨h1,h2⟩ := mem_filter.mp hj
    have hl := key j h1
    rw [← projected (erase_subset j G),← delete_edge h2 G] at hl
    have hlt : (project ((project A G).erase w) (G.erase j)).card ≤
        ((project A G).erase w).card := card_image_le
    rw [card_erase_of_mem hw] at hlt
    omega

/-- Lemma 3.3 for any finite list of sites. -/
theorem graph (h : rich A F) (hf : 2 ≤ F.card) : 2 * F.card ≤ A.card :=
  (support_bound h (Subset.refl _) hf).trans card_image_le

end
end LocalPrediction
end
