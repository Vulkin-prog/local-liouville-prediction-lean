module

public import LocalPrediction.BasisData
public import LocalPrediction.Cube

/-! # A larger initial family of heavy words from prediction errors -/
open Finset
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e t : ℝ}
    {A : Finset (Word ι)} {i j : ι} {G : Finset ι}

theorem mem_heavy (p : Word ι → ℝ) (t : ℝ) (w : Word ι) :
    w ∈ heavy p t ↔ t ≤ p w := by simp [heavy]

theorem cost_small (f : Word ι → ℝ) (hf : ∀ x, f x ≤ t) :
    ∑ x, f x ≤ 2 ^ Fintype.card ι * t := by
  apply (sum_le_sum (s := univ) (fun x _ => hf x)).trans_eq
  simp [Word]

/-- At small threshold, no missing direction is consistent with the risk bound. -/
theorem axes_seed (hu : unpredictable p e) (ht : 0 ≤ t)
    (hc : 2 ^ Fintype.card ι * t ≤ e) : allAxes (heavy p t) := by
  intro i
  by_contra! h
  let P (x : Word ι) := if x i then decide (t ≤ p x) else decide (t ≤ p (turn i x))
  have hb : blind i P := by
    intro x
    have e' : turn i x i = !(x i) := by simp [turn]
    simp only [P,e',turn_turn]
    cases x i <;> simp
  apply (not_lt_of_ge (le_trans (cost_small _ ?_) hc)) (hu i P hb)
  intro x
  by_cases hx : t ≤ p x
  · have hy : ¬ t ≤ p (turn i x) := by
      simpa only [mem_heavy] using h x ((mem_heavy ..).mpr hx)
    have hP : P x = x i := by
      dsimp [P]
      cases he : x i <;> simp [hx,hy]
    simpa [hP] using ht
  split <;> first | exact ht | exact le_of_not_ge hx

/-- For fair bits, the error of the parity predictor is twice a specified cell. -/
theorem parity_loss (hf : fair p) (i j : ι) (a b : Bool) :
    loss p i (fun x => if x j = b then !a else a) =
      2 * ∑ x, if x i = a ∧ x j = b then p x else 0 := by
  have he := (hf j (!b)).trans (hf i a).symm
  unfold loss
  calc
    _ = (∑ x, ((if x i = a ∧ x j = b then p x else 0) +
              (if x i = a ∧ x j = b then p x else 0) +
              (if x j = !b then p x else 0) - (if x i = a then p x else 0))) := by
      refine sum_congr rfl fun x _ => ?_
      cases a <;> cases b <;> cases x i <;> cases hj : x j <;> simp [hj]
    _ = _ := by rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,he]; ring

theorem pair_seed (hu : unpredictable p e) (hf : fair p) (ht : 0 ≤ t)
    (hc : 2 * (2 ^ Fintype.card ι * t) ≤ e) (hne : i ≠ j) (a b : Bool) :
    ∃ x ∈ heavy p t, x i = a ∧ x j = b := by
  have hb : blind i (fun x => if x j = b then !a else a) := by
    intro x
    simp [turn,hne.symm]
  have hx := hu i _ hb
  rw [parity_loss hf] at hx
  by_contra! h
  have hle : (∑ x, if x i = a ∧ x j = b then p x else 0) ≤ 2 ^ Fintype.card ι * t := by
    apply cost_small
    intro x
    split
    · next he =>
        exact le_of_not_ge fun hm => h x ((mem_heavy ..).mpr hm) he.1 he.2
    exact ht
  linarith

theorem in_project {J : Type} {S : Finset (Word J)} {w : Word J} (hw : w ∈ S)
    (F : Finset J) : keep F w ∈ project S F := mem_image_of_mem _ hw

theorem squares_seed (hu : unpredictable p e) (hf : fair p) (ht : 0 ≤ t)
    (hc : 2 * (2 ^ Fintype.card ι * t) ≤ e) : squares (heavy p t) := by
  intro G hG
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp hG
  let f (w : Word ι) := (w i,w j)
  have he : (project (heavy p t) {i,j}).image f = univ := by
    apply eq_univ_of_forall
    rintro ⟨a,b⟩
    obtain ⟨x,hx,rfl,rfl⟩ := pair_seed hu hf ht hc hne a b
    exact mem_image.mpr ⟨keep {i,j} x, in_project hx _,by simp [f,keep]⟩
  apply le_trans _ (card_image_le (f:=f))
  rw [he]
  simp
theorem projected_turn {J : Type} {S : Finset J} {j : J} (hj : j ∈ S) (x : Word J) :
    keep S (turn j x) = turn j (keep S x) := by
  ext i
  by_cases e : i = j <;> simp [keep,turn,e,hj]

theorem projected_edge {J : Type} {B : Finset (Word J)} {S : Finset J} {j : J}
    (h : allAxes B) (hj : j ∈ S) :
    (project B (S.erase j)).card < (project B S).card := by
  obtain ⟨x,hx,hy⟩ := h j
  have hm := in_project hy S
  rw [projected_turn hj] at hm
  rw [← projected (erase_subset j S),← delete_edge hm S]
  exact lt_of_le_of_lt card_image_le (card_erase_lt_of_mem (in_project hx S))

/-- Every deletion costs at least one word down to the last square. -/
theorem seed_card {J : Type} {B : Finset (Word J)} {S : Finset J}
    (ha : allAxes B) (hs : squares B) (hn : 2 ≤ S.card) :
    S.card + 2 ≤ (project B S).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.card = 2
    · rw [h]
      exact hs _ h
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by omega)
    have hc := card_erase_of_mem hj
    have := ih _ (erase_ssubset hj) (by omega)
    have := projected_edge ha hj
    omega

theorem project_le {J : Type} (B : Finset (Word J)) (S : Finset J) :
    (project B S).card ≤ B.card := card_image_le

theorem out_project {J : Type} {B : Finset (Word J)} {w : Word J} {S : Finset J}
    (hw : w ∈ project B S) : ∃ x ∈ B, keep S x = w := mem_image.mp hw

/-- An initial k+2 heavy words require just fairness and the prescribed-site bound. -/
theorem initial_words (hu : unpredictable p e) (hf : fair p) (ht : 0 ≤ t)
    (hc : 2 * (2 ^ Fintype.card ι * t) ≤ e) (hk : 2 ≤ Fintype.card ι) :
    Fintype.card ι + 2 ≤ (heavy p t).card := by
  have hp : 0 ≤ 2 ^ Fintype.card ι * t := mul_nonneg (pow_nonneg (by norm_num) _) ht
  have hs := seed_card (axes_seed hu ht (by linarith)) (squares_seed hu hf ht hc)
    (S:=univ) (by simpa using hk)
  rw [card_univ] at hs
  exact hs.trans (project_le ..)

end
end LocalPrediction
end
