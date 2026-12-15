module

public import LocalPrediction.BasisData
public import LocalPrediction.Vanishing
public import LocalPrediction.Cube

/-! # Weighted empirical laws and the exact prediction value -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
public section


variable {u v : ℕ} {ι : Type} [Fintype ι]

theorem flat_sum : ∑ w : Word ι, flat w = 1 := by
  simp only [flat,sum_const,card_univ,nsmul_eq_mul,Word,Fintype.card_fun,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

/-- Even a table tailored to the label has error exactly one half under the fair law. -/
theorem flat_error (i : ι) (P : Word ι → Bool) (hp : blind i P) :
    loss flat i P = 1/2 := by
  let e : Word ι ≃ Word ι := ⟨turn i,turn i,turn_turn i,turn_turn i⟩
  let d (w : Word ι) := if P w=w i then 0 else flat w
  have h (w : Word ι) : d w+d (e w)=flat w := by
    change d w+d (turn i w)=_
    unfold d
    rw [hp w,show turn i w i = !(w i) by simp [turn]]
    unfold flat
    cases h₁ : P w <;> cases h₂ : w i <;> simp
  have hh := sum_congr (s₁:=univ) rfl (fun w _ => h w)
  rw [sum_add_distrib,e.sum_comp,flat_sum] at hh
  change (∑ w, d w) = _
  linarith

theorem spread_nonneg (p : Word ι → ℝ) : 0 ≤ spread p := by
  unfold spread; exact sum_nonneg fun _ _ => abs_nonneg _

theorem entry_cost (p : Word ι → ℝ) (w : Word ι) : |p w-flat w| ≤ spread p := by
  unfold spread
  exact single_le_sum (f:=fun x => |p x-flat x|) (fun _ _ => abs_nonneg _) (mem_univ w)

theorem error_cost (p : Word ι → ℝ) (i : ι) (P : Word ι → Bool) (hp : blind i P) :
    |loss p i P-1/2| ≤ spread p := by
  rw [← flat_error i P hp,loss,loss,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  split <;> simp

theorem mass_pos (hu : 0<u) (b : ℕ → ℕ) {j : ℕ} (hj : j∈(Ico u v).image b) :
    0 < blockMass u v b j := by
  unfold blockMass cell
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  refine sum_pos (fun i hi => ?_) ⟨n,mem_filter.mpr ⟨hn,rfl⟩⟩
  have := hu.trans_le (mem_Ico.mp (mem_filter.mp hi).1).1
  positivity

theorem mass_sum (u v : ℕ) (b : ℕ → ℕ) :
    ∑ j∈(Ico u v).image b, blockMass u v b j = volume u v := by
  unfold blockMass cell volume harm
  exact sum_fiberwise_of_maps_to (fun n hn => mem_image_of_mem b hn) _

theorem mass_error (a : ℕ → Word ι) (hu : 0<u) (b : ℕ → ℕ)
    {j : ℕ} (hj : j∈(Ico u v).image b) (w : Word ι) :
    blockMass u v b j * |blockLaw a u v b j w-flat w| =
      |cell u v b (fun n => hit a w n-flat w) j| := by
  have hm := mass_pos hu b hj
  rw [← abs_of_pos hm,← abs_mul,blockLaw,mul_sub,mul_div_cancel₀ _ hm.ne']
  congr 1
  simp only [blockMass,cell,sub_div,sum_sub_distrib,sum_mul,div_mul_eq_mul_div,one_mul]

theorem spread_identity (a : ℕ → Word ι) (hu : 0<u) (v : ℕ) (b : ℕ → ℕ) :
    sampleBlocks a u v b spread =
      ∑ w, localSum u v b (fun n => hit a w n-flat w) / volume u v := by
  simp only [sampleBlocks,spread,mul_sum,← sum_div,localSum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  exact sum_congr rfl fun j hj => mass_error a hu b hj w

end
end LocalPrediction
end
