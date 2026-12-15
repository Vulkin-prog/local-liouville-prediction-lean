module

public import LocalPrediction.BasisData
public import LocalPrediction.Gap

/-! # Sharp count for a prescribed orientation at a common spacing -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
public section


theorem links_correct {ι : Type} (a : ℕ → Word ι) (i : ι) (S D X : ℕ) :
    ∀ n ∈ links a i S D X, 1 ≤ n ∧ n+D ≤ X ∧ n+D ∉ links a i S D X ∧
      a n i=false ∧ a (n+D) i=true ∧ ∀ j, j≠i → a (n+D) j=a n j := by
  intro n hn
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
  have hx := mem_Icc.mp (mem_filter.mp hm).1
  obtain ⟨hl,hr⟩ := (mem_filter.mp hm).2
  refine ⟨by omega,by omega,?_,hl,by simp [hr,turn,hl],fun j hj => by simp [hr,turn,hj]⟩
  intro h
  obtain ⟨t,ht,he⟩ := mem_image.mp h
  apply disjoint_starts a i S D _ m hm
  rwa [show m+D=t by omega]

theorem adjust_prefix (S D : ℕ) :
    Tendsto (fun X : ℕ => (↑(X-(S+D):ℕ):ℝ)/X) atTop (𝓝 1) := by
  have h : Tendsto (fun X : ℕ => (↑(S+D:ℕ):ℝ)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hx := h.const_sub 1
  rw [sub_zero] at hx
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop (S+D)] with X hX
  have : 0<X := by omega
  rw [Nat.cast_sub hX.le,sub_div,div_self (by positivity)]

/-- A common fixed gap for every site. The matching at each site has exact
density 2^(-k-1), with a prescribed orientation and no collisions. -/
theorem fixed_pairs {ι : Type} [Fintype ι] {A : ι → ℕ} {b : ι → ℤ} {a : ℕ → Word ι}
    (hg : prefixWords) (ha : ∀ i, 0<A i)
    (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    ∃ S D : ℕ, 0<D ∧ ∀ i : ι, Tendsto
      (fun X : ℕ => ((links a i S D X).card:ℝ)/X) atTop (𝓝 (((2:ℝ)^Fintype.card ι)⁻¹/2)) := by
  obtain ⟨S,C,hu,hx⟩ := positive_translate ha hs hr
  obtain ⟨D,hd,hD⟩ := spacing ha hu
  refine ⟨S,D,hd,fun i => ?_⟩
  have h := ((oriented_density hg ha hx hD i).comp
    (tendsto_sub_atTop_nat (S+D))).mul (adjust_prefix S D)
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (S+D)] with X hX
  have hp : 0<(X-(S+D):ℕ) := Nat.sub_pos_of_lt hX
  rw [links,card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),
    Function.comp_apply,← mul_div_assoc,div_mul_cancel₀ _ (by positivity)]

end
end LocalPrediction
end
