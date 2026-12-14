module

public import LocalPrediction.BasisData
public import LocalPrediction.Seed

/-! # A two-child inequality on an arbitrary harmonic window -/
open Finset
noncomputable section
namespace LocalPrediction
public section

variable {u v : ℕ}

theorem split_classes (h : u ≤ v) (f : ℕ → ℝ) :
    ∑ n ∈ Ico u v, (f (2*n) + f (2*n+1)) = ∑ n ∈ Ico (2*u) (2*v), f n := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
    rw [sum_Ico_succ_top h,ih,Nat.mul_succ,
        sum_Ico_succ_top (show 2*u ≤ 2*v+1 by omega),
        sum_Ico_succ_top (show 2*u ≤ 2*v by omega),add_assoc]

theorem odd_step (x : ℝ) (hb : x ≤ 2) {n : ℕ} (hn : 0 < n) :
    x / n ≤ 2 * (x / (↑(2*n+1 : ℕ):ℝ)) + ((-2:ℝ) / ↑(n+1 : ℕ) - (-2) / ↑n) := by
  push_cast
  have hn' : 0 < (n:ℝ) := by positivity
  field_simp
  nlinarith

theorem upper_part (hv : 0 < v) (f : ℕ → ℝ) (hf : ∀ n, 0 < n → f n ≤ 2) :
    harm v (2*v) f ≤ 2 := by
  have he (n : ℕ) (hn : n ∈ Ico v (2*v)) : f n / n ≤ 2 / (v:ℝ) := by
    have hh := (mem_Ico.mp hn).1
    have hp := hv.trans_le hh
    exact (div_le_div_of_nonneg_right (hf n hp) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hh))
  apply (sum_le_sum he).trans
  rw [sum_const,Nat.card_Ico,show 2*v-v=v by omega,nsmul_eq_mul]
  have hv' : (0:ℝ) < v := by positivity
  exact le_of_eq (by field_simp)

/-- Uniform explicit endpoint bound for functions in [0,2].
No regularity or periodicity of the cuts is needed. -/
theorem child_cost (hu : 0 < u) (hv : u ≤ v) (f : ℕ → ℝ)
    (hf : ∀ n, 0 < n → 0 ≤ f n ∧ f n ≤ 2) :
    harm u v (fun n => f (2*n) + f (2*n+1)) ≤ 2 * harm u v f + 4 + 2 / u := by
  have he (n : ℕ) (hn : n ∈ Ico u v) :
      (f (2*n)+f (2*n+1)) / n ≤
      2 * (f (2*n) / ↑(2*n:ℕ) + f (2*n+1) / ↑(2*n+1:ℕ)) +
      ((-2:ℝ) / ↑(n+1:ℕ) - (-2) / ↑n) := by
    have hp := hu.trans_le (mem_Ico.mp hn).1
    have h := hf (2*n+1) (by omega)
    rw [add_div,mul_add,add_assoc]
    have eq : f (2*n) / n = 2 * (f (2*n) / ↑(2*n:ℕ)) := by
      push_cast
      field_simp
    rw [eq]
    exact add_le_add_right (odd_step _ h.2 hp) _
  have hx := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,split_classes hv (fun n => f n / n),
      sum_Ico_sub (fun n => (-2:ℝ) / n) hv] at hx
  have hs : harm (2*u) (2*v) f ≤ harm u v f + 2 := by
    have hle : Ico (2*u) (2*v) ⊆ Ico u (2*v) := by
      intro i hi
      simp only [mem_Ico] at *
      omega
    unfold harm
    apply (sum_le_sum_of_subset_of_nonneg hle ?_).trans
    · rw [← sum_Ico_consecutive _ hv (show v ≤ 2*v by omega)]
      exact add_le_add_right (upper_part (hu.trans_le hv) f (fun n hn => (hf n hn).2)) _
    intro n hn _
    exact div_nonneg (hf n (hu.trans_le (mem_Ico.mp hn).1)).1 (by positivity)
  have h0 : 0 ≤ (2:ℝ) / v := by positivity
  unfold harm at hs ⊢
  simp only [neg_div] at hx
  linarith

end
end LocalPrediction
end
