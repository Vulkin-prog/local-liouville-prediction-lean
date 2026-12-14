module

public import LocalPrediction.BasisData
public import LocalPrediction.Corners

/-! # One cyclotomic recurrence for every short period -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace LocalPrediction
public section

variable {P p s T : ℕ}

theorem ann_monic (P : ℕ) : (annihilator P).Monic :=
  monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d ℝ

theorem ann_degree (P : ℕ) : (annihilator P).natDegree = budget P := by
  unfold annihilator budget
  rw [natDegree_prod_of_monic _ _ (fun d _ => cyclotomic.monic d ℝ)]
  simp [natDegree_cyclotomic]

theorem ann_ne_one (hp : 0 < P) : annihilator P ≠ 1 := by
  have hc : 0 < budget P := by
    refine sum_pos (fun i hi => Nat.totient_pos.mpr (mem_Icc.mp hi).1)
      ⟨P,mem_Icc.mpr ⟨hp,le_rfl⟩⟩
  rw [← ann_degree] at hc
  intro h
  simp [h] at hc

/-- A common multiple of every period polynomial, without repeated roots. -/
theorem ann_dvd (hp : 0 < p) (hle : p ≤ P) : (X^p - 1) ∣ annihilator P := by
  rw [← prod_cyclotomic_eq_X_pow_sub_one hp ℝ]
  exact prod_dvd_prod_of_subset _ _ (fun d => cyclotomic d ℝ) fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.divisor_le hd).trans hle⟩

theorem moment_X (x : ℕ → ℝ) (i : ℕ) : moments x (X^i) = x i := by
  have e : X^i = basisMonomials ℝ i := by
    change X^i = monomial i (1:ℝ)
    rw [← C_mul_X_pow_eq_monomial,map_one,one_mul]
  rw [e]
  exact Module.Basis.constr_basis _ _ _ _

theorem moment_C (x : ℕ → ℝ) (i : ℕ) (c : ℝ) :
    moments x (C c * X^i) = c * x i := by
  rw [← smul_eq_C_mul,map_smul,moment_X,smul_eq_mul]

theorem annihilates (x : ℕ → ℝ) (h : ∀ i, x (i+p) = x i) (q : ℝ[X]) :
    moments x ((X^p-1)*q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => rw [mul_add,map_add,hq,hr,add_zero]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial,sub_mul,one_mul,map_sub,mul_comm (X^p),
        mul_assoc,← pow_add,moment_C,moment_C,h,sub_self]

theorem periodic_recovery (hp : 0 < p) (hle : p ≤ P)
    (x : ℕ → ℝ) (h : ∀ i, x (i+p) = x i) (i : ℕ) :
    ∑ j : Fin (budget P), ((X^i %ₘ annihilator P).coeff j.val) * x j.val = x i := by
  let r := X^i %ₘ annihilator P
  have hl : r.natDegree < budget P := by
    rw [← ann_degree]
    exact natDegree_modByMonic_lt _ (ann_monic P) (ann_ne_one (hp.trans_le hle))
  have hz : moments x (annihilator P * (X^i /ₘ annihilator P)) = 0 := by
    obtain ⟨q,hq⟩ := ann_dvd hp hle
    rw [hq,mul_assoc]
    exact annihilates x h _
  have hh := congrArg (moments x) (modByMonic_add_div (X^i) (annihilator P))
  rw [map_add,hz,add_zero,moment_X] at hh
  calc
    _ = ∑ j ∈ range (budget P), r.coeff j * x j :=
      Fin.sum_univ_eq_sum_range (fun j => r.coeff j * x j) _
    _ = moments x (∑ j ∈ range (budget P), C (r.coeff j) * X^j) := by
      rw [map_sum]; simp only [moment_C]
    _ = moments x r := congrArg _ (as_sum_range_C_mul_X_pow' r hl).symm
    _ = x i := hh

/-- All short periodic sign strings lie in one subspace of rank at most
the summatory totient, including segments shorter than their period. -/
theorem periodic_range {a : ℕ → Bool} (hr : repeats a s T p) (hp : 0 < p) (hle : p ≤ P) :
    column s T a ∈ LinearMap.range (synthesis P T) := by
  let x (i : ℕ) := sign (a (s+i%p))
  have he (i : ℕ) : x (i+p) = x i := by simp [x]
  refine ⟨fun j => x j.val,?_⟩
  ext i
  have hi := hr i.val i.isLt (i.val%p) ((Nat.mod_le ..).trans_lt i.isLt) (by simp)
  apply (periodic_recovery hp hle x he i.val).trans
  exact congrArg sign hi.symm

theorem period_rank (P T : ℕ) :
    Module.finrank ℝ (LinearMap.range (synthesis P T)) ≤ budget P := by
  apply (LinearMap.finrank_range_le _).trans
  simp

end
end LocalPrediction
end
