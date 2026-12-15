module

public import LocalPrediction.AffineBank

/-! # Full affine local laws from unpartitioned harmonic frequencies -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
@[expose] public section


variable {ι : Type} [Fintype ι] {A C : ι → ℕ} {b : ι → ℤ}
  {a : ℕ → Word ι} {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ}

/-- A single and a double copy of the list suffice. The initial translate
removes arbitrary exceptional values at nonpositive arguments. -/
theorem pairwise_rows (hb : sparseSeams U V B) (hg : globalWords U V)
    (ha : ∀ i, 0<A i) (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    balancedRows U V a := by
  obtain ⟨S,C,hs',hr'⟩ := positive_translate ha hs hr
  obtain ⟨D,hd,hD⟩ := spacing ha hs'
  intro w
  let T (t : ℕ) := D*t+S
  have he (n t : ℕ) : hit a w (n+T t) = hit (rows A C) w (n+D*t) := by
    unfold T hit
    rw [← add_assoc,hr']
  have hx (t : ℕ) :
      Tendsto (fun m => harm (U m) (V m) (fun n => hit a w (n+T t)) /
        volume (U m) (V m)) atTop (𝓝 (flat w)) := by
    simp_rw [he]
    have h := hg ι A (fun i => C i+A i*(D*t)) ha (fun i j e =>
      (hD i j t t e).1) w
    have heq : hit (rows A (fun i => C i+A i*(D*t))) w =
        (fun n => hit (rows A C) w (n+D*t)) := by
      funext n
      unfold hit
      rw [shift_rows]
    rwa [heq] at h
  refine ⟨T,fun i j hij => centered_limit hb _ _ (flat w) (hx i) (hx j) ?_⟩
  let dispatch (e : Bool) := if e then i else j
  have hi : Function.Injective dispatch := by
    intro u v h
    cases u <;> cases v
    · rfl
    · exact False.elim (hij h.symm)
    · exact False.elim (hij h)
    · rfl
  have hj (p q : ι × Bool) (e :
      A p.1*(C q.1+A q.1*(D*dispatch q.2))=A q.1*(C p.1+A p.1*(D*dispatch p.2))) : p=q := by
    have hx := hD p.1 q.1 (dispatch p.2) (dispatch q.2) e
    exact Prod.ext hx.1 (hi hx.2)
  have h := hg (ι × Bool) (fun p => A p.1)
    (fun p => C p.1+A p.1*(D*dispatch p.2)) (fun p => ha _) hj (fun p => w p.1)
  have hf : flat (fun p : ι × Bool => w p.1)=(flat w)^2 := by
    rw [flat,flat,Fintype.card_prod,Fintype.card_bool,pow_mul,inv_pow]
  have hy (n : ℕ) : hit
      (rows (fun p : ι × Bool => A p.1) (fun p => C p.1+A p.1*(D*dispatch p.2)))
      (fun p => w p.1) n = hit a w (n+T i) * hit a w (n+T j) := by
    simp only [he,dispatch,mul_ite]
    simpa only [mul_ite] using double_hit A C (D*i) (D*j) n w
  simp only [harm,hf,hy] at h
  exact h

/-- Mean variation, simultaneous word and prediction estimates, and the
full weak limit in one conclusion. -/
theorem local_laws (hb : sparseSeams U V B) (hg : globalWords U V)
    (ha : ∀ i, 0<A i) (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) spread) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0<ε → Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) (failure ε))
      atTop (𝓝 0)) ∧
    ∀ g : (Word ι → ℝ) → ℝ, ContinuousAt g flat → ∀ M : ℝ, (∀ p, |g p|≤M) →
      Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) g) atTop (𝓝 (g flat)) := by
  have hh := pairwise_rows hb hg ha hs hr
  exact ⟨spread_limit hb hh, fun _ he => failure_limit hb hh he, test_limit hb hh⟩

end
end LocalPrediction
end
