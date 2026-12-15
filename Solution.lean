module

public import LocalPrediction

/-! # Proofs of the advertised statements -/

open Finset Filter MeasureTheory Polynomial
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
@[expose] public section

/-- Mean variation, simultaneous word and prediction estimates, and the
full weak limit in one conclusion. -/
theorem Results.local_laws {ι : Type} [Fintype ι] {A : ι → ℕ} {b : ι → ℤ} {a : ℕ → Word ι} {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ}  (hb : sparseSeams U V B) (hg : globalWords U V)
    (ha : ∀ i, 0<A i) (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) spread) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0<ε → Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) (failure ε))
      atTop (𝓝 0)) ∧
    ∀ g : (Word ι → ℝ) → ℝ, ContinuousAt g flat → ∀ M : ℝ, (∀ p, |g p|≤M) →
      Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) g) atTop (𝓝 (g flat)) :=
  LocalPrediction.local_laws hb hg ha hs hr

/-- A single and a double copy of the list suffice. The initial translate
removes arbitrary exceptional values at nonpositive arguments. -/
theorem Results.pairwise_rows {ι : Type} [Fintype ι] {A : ι → ℕ} {b : ι → ℤ} {a : ℕ → Word ι} {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ}  (hb : sparseSeams U V B) (hg : globalWords U V)
    (ha : ∀ i, 0<A i) (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    balancedRows U V a :=
  LocalPrediction.pairwise_rows hb hg ha hs hr

/-- Convergence in mean total variation, with a factor two in the definition. -/
theorem Results.spread_limit {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}  (hb : sparseSeams U V B) (ha : balancedRows U V a) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) spread) atTop (𝓝 0) :=
  LocalPrediction.spread_limit hb ha

/-- Weak convergence to the point mass. The test need only be continuous
at the fair law. No subsequence or independence of the cuts is required. -/
theorem Results.test_limit {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}  (hb : sparseSeams U V B) (ha : balancedRows U V a)
    (g : (Word ι → ℝ) → ℝ) (hg : ContinuousAt g flat) (M : ℝ) (hm : ∀ p, |g p| ≤ M) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) g) atTop (𝓝 (g flat)) :=
  LocalPrediction.test_limit hb ha g hg M hm

/-- The mass of blocks failing any one of the simultaneous tests tends to zero. -/
theorem Results.failure_limit {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}  (hb : sparseSeams U V B) (ha : balancedRows U V a) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) (failure ε)) atTop (𝓝 0) :=
  LocalPrediction.failure_limit hb ha he

/-- All nonempty product biases vanish and the mean of the worst strict
matched fraction tends to one. The latter costs no relaxation of the context. -/
theorem Results.matching_limits {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}  [Nonempty ι] (hb : sparseSeams U V B) (ha : balancedRows U V a) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) jointBias) atTop (𝓝 0) ∧
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) worstMass) atTop (𝓝 1) :=
  LocalPrediction.matching_limits hb ha

/-- Even a table tailored to the label has error exactly one half under the fair law. -/
theorem Results.flat_error {ι : Type} [Fintype ι]  (i : ι) (P : Word ι → Bool) (hp : blind i P) :
    loss flat i P = 1/2 :=
  LocalPrediction.flat_error i P hp

/-- Cost of requiring all other coordinates to remain fixed. -/
theorem Results.worst_cost {ι : Type} [Fintype ι]  [Nonempty ι] (p : Word ι → ℝ) :
    |worstMass p-1| ≤ 2*spread p :=
  LocalPrediction.worst_cost p

/-- Any full product bias costs at most the distance in mass. -/
theorem Results.bias_cost {ι : Type} [Fintype ι]  [Nonempty ι] (p : Word ι → ℝ) : jointBias p ≤ spread p :=
  LocalPrediction.bias_cost p

/-- A common fixed gap for every site. The matching at each site has exact
density 2^(-k-1), with a prescribed orientation and no collisions. -/
theorem Results.fixed_pairs {ι : Type} [Fintype ι] {A : ι → ℕ} {b : ι → ℤ} {a : ℕ → Word ι}
    (hg : prefixWords) (ha : ∀ i, 0<A i)
    (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    ∃ S D : ℕ, 0<D ∧ ∀ i : ι, Tendsto
      (fun X : ℕ => ((links a i S D X).card:ℝ)/X) atTop (𝓝 (((2:ℝ)^Fintype.card ι)⁻¹/2)) :=
  LocalPrediction.fixed_pairs hg ha hs hr

/-- Endpoint validity, disjointness and the exact sign change. -/
theorem Results.links_correct {ι : Type} (a : ℕ → Word ι) (i : ι) (S D X : ℕ) :
    ∀ n ∈ links a i S D X, 1 ≤ n ∧ n+D ≤ X ∧ n+D ∉ links a i S D X ∧
      a n i=false ∧ a (n+D) i=true ∧ ∀ j, j≠i → a (n+D) j=a n j :=
  LocalPrediction.links_correct a i S D X

/-- Asymptotic decorrelation of a fixed bank of arbitrary size suffices,
even if a rule selects block labels after seeing every entry. -/
theorem Results.local_vanish {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {f : ℕ → ℝ}  (hb : sparseSeams U V B) (hf : ∀ n, 0<n → |f n| ≤ 1)
    (T : ℕ → ℕ)
    (hc : ∀ i j : ℕ, i≠j → Tendsto (fun m => harm (U m) (V m)
      (fun n => f (n+T i)*f (n+T j)) / volume (U m) (V m)) atTop (𝓝 0)) :
    Tendsto (fun m => localSum (U m) (V m) (B m) f / volume (U m) (V m)) atTop (𝓝 0) :=
  LocalPrediction.local_vanish hb hf T hc

/-- A one-sided correlation bound suffices. There is no independence assumption
on the choice of the labels or on the choice of the predicting rule. -/
theorem Results.local_bank {u v M : ℕ} {f : ℕ → ℝ} {T : ℕ → ℕ}  (hu : 0<u) (hv : u≤v) (hM : 0<M) (hw : 0≤volume u v)
    (hf : ∀ n, 0<n → |f n| ≤ 1) (b : ℕ → ℕ)
    (hc : ∀ i∈range M, ∀ j∈range M, i≠j →
      harm u v (fun n => f (n+T i)*f (n+T j)) ≤ volume u v/M)
    {ε : ℝ} (he : 0<ε) (hm : 8 ≤ ε^2 * M)
    (hb : ∀ i∈range M, T i*(2/(u:ℝ) + 2*seams u v b) ≤ ε/2 * volume u v) :
    localSum u v b f ≤ ε*volume u v :=
  LocalPrediction.local_bank hu hv hM hw hf b hc he hm hb

/-- A single modulus separates all original roots and all translates.
Its size is independent of the number of rows to be used. -/
theorem Results.spacing {ι : Type} [Fintype ι] {A C : ι → ℕ}  (ha : ∀ i, 0<A i) (hs : ∀ i j, A i*C j=A j*C i → i=j) :
    ∃ D : ℕ, 0<D ∧ ∀ i j t s, A i*(C j+A j*(D*s))=A j*(C i+A i*(D*t)) → i=j ∧ t=s :=
  LocalPrediction.spacing ha hs

/-- Add one to the observable before telescoping. The whole harmonic
translation error is then charged to the first site. -/
theorem Results.harm_translate {u v : ℕ} {f : ℕ → ℝ}  (hu : 0<u) (hv : u≤v) (hf : ∀ n, 0<n → |f n| ≤ 1) :
    harm u v f ≤ harm u v (fun n => f (n+1)) + 2/u :=
  LocalPrediction.harm_translate hu hv hf

/-- Single conditional test shared by the rectangle and exact prediction arguments. -/
theorem Results.conditional_test {Ω : Type} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}  {J : Type} [Fintype J] (m : MeasurableSpace Ω)
    (F Z : Ω → ℝ) (D : J → Ω → ℝ) (d : Ω → ℝ)
    (hf : Integrable F μ) (hz : Integrable Z μ) (hd : ∀ i, Integrable (D i) μ)
    (hn : ∀ ω, 0 ≤ Z ω) (ht : ∀ ω, F ω ≤ Z ω + ∑ i, D i ω)
    (he : ∀ i, μ[D i | m] =ᵐ[μ] d) :
    ∀ᵐ ω ∂μ, max (μ[F | m] ω - (Fintype.card J : ℝ) * d ω) 0 ≤ μ[Z | m] ω :=
  LocalPrediction.conditional_test (m₀:=m₀) (μ:=μ) m F Z D d hf hz hd hn ht he

/-- Lemma 4.1 on one grid point, conditional on the invariant information.
A countable class of tables suffices. No measurable tie-breaking rule is needed. -/
theorem Results.exact_test {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}  [IsProbabilityMeasure μ] {I J : Type} [Countable I] [Fintype J]
    (hm : m ≤ m₀) (Z : Ω → ℝ) (D : I → J → Ω → ℝ) (d : I → Ω → ℝ) (e : Ω → ℝ)
    (hz : Integrable Z μ) (hd : ∀ i j, Integrable (D i j) μ) (hn : ∀ ω, 0 ≤ Z ω)
    (ht : ∀ i ω, 1 ≤ Z ω + ∑ j, D i j ω)
    (he : ∀ i j, μ[D i j | m] =ᵐ[μ] d i)
    (ho : ∀ᵐ ω ∂μ, ∃ i, d i ω = e ω) :
    (∫ ω, max (1 - (Fintype.card J : ℝ) * e ω) 0 ∂μ) ≤ ∫ ω, Z ω ∂μ :=
  LocalPrediction.exact_test hm Z D d e hz hd hn ht he ho

/-- Conditional mean vanishes from pairwise orthogonality and equal conditional
means at each time. This gives the array part of Corollary 2.2. -/
theorem Results.balance {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}  [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (X : ℕ → Ω → ℝ) (C : Ω → ℝ) (hi : ∀ i, Integrable (X i) μ)
    (ho : iso μ (fun ω i => X i ω)) (he : ∀ i, μ[X i | m] =ᵐ[μ] C) :
    C =ᵐ[μ] 0 :=
  LocalPrediction.balance hm X C hi ho he

/-- Lemma 3.1. The alphabet may be arbitrary, and no last slope need equal D. -/
theorem Results.rectangle {ι : Type} {α : Type} {k D L : ℕ} {d : ι → ℕ} {g : ι → ℕ → α} {w : ι → α} [Fintype ι] (i₀ : ι) (hk : k = Fintype.card ι)
    (hd : ∀ i, d i ≤ D) (hin : Function.Injective d) (h0 : d i₀ = 0)
    (hr : ∀ i, ∀ t < k, ∀ u < D, g i (d i * t + u) = w i)
    (hn : ∀ t < k, ∀ u < L, ¬ singleChange d g w t u) :
    ∀ u < L, g i₀ u = w i₀ :=
  LocalPrediction.rectangle i₀ hk hd hin h0 hr hn

/-- The parity obstruction for even run lengths. -/
theorem Results.test_floor {L : ℕ} (b : Bool) (x : Fin L → Bool) :
    bonus L ≤ (∑ i, aligned b x i)^2 :=
  LocalPrediction.test_floor b x

/-- The test costs are nonnegative. -/
theorem Results.test_nonneg {L : ℕ} (hl : 0 < L) (b : Bool) (x : Fin L → Bool) : 0 ≤ runTest b x :=
  LocalPrediction.test_nonneg hl b x

/-- Every prescribed run has unit test cost. -/
theorem Results.test_fires {L : ℕ} (hl : 0 < L) {b : Bool} {x : Fin L → Bool} (hx : ∀ i, x i = b) :
    runTest b x = 1 :=
  LocalPrediction.test_fires hl hx

/-- The expected cost is 1/(L+1) for odd L and 1/(L+2) for positive even L. -/
theorem Results.test_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℕ} [IsProbabilityMeasure μ] {b : Bool} {x : Ω → Fin L → Bool}
    (hl : 0 < L) (ho : iso μ (fun ω => aligned b (x ω))) :
    Integrable (fun ω => runTest b (x ω)) μ ∧
    (∫ ω, runTest b (x ω) ∂μ) = 1 / runCost L :=
  LocalPrediction.test_mean hl ho

/-- Proposition 3.2 after the finite rectangle theorem and the convex transfer.
The tested event is one prescribed sign. Distinct runs need not be independent. -/
theorem Results.neighbour_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℕ} [IsProbabilityMeasure μ] {J : Type} [Fintype J] (b : Bool)
    (x : J → Ω → Fin L → Bool) (Z : Ω → ℝ) (α : ℝ) (ha : 0 ≤ α) (hi : Integrable Z μ)
    (hz : ∀ ω, Z ω ≤ 1) (hl : 0 < L)
    (hr : ∀ ω, α ≤ Z ω → ∃ j, ∀ i, x j ω i = b)
    (ho : ∀ j, iso μ (fun ω => aligned b (x j ω))) :
    (∫ ω, Z ω ∂μ) ≤ α + (Fintype.card J : ℝ) / runCost L :=
  LocalPrediction.neighbour_bound b x Z α ha hi hz hl hr ho

/-- Every admissible projection has at least twice as many words as sites.
The proof counts local charges, without a cycle or forest argument. -/
theorem Results.support_bound {ι : Type} {A : Finset (Word ι)} {F : Finset ι} {G : Finset ι} (h : rich A F) (hG : G ⊆ F) (hg : 2 ≤ G.card) :
    2 * G.card ≤ (project A G).card :=
  LocalPrediction.support_bound h hG hg

/-- Lemma 3.3 for any finite list of sites. -/
theorem Results.graph {ι : Type} {A : Finset (Word ι)} {F : Finset ι}  (h : rich A F) (hf : 2 ≤ F.card) : 2 * F.card ≤ A.card :=
  LocalPrediction.graph h hf

/-- At small threshold, no missing direction is consistent with the risk bound. -/
theorem Results.axes_seed {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ} {t : ℝ} (hu : unpredictable p e) (ht : 0 ≤ t)
    (hc : 2 ^ Fintype.card ι * t ≤ e) : allAxes (heavy p t) :=
  LocalPrediction.axes_seed hu ht hc

/-- For fair bits, the error of the parity predictor is twice a specified cell. -/
theorem Results.parity_loss {ι : Type} [Fintype ι] {p : Word ι → ℝ} (hf : fair p) (i j : ι) (a b : Bool) :
    loss p i (fun x => if x j = b then !a else a) =
      2 * ∑ x, if x i = a ∧ x j = b then p x else 0 :=
  LocalPrediction.parity_loss hf i j a b

/-- Large prediction errors and balance force all pairs to be full. -/
theorem Results.squares_seed {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ} {t : ℝ} (hu : unpredictable p e) (hf : fair p) (ht : 0 ≤ t)
    (hc : 2 * (2 ^ Fintype.card ι * t) ≤ e) : squares (heavy p t) :=
  LocalPrediction.squares_seed hu hf ht hc

/-- Every deletion costs at least one word down to the last square. -/
theorem Results.seed_card {J : Type} {B : Finset (Word J)} {S : Finset J}
    (ha : allAxes B) (hs : squares B) (hn : 2 ≤ S.card) :
    S.card + 2 ≤ (project B S).card :=
  LocalPrediction.seed_card ha hs hn

/-- An initial k+2 heavy words require just fairness and the prescribed-site bound. -/
theorem Results.initial_words {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ} {t : ℝ} (hu : unpredictable p e) (hf : fair p) (ht : 0 ≤ t)
    (hc : 2 * (2 ^ Fintype.card ι * t) ≤ e) (hk : 2 ≤ Fintype.card ι) :
    Fintype.card ι + 2 ≤ (heavy p t).card :=
  LocalPrediction.initial_words hu hf ht hc hk

/-- If the heavy set stalls, the graph lemma applies. -/
theorem Results.grow {ι : Type} [Fintype ι] {p : Word ι → ℝ} {s t N : ℝ} (hp : ∀ x, 0 ≤ p x) (hk : 2 ≤ Fintype.card ι) (hs : 0 ≤ s) (hst : s ≤ t)
    (hN : 0 ≤ N) (hsq : squares (heavy p t))
    (hd : ∀ G : Finset ι, 2 ≤ G.card → ∀ w ∈ project (heavy p t) G,
      defect p G w N < t - N * (2 ^ Fintype.card ι * s)) :
    min (2 * Fintype.card ι) ((heavy p t).card + 1) ≤ (heavy p s).card :=
  LocalPrediction.grow hp hk hs hst hN hsq hd

/-- The quantitative core of Theorem 1.2 with a prediction seed.
Only k-2 layers of neighbour tests are needed. -/
theorem Results.coexist {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ}  (hp : ∀ x, 0 ≤ p x) (hf : fair p) (hu : unpredictable p e)
    (hk : 2 ≤ Fintype.card ι) (τ n : ℕ → ℝ) (ht : ∀ l, 0 ≤ τ l)
    (hm : Antitone τ) (hn : ∀ l, 0 ≤ n l)
    (he : 2 * (2 ^ Fintype.card ι * τ 0) ≤ e)
    (hd : ∀ l < Fintype.card ι - 2, ∀ G : Finset ι, 2 ≤ G.card →
      ∀ w ∈ project (heavy p (τ l)) G,
      defect p G w (n l) < τ l - n l * (2 ^ Fintype.card ι * τ (l+1))) :
    2 * Fintype.card ι ≤ (heavy p (τ (Fintype.card ι - 2))).card :=
  LocalPrediction.coexist hp hf hu hk τ n ht hm hn he hd

/-- If there are too few heavy words, some normalised test fires. -/
theorem Results.penalty_large {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ}  (hp : ∀ x, 0 ≤ p x) (hf : fair p) (hu : unpredictable p e)
    (hk : 2 ≤ Fintype.card ι) (τ n : ℕ → ℝ) (ht : ∀ l, 0 < τ l)
    (hm : Antitone τ) (hn : ∀ l, 0 ≤ n l)
    (he : 2 * (2 ^ Fintype.card ι * τ 0) ≤ e)
    (hs : ∀ l, n l * (2 ^ Fintype.card ι * τ (l+1)) ≤ τ l / 2)
    (hbad : (heavy p (τ (Fintype.card ι - 2))).card < 2 * Fintype.card ι) :
    1 ≤ penalty p τ n :=
  LocalPrediction.penalty_large hp hf hu hk τ n ht hm hn he hs hbad

/-- Probability contribution of the projection tests, for arbitrary dependence. -/
theorem Results.penalty_mean {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}  (p : Ω → Word ι → ℝ) (τ n : ℕ → ℝ) (η : ℝ)
    (hi : ∀ l, ∀ z ∈ tests ι, Integrable (fun ω => wordTest (p ω) τ n l z) μ)
    (hb : ∀ l < Fintype.card ι - 2, ∀ z ∈ tests ι,
      (∫ ω, wordTest (p ω) τ n l z ∂μ) ≤ η) :
    (∫ ω, penalty (p ω) τ n ∂μ) ≤
      ((Fintype.card ι - 2 : ℕ):ℝ) * ((tests ι).card * η) :=
  LocalPrediction.penalty_mean p τ n η hi hb

/-- The probability statement for prescribed words, with a seed failure
probability and a separate cost for each remaining layer. -/
theorem Results.prescribed_word {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {e : ℝ} (p : Ω → Word ι → ℝ)
    (hp : ∀ᵐ ω ∂μ, ∀ x, 0 ≤ p ω x) (hf : ∀ᵐ ω ∂μ, fair (p ω))
    (hk : 2 ≤ Fintype.card ι) (τ n : ℕ → ℝ) (ht : ∀ l, 0 < τ l)
    (hm : Antitone τ) (hn : ∀ l, 0 ≤ n l)
    (he : 2 * (2 ^ Fintype.card ι * τ 0) ≤ e)
    (hs : ∀ l, n l * (2 ^ Fintype.card ι * τ (l+1)) ≤ τ l / 2)
    (η : ℝ)
    (hi : ∀ l, ∀ z ∈ tests ι, Integrable (fun ω => wordTest (p ω) τ n l z) μ)
    (hb : ∀ l < Fintype.card ι - 2, ∀ z ∈ tests ι,
      (∫ ω, wordTest (p ω) τ n l z ∂μ) ≤ η)
    (hU : MeasurableSet {ω | ¬ unpredictable (p ω) e})
    (hB : MeasurableSet {ω | (heavy (p ω) (τ (Fintype.card ι - 2))).card < 2 * Fintype.card ι}) :
    μ.real {ω | (heavy (p ω) (τ (Fintype.card ι - 2))).card < 2 * Fintype.card ι} ≤
      μ.real {ω | ¬ unpredictable (p ω) e} + ((Fintype.card ι - 2 : ℕ):ℝ) * ((tests ι).card * η) :=
  LocalPrediction.prescribed_word p hp hf hk τ n ht hm hn he hs η hi hb hU hB

/-- The signed displacement identity works with slopes of either sign. -/
theorem Results.signed_shift {ι : Type} [Fintype ι]  (c d q : ι → ℤ) (D x h : ℤ) (j : ι) (hd : d j * c j = D) :
    D * x + d j * slope c (back q h j) = D * (x-h) + d j * slope c q :=
  LocalPrediction.signed_shift c d q D x h j hd

/-- Lemma 4.2, with the finite corner guarantee as a hypothesis. -/
theorem Results.finite_past {ι : Type} [Fintype ι] {Q : Type} [Fintype Q] {a : ℕ → Bool} {B : ℕ → Q → Word ι} {W M N : ℕ} (R : Q → ℕ → ι → Q) (valid : Q → ℕ → Prop)
    (hr : ∀ q h, valid q h → ∀ j x, h ≤ x → x < N → B (x-h) q j = B x (R q h j) j)
    (hd : corners R valid W M)
    (hz : 4 ^ Fintype.card ι * M < (exactPoints a B N).card + 4 ^ Fintype.card ι) : memory a W N :=
  LocalPrediction.finite_past R valid hr hd hz

/-- The first P-1 positions suffice for the transient, and it suffices to
test periods strictly greater than P/2. -/
theorem Results.periodic_tail {a : ℕ → Bool} {W N P T : ℕ} (hm : memory a W N) (hp : 2^W ≤ P) (hn : P - 1 + T ≤ N) :
    ∃ m ∈ periods P, repeats a (P-1) T m :=
  LocalPrediction.periodic_tail hm hp hn

/-- Degree is the summatory totient. -/
theorem Results.ann_degree (P : ℕ) : (annihilator P).natDegree = budget P :=
  LocalPrediction.ann_degree P

/-- A common multiple of every period polynomial, without repeated roots. -/
theorem Results.ann_dvd {P p : ℕ} (hp : 0 < p) (hle : p ≤ P) : (X^p - 1) ∣ annihilator P :=
  LocalPrediction.ann_dvd hp hle

/-- One linear reconstruction works for all periods up to P. -/
theorem Results.periodic_recovery {P p : ℕ} (hp : 0 < p) (hle : p ≤ P)
    (x : ℕ → ℝ) (h : ∀ i, x (i+p) = x i) (i : ℕ) :
    ∑ j : Fin (budget P), ((X^i %ₘ annihilator P).coeff j.val) * x j.val = x i :=
  LocalPrediction.periodic_recovery hp hle x h i

/-- All short periodic sign strings lie in one subspace of rank at most
the summatory totient, including segments shorter than their period. -/
theorem Results.periodic_range {P p s T : ℕ} {a : ℕ → Bool} (hr : repeats a s T p) (hp : 0 < p) (hle : p ≤ P) :
    column s T a ∈ LinearMap.range (synthesis P T) :=
  LocalPrediction.periodic_range hr hp hle

/-- Dimension bound for the reconstruction space. -/
theorem Results.period_rank (P T : ℕ) :
    Module.finrank ℝ (LinearMap.range (synthesis P T)) ≤ budget P :=
  LocalPrediction.period_rank P T

/-- The whole second-moment calculation needs just products of pairs. -/
theorem Results.square_test {ι : Type} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}  [Fintype ι] {X : Ω → ι → ℝ} (h : iso μ X) (c : ι → ℝ) :
    Integrable (fun ω => (∑ i, c i * X ω i)^2) μ ∧
    (∫ ω, (∑ i, c i * X ω i)^2 ∂μ) = ∑ i, (c i)^2 :=
  LocalPrediction.square_test h c

/-- Mean squared projection length equals rank. -/
theorem Results.energy_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin T)))
    (Y : Ω → EuclideanSpace ℝ (Fin T)) (h : iso μ (fun ω => (Y ω).ofLp)) :
    Integrable (fun ω => energy V (Y ω)) μ ∧
    (∫ ω, energy V (Y ω) ∂μ) = Module.finrank ℝ V :=
  LocalPrediction.energy_mean V Y h

/-- Improved bound for the mean proportion of exact grid points.
There is no independence hypothesis and no finite-support restriction on μ. -/
theorem Results.prediction_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ} [IsProbabilityMeasure μ] {a : Ω → ℕ → Bool} {P W N : ℕ}
    (Z : Ω → ℝ) (α : ℝ) (ha : 0 ≤ α) (hi : Integrable Z μ) (hz : ∀ ω, Z ω ≤ 1)
    (ht : 0 < T) (hp : 2^W ≤ P) (hn : P - 1 + T ≤ N)
    (hm : ∀ ω, α ≤ Z ω → memory (a ω) W N)
    (ho : iso μ (fun ω => (column (P-1) T (a ω)).ofLp)) :
    (∫ ω, Z ω ∂μ) ≤ α + (budget P : ℝ) / T :=
  LocalPrediction.prediction_bound Z α ha hi hz ht hp hn hm ho

/-- The probability conclusion for the prescribed-site test on a limiting law. -/
theorem Results.prescribed_site {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]  (N : ℕ) (hN : 0 < N) (α : ℝ) (d : ι → Ω → ℝ)
    (hi : ∀ i, Integrable (fun ω => predictorTest N (d i ω)) μ)
    (he : ∀ i, (∫ ω, predictorTest N (d i ω) ∂μ) ≤ 2*α)
    (hm : MeasurableSet {ω | ∃ i, d i ω ≤ 1/(2*N)}) :
    μ.real {ω | ∃ i, d i ω ≤ 1/(2*N)} ≤ 4 * Fintype.card ι * α :=
  LocalPrediction.prescribed_site N hN α d hi he hm

/-- Corollary 5.1, the exact finite matching identity. Greedy deletion works
even when the minority class is unknown. -/
theorem Results.match_errors {R C : Type} (S : Finset R) (a : R → Bool) (B : R → C) :
    ∃ M P, matching S a B M ∧ errors S a B P = M.card ∧ ∀ Q, M.card ≤ errors S a B Q :=
  LocalPrediction.match_errors S a B

/-- Compactness step of Corollary 5.2. The coordinate set may be uncountable.
The two disjoint compact sets can be the two central-sign slices of the support. -/
theorem Results.support_pair {I A : Type} [TopologicalSpace A] [T2Space A] (i : I)
    (S R : Set (I → A)) (hs : IsCompact S) (hr : IsCompact R)
    (hd : ∀ x ∈ S, ∀ y ∈ R, x i ≠ y i)
    (h : ∀ F : Finset I, ∃ x ∈ S, ∃ y ∈ R, ∀ j ∈ F, j ≠ i → x j = y j) :
    ∃ x ∈ S, ∃ y ∈ R, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j :=
  LocalPrediction.support_pair i S R hs hr hd h

/-- The two equal risks and the least mass of a balanced two-site law. -/
theorem Results.balanced_pair {a b d u : ℝ} (hn : a+b+d+u=1) (h0 : a+b=1/2) (h1 : a+d=1/2) :
    let r := a-b-d+u
    a = (1+r)/4 ∧ d = (1-r)/4 ∧ u = a ∧ b = d ∧
    min a d + min b u = risk r ∧ min a b + min d u = risk r ∧
    min (min a b) (min d u) = risk r / 2 :=
  LocalPrediction.balanced_pair hn h0 h1

/-- The event comparison from rearrangement implies the required call inequality.
The proof also works beyond the unit interval. -/
theorem Results.call_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → ℝ} (hc : Measurable c) (hi : Integrable c μ)
    (hr : ∀ E, MeasurableSet E → (∫ ω in E, c ω ∂μ) ≤ μ.real E - (μ.real E)^2) (b : ℝ) :
    Integrable (fun ω => call (c ω) b) μ ∧ (∫ ω, call (c ω) b ∂μ) ≤ (1-b)^2 / 4 :=
  LocalPrediction.call_bound hc hi hr b

/-- Theorem 1.3, mean bound for any law obeying the two call comparisons. -/
theorem Results.mean_risk {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → ℝ} (h : calls μ c) : 1/4 ≤ ∫ ω, risk (c ω) ∂μ :=
  LocalPrediction.mean_risk h

/-- Theorem 1.3, including equality at the threshold. Only the two calls
at the single strike 1-4t enter this estimate. -/
theorem Results.small_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → ℝ} (h : calls μ c) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4)
    (hm : MeasurableSet {ω | risk (c ω) ≤ t}) :
    μ.real {ω | risk (c ω) ≤ t} ≤ 4*t :=
  LocalPrediction.small_error h ht ht' hm

/-- Uniform explicit endpoint bound for functions in [0,2].
No regularity or periodicity of the cuts is needed. -/
theorem Results.child_cost {u v : ℕ} (hu : 0 < u) (hv : u ≤ v) (f : ℕ → ℝ)
    (hf : ∀ n, 0 < n → 0 ≤ f n ∧ f n ≤ 2) :
    harm u v (fun n => f (2*n) + f (2*n+1)) ≤ 2 * harm u v f + 4 + 2 / u :=
  LocalPrediction.child_cost hu hv f hf

/-- The dyadic identity only uses a constant sign upon doubling. -/
theorem Results.descendants {n : ℕ} {f : ℕ → ℝ} (hf : signs f) (hd : ∀ i, f (2*i) = f 2 * f i) (hn : 0 < n) :
    quartic f n * quartic f (2*n) * quartic f (2*n+1) = pair f n :=
  LocalPrediction.descendants hf hd hn

/-- Finite form of the first estimate in Proposition 6.1. The transfer to the
two-site estimate is explicit, including the endpoint and cut costs. -/
theorem Results.quartic_bound {u v : ℕ} {f s : ℕ → ℝ} (hf : signs f) (hd : ∀ i, f (2*i) = f 2 * f i)
    (hs : signs s) (hu : 0 < u) (hv : u ≤ v) :
    3 * score u v s (quartic f) ≤ score u v s (pair f) +
      2 * volume u v + boundary u v s + 4 + 2 / u :=
  LocalPrediction.quartic_bound hf hd hs hu hv

/-- The actual Liouville product. No limiting or block hypothesis is used. -/
theorem Results.liouville_bound {u v : ℕ} {s : ℕ → ℝ} (hs : signs s) (hu : 0 < u) (hv : u ≤ v) :
    3 * score u v s (quartic liouville) ≤ score u v s (pair liouville) +
      2 * volume u v + boundary u v s + 4 + 2 / u :=
  LocalPrediction.liouville_bound hs hu hv

/-- The unmatched mass when the visible product alone must be preserved. -/
theorem Results.product_loss (x y : ℝ) :
    (|x+y| + |x-y|)/2 = max |x| |y| :=
  LocalPrediction.product_loss x y

/-- A partition-free finite form. Even non-interval blocks are allowed,
with the price of their cuts explicitly recorded. -/
theorem Results.local_quartic {u v : ℕ} (b : ℕ → ℕ) (hu : 0 < u) (hv : u ≤ v) :
    3 * localSum u v b (quartic liouville) ≤ localSum u v b (pair liouville) +
      2 * volume u v + cutCost u v b + 4 + 2 / u :=
  LocalPrediction.local_quartic b hu hv

/-- Proposition 6.1 for Liouville, given the upper two-site estimate and
vanishing normalised cut cost. The conclusion is in eventual upper-bound form. -/
theorem Results.five_sixths (u v : ℕ → ℕ) (b : ℕ → ℕ → ℕ)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, u i ≤ v i)
    (hH : Tendsto (fun i => volume (u i) (v i)) atTop atTop)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      cutCost (u i) (v i) (b i) ≤ ε * volume (u i) (v i))
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      localSum (u i) (v i) (b i) (pair liouville) ≤ (1/2+ε) * volume (u i) (v i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      localSum (u i) (v i) (b i) (quartic liouville) ≤ (5/6+ε) * volume (u i) (v i) :=
  LocalPrediction.five_sixths u v b hu hv hH hc hp

end
end LocalPrediction
end
