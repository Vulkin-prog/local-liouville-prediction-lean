module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.ModEq
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Prediction on labelled blocks, fixed-gap matchings and projection counts

The independent statement file uses Mathlib only.
-/

open Finset Filter MeasureTheory Polynomial
open scoped Classical Topology
noncomputable section
namespace LocalPrediction
@[expose] public section

/-- A binary word indexed by the sites. -/
abbrev Word (ι : Type) := ι → Bool

/-- Set coordinates outside the selected sites to zero. -/
def keep {ι : Type} (G : Finset ι) (w : Word ι) : Word ι :=
  fun i => if i ∈ G then w i else false

/-- Change one coordinate. -/
def turn {ι : Type} (i : ι) (w : Word ι) : Word ι :=
  fun j => if j = i then !(w j) else w j

/-- Support of the projected set of words. -/
def project {ι : Type} (A : Finset (Word ι)) (G : Finset ι) :=
  A.image (keep G)

/-- Directions of available Hamming neighbours in B. -/
def dirs {ι : Type} (G : Finset ι) (B : Finset (Word ι)) (w : Word ι) :=
  G.filter fun i => turn i w ∈ B

/-- Double the contribution of the unique edge incident to a leaf. -/
def charge {ι : Type} (G : Finset ι) (B : Finset (Word ι)) (w : Word ι) (i : ι) : ℕ :=
  if i ∈ dirs G B w then if (dirs G B w).card = 1 then 2 else 1 else 0

/-- Projection hypotheses of Lemma 3.3, restricted to subsets of F. -/
def rich {ι : Type} (A : Finset (Word ι)) (F : Finset ι) :=
  (∀ G ⊆ F, G.card = 2 → 4 ≤ (project A G).card) ∧
  ∀ G ⊆ F, 2 ≤ G.card → ∀ w ∈ project A G, (dirs G (project A G) w).Nonempty

/-- Only one coordinate has changed at a given location. -/
def singleChange {ι α : Type} (d : ι → ℕ) (g : ι → ℕ → α) (w : ι → α) (t u : ℕ) :=
  ∃! j, g j (d j * t + u) ≠ w j

/-- All words at or above the mass threshold t. -/
def heavy {ι : Type} [Fintype ι] (p : Word ι → ℝ) (t : ℝ) :=
  univ.filter fun w => t ≤ p w

/-- Mass of a word in a projection, using zero padding. -/
def marginal {ι : Type} [Fintype ι] (p : Word ι → ℝ) (G : Finset ι) (w : Word ι) :=
  ∑ x, if keep G x = w then p x else 0

/-- A predictor at i has no access to the i-th bit. -/
def blind {ι : Type} (i : ι) (P : Word ι → Bool) :=
  ∀ x, P (turn i x) = P x

/-- Error of a prediction table on the law p. -/
def loss {ι : Type} [Fintype ι] (p : Word ι → ℝ) (i : ι) (P : Word ι → Bool) :=
  ∑ w, if P w = w i then 0 else p w

/-- Every single-site predictor has error strictly greater than e. -/
def unpredictable {ι : Type} [Fintype ι] (p : Word ι → ℝ) (e : ℝ) :=
  ∀ i P, blind i P → e < loss p i P

/-- Every bit value has marginal mass one half. -/
def fair {ι : Type} [Fintype ι] (p : Word ι → ℝ) :=
  ∀ i (a : Bool), (∑ x, if x i = a then p x else 0) = 1/((2:ℕ):ℝ)

/-- Every direction is represented by some full edge. -/
def allAxes {ι : Type} (A : Finset (Word ι)) :=
  ∀ i : ι, ∃ w ∈ A, turn i w ∈ A

/-- All two-site projections have at least four distinct words. -/
def squares {ι : Type} (A : Finset (Word ι)) :=
  ∀ G : Finset ι, G.card = 2 → 4 ≤ (project A G).card

/-- Total mass of all one-bit neighbours in the projection. -/
def adjacent {ι : Type} [Fintype ι] (p : Word ι → ℝ) (G : Finset ι) (w : Word ι) :=
  ∑ x, if ∃ i ∈ G, keep G x = turn i w then p x else 0

/-- Positive part used as a convex test in Proposition 3.2. -/
def defect {ι : Type} [Fintype ι] (p : Word ι → ℝ) (G : Finset ι) (w : Word ι) (N : ℝ) :=
  max (marginal p G w - N * adjacent p G w) 0

/-- Slope with one grid coordinate per visible site. -/
def slope {ι : Type} [Fintype ι] (c q : ι → ℤ) := ∑ i, c i * q i

/-- Move backwards along one grid axis. -/
def back {ι : Type} (q : ι → ℤ) (h : ℤ) (j : ι) :=
  fun i => q i - if i = j then h else 0

/-- Exact grid points, with the positions numbered from zero. -/
def exactPoints {ι Q : Type} [Fintype Q] (a : ℕ → Bool) (B : ℕ → Q → Word ι) (N : ℕ) :=
  univ.filter fun q => ∃ P : Word ι → Bool, ∀ x < N, a x = P (B x q)

/-- A corner theorem at a specified cardinality threshold.
The validity predicate records whether all points are inside the grid. -/
def corners {ι Q : Type} (R : Q → ℕ → ι → Q) (valid : Q → ℕ → Prop) (W M : ℕ) :=
  ∀ C : Finset Q, M ≤ C.card →
    ∃ q ∈ C, ∃ h, 0 < h ∧ h ≤ W ∧ valid q h ∧ ∀ j, R q h j ∈ C

/-- The preceding W bits determine the next bit throughout the sample. -/
def memory (a : ℕ → Bool) (W N : ℕ) := ∀ x y, W ≤ x → W ≤ y → x < N → y < N →
  (∀ h, 0 < h → h ≤ W → a (x-h) = a (y-h)) → a x = a y

/-- Equality on the residue classes of p on a final segment. -/
def repeats (a : ℕ → Bool) (s T p : ℕ) :=
  ∀ x < T, ∀ y < T, x % p = y % p → a (s+x) = a (s+y)

/-- The upper half of the candidate periods. -/
def periods (P : ℕ) := Ioc (P / 2) P

/-- All primitive orders up to P occur just once. -/
def annihilator (P : ℕ) : ℝ[X] := ∏ d ∈ Icc 1 P, cyclotomic d ℝ

/-- A smaller cost in the prediction theorem. -/
def budget (P : ℕ) := ∑ d ∈ Icc 1 P, Nat.totient d

/-- Linear functional with the specified monomial moments. -/
def moments (x : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := (basisMonomials ℝ).constr ℝ x

/-- Reconstruct T positions from the first budget P moments. -/
def synthesis (P T : ℕ) : (Fin (budget P) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin T) where
  toFun x := WithLp.toLp 2 fun i : Fin T =>
    ∑ j : Fin (budget P), ((X ^ i.val %ₘ annihilator P).coeff j.val) * x j
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum,mul_left_comm]

/-- Code a bit as a real sign. -/
def sign (x : Bool) : ℝ := if x then 1 else -1

/-- Column of signs beginning after s positions. -/
def column (s T : ℕ) (a : ℕ → Bool) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun i : Fin T => sign (a (s+i.val))

/-- Pairwise orthogonality and unit second moments. -/
def iso {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ι → ℝ) :=
  ∀ i j, Integrable (fun ω => X ω i * X ω j) μ ∧
    (∫ ω, X ω i * X ω j ∂μ) = if i = j then 1 else 0

/-- Squared norm of the orthogonal projection. -/
def energy {T : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin T)))
    (y : EuclideanSpace ℝ (Fin T)) :=
  ∑ i, (inner ℝ ((stdOrthonormalBasis ℝ V i : V) : EuclideanSpace ℝ (Fin T)) y)^2

/-- Add one constant column and align the other signs with the target bit. -/
def aligned {L : ℕ} (b : Bool) (x : Fin L → Bool) : Option (Fin L) → ℝ
  | none => 1
  | some i => if x i = b then 1 else -1

/-- The extra unit gained when L is even. -/
def bonus (L : ℕ) : ℝ := if Even L then 1 else 0

/-- The optimal denominator for centred orthogonal signs. -/
def runCost (L : ℕ) : ℝ := L + 1 + bonus L

/-- A nonnegative polynomial majorant of the event that the target run occurs. -/
def runTest {L : ℕ} (b : Bool) (x : Fin L → Bool) :=
  (((∑ i, aligned b x i)^2 - bonus L) / ((L:ℝ) + 1 - bonus L)) / runCost L

/-- Error under a balanced two-bit law with correlation c. -/
def risk (c : ℝ) := (1 - |c|)/((2:ℕ):ℝ)

/-- The upper tail call function. -/
def call (c b : ℝ) := max (c-b) 0

/-- Two families of one-sided inequalities. -/
def calls {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (c : Ω → ℝ) :=
  ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
    (Integrable (fun ω => call (c ω) b) μ ∧ (∫ ω, call (c ω) b ∂μ) ≤ (1-b)^2 / 4) ∧
    (Integrable (fun ω => call (-c ω) b) μ ∧ (∫ ω, call (-c ω) b ∂μ) ≤ (1-b)^2 / 4)

/-- Valid matching. Each pair is oriented from the zero bit to the one bit.
The context may include a block number as well as the visible signs. -/
def matching {R C : Type} (S : Finset R) (a : R → Bool) (B : R → C) (M : Finset (R × R)) :=
  (∀ q ∈ M, q.1 ∈ S ∧ q.2 ∈ S ∧ a q.1 = false ∧ a q.2 = true ∧ B q.1 = B q.2) ∧
  ∀ q ∈ M, ∀ z ∈ M, q.1 = z.1 ∨ q.2 = z.2 → q = z

/-- Unweighted loss in a block or a family of blocks. -/
def errors {R C : Type} (S : Finset R) (a : R → Bool) (B : R → C) (P : C → Bool) :=
  ∑ r ∈ S, if a r = P (B r) then 0 else (1:ℕ)

/-- Unnormalised harmonic weight on [u,v), with u=U+1 and v=V+1. -/
def harm (u v : ℕ) (f : ℕ → ℝ) := ∑ n ∈ Ico u v, f n / n

/-- Total harmonic mass of the window. -/
def volume (u v : ℕ) := harm u v (fun _ => 1)

/-- A sequence of signs on positive integers. -/
def signs (f : ℕ → ℝ) := ∀ n, 0 < n → |f n| = 1

/-- The arithmetic sequence in the paper. -/
def liouville (n : ℕ) : ℝ := ArithmeticFunction.liouville n

/-- Four specified affine forms. -/
def quartic (f : ℕ → ℝ) (n : ℕ) := f n * f (n+1) * f (3*n+1) * f (3*n+2)

/-- The two remaining signs. -/
def pair (f : ℕ → ℝ) (n : ℕ) := f (6*n+1) * f (6*n+5)

/-- Weighted local disagreement, with value two at an error. -/
def miss (s C : ℕ → ℝ) (n : ℕ) := 1 - s n * C n

/-- Signed value for a fixed choice of block orientations. -/
def score (u v : ℕ) (s C : ℕ → ℝ) := harm u v (fun n => s n * C n)

/-- Exact cost of changes between consecutive children. -/
def boundary (u v : ℕ) (s : ℕ → ℝ) := harm u v (fun n => |s (2*n) - s (2*n+1)|)

/-- Sum of the harmonic signed values with a common block label. -/
def cell (u v : ℕ) (b : ℕ → ℕ) (C : ℕ → ℝ) (j : ℕ) :=
  ∑ n ∈ Ico u v with b n = j, C n / n

/-- Absolute value is taken inside each block. -/
def localSum (u v : ℕ) (b : ℕ → ℕ) (C : ℕ → ℝ) :=
  ∑ j ∈ (Ico u v).image b, |cell u v b C j|

/-- Orient a block by the sign of its sum, consistently at ties. -/
def orient (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

/-- Sign attached to an integer, including the convention at unused labels. -/
def policy (u v : ℕ) (b : ℕ → ℕ) (C : ℕ → ℝ) (n : ℕ) :=
  orient (cell u v b C (b n))

/-- Cost of cuts in child coordinates. -/
def cutCost (u v : ℕ) (b : ℕ → ℕ) :=
  harm u v (fun n => if b (2*n) = b (2*n+1) then 0 else ((2:ℕ):ℝ))

/-- All projections on two or more sites, with a zero-padded word in each.
Each pair of a site set and a projected word has a single representative. -/
def tests (ι : Type) [Fintype ι] :=
  (univ : Finset (Finset ι × Word ι)).filter fun z =>
    2 ≤ z.1.card ∧ keep z.1 z.2 = z.2

/-- Normalised prescribed-word test at one layer. -/
def wordTest {ι : Type} [Fintype ι] (p : Word ι → ℝ) (τ n : ℕ → ℝ)
    (l : ℕ) (z : Finset ι × Word ι) :=
  ((2:ℕ):ℝ) * defect p z.1 z.2 (n l) / τ l

/-- Sum over all the projection tests at the k-2 layers. -/
def penalty {ι : Type} [Fintype ι] (p : Word ι → ℝ) (τ n : ℕ → ℝ) :=
  ∑ l ∈ range (Fintype.card ι - 2), ∑ z ∈ tests ι, wordTest p τ n l z

/-- Convex test for predicting a prescribed site. -/
def predictorTest (N : ℕ) (e : ℝ) := max (1-N*e) 0

/-- The harmonic cost of changing labels, including a possible last cut. -/
def seams (u v : ℕ) (b : ℕ → ℕ) :=
  harm u v (fun n => if b n=b (n+1) then 0 else 1)

/-- Admissible labelled windows. Labels may depend on the entire input,
may be reused and need not follow the order of the blocks. -/
def sparseSeams (U V : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :=
  (∀ᶠ i in atTop, 0<U i ∧ U i<V i) ∧ Tendsto (fun i => volume (U i) (V i)) atTop atTop ∧
  Tendsto (fun i => seams (U i) (V i) (B i) / volume (U i) (V i)) atTop (𝓝 0)

/-- A fixed bank, sampled at large spacings after an optional initial translation. -/
def bank (M : ℕ) (T : ℕ → ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range M, f (n+T i)

/-- The fair law on any finite binary alphabet. -/
def flat {ι : Type} [Fintype ι] (_ : Word ι) := ((2:ℝ)^Fintype.card ι)⁻¹

/-- One specified row of the signal. -/
def hit {ι : Type} (a : ℕ → Word ι) (w : Word ι) (n : ℕ) : ℝ := if a n=w then 1 else 0

/-- Total harmonic weight of one label. -/
def blockMass (u v : ℕ) (b : ℕ → ℕ) (j : ℕ) := cell u v b (fun _ => 1) j

/-- The empirical law on the sites bearing one label. -/
def blockLaw {ι : Type} (a : ℕ → Word ι) (u v : ℕ) (b : ℕ → ℕ) (j : ℕ) (w : Word ι) :=
  cell u v b (hit a w) j / blockMass u v b j

/-- Twice the total variation from independent fair signs. -/
def spread {ι : Type} [Fintype ι] (p : Word ι → ℝ) := ∑ w, |p w-flat w|

/-- Sample a label proportionally to its mass. -/
def sampleBlocks {ι : Type} (a : ℕ → Word ι) (u v : ℕ) (b : ℕ → ℕ)
    (g : (Word ι → ℝ) → ℝ) :=
  (∑ j∈(Ico u v).image b, blockMass u v b j * g (blockLaw a u v b j)) / volume u v

/-- Every row has translates with pairwise vanishing centred correlation.
The translations are chosen once and the number eventually used is finite. -/
def balancedRows {ι : Type} [Fintype ι] (U V : ℕ → ℕ) (a : ℕ → Word ι) :=
  ∀ w : Word ι, ∃ T : ℕ → ℕ, ∀ i j, i≠j → Tendsto (fun m =>
    harm (U m) (V m) (fun n =>
      (hit a w (n+T i)-flat w)*(hit a w (n+T j)-flat w)) / volume (U m) (V m))
    atTop (𝓝 0)

/-- A simultaneous failure, permitting both the site and the rule to vary.
The word test here also covers upward deviations. -/
def failure {ι : Type} [Fintype ι] (ε : ℝ) (p : Word ι → ℝ) : ℝ :=
  if (∃ w, ε ≤ |p w-flat w|) ∨ (∃ i P, blind i P ∧ ε ≤ |loss p i P-1/2|) then 1 else 0

/-- The arbitrary choice of signs on nonpositive arguments is retained. -/
def reads {ι : Type} (a : ℕ → Word ι) (A : ι → ℕ) (b : ι → ℤ) :=
  ∀ (n : ℕ) j, 0 < (A j:ℤ)*n+b j →
    (a n j=true ↔ ArithmeticFunction.liouville ((A j:ℤ)*n+b j).toNat=1)

/-- Fixed affine signs for nonnegative offsets. -/
def rows {ι : Type} (A C : ι → ℕ) (n : ℕ) (j : ι) : Bool :=
  decide (ArithmeticFunction.liouville (A j*n+C j)=1)

/-- One global harmonic hypothesis with no partitions or policies. -/
def globalWords (U V : ℕ → ℕ) :=
  ∀ (ι : Type) [Fintype ι] (A C : ι → ℕ), (∀ i, 0<A i) →
    (∀ i j, A i*C j=A j*C i → i=j) → ∀ w : Word ι,
      Tendsto (fun m => harm (U m) (V m) (hit (rows A C) w)/volume (U m) (V m))
        atTop (𝓝 (flat w))

/-- Fraction of mass usable as endpoints when every other coordinate stays fixed. -/
def strictMass {ι : Type} [Fintype ι] (p : Word ι → ℝ) (i : ι) :=
  ∑ w, min (p w) (p (turn i w))

/-- Worst choice of a hidden site. -/
def worstMass {ι : Type} [Fintype ι] [Nonempty ι] (p : Word ι → ℝ) :=
  univ.inf' univ_nonempty (strictMass p)

/-- Absolute bias of the product of all the signs. -/
def jointBias {ι : Type} [Fintype ι] (p : Word ι → ℝ) :=
  |∑ w, p w * ∏ i, sign (w i)|

/-- The unpartitioned ordinary counterpart, starting at one. -/
def prefixWords :=
  ∀ (ι : Type) [Fintype ι] (A C : ι → ℕ), (∀ i, 0<A i) →
    (∀ i j, A i*C j=A j*C i → i=j) → ∀ w : Word ι,
      Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, hit (rows A C) w n)/(N:ℝ))
        atTop (𝓝 (flat w))

/-- Two copies of the word with exactly one change. -/
def paired {ι : Type} (i : ι) (w : Word ι) (p : ι × Bool) :=
  if p.2 then turn i w p.1 else w p.1

/-- Candidate start positions after translating by S. The hidden bit is
always false at the first endpoint and true at the second. -/
def starts {ι : Type} (a : ℕ → Word ι) (i : ι) (S D N : ℕ) :=
  (Icc 1 N).filter fun n => a (n+S) i=false ∧ a (n+S+D)=turn i (a (n+S))

/-- Actual starts of the disjoint pairs in the positive prefix up to X. -/
def links {ι : Type} (a : ℕ → Word ι) (i : ι) (S D X : ℕ) :=
  (starts a i S D (X-(S+D))).image (·+S)

/-- Mean variation, simultaneous word and prediction estimates, and the
full weak limit in one conclusion. -/
theorem Results.local_laws {ι : Type} [Fintype ι] {A : ι → ℕ} {b : ι → ℤ} {a : ℕ → Word ι} {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ}  (hb : sparseSeams U V B) (hg : globalWords U V)
    (ha : ∀ i, 0<A i) (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) spread) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0<ε → Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) (failure ε))
      atTop (𝓝 0)) ∧
    ∀ g : (Word ι → ℝ) → ℝ, ContinuousAt g flat → ∀ M : ℝ, (∀ p, |g p|≤M) →
      Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) g) atTop (𝓝 (g flat)) := by sorry

/-- A single and a double copy of the list suffice. The initial translate
removes arbitrary exceptional values at nonpositive arguments. -/
theorem Results.pairwise_rows {ι : Type} [Fintype ι] {A : ι → ℕ} {b : ι → ℤ} {a : ℕ → Word ι} {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ}  (hb : sparseSeams U V B) (hg : globalWords U V)
    (ha : ∀ i, 0<A i) (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    balancedRows U V a := by sorry

/-- Convergence in mean total variation, with a factor two in the definition. -/
theorem Results.spread_limit {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}  (hb : sparseSeams U V B) (ha : balancedRows U V a) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) spread) atTop (𝓝 0) := by sorry

/-- Weak convergence to the point mass. The test need only be continuous
at the fair law. No subsequence or independence of the cuts is required. -/
theorem Results.test_limit {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}  (hb : sparseSeams U V B) (ha : balancedRows U V a)
    (g : (Word ι → ℝ) → ℝ) (hg : ContinuousAt g flat) (M : ℝ) (hm : ∀ p, |g p| ≤ M) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) g) atTop (𝓝 (g flat)) := by sorry

/-- The mass of blocks failing any one of the simultaneous tests tends to zero. -/
theorem Results.failure_limit {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}  (hb : sparseSeams U V B) (ha : balancedRows U V a) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) (failure ε)) atTop (𝓝 0) := by sorry

/-- All nonempty product biases vanish and the mean of the worst strict
matched fraction tends to one. The latter costs no relaxation of the context. -/
theorem Results.matching_limits {ι : Type} [Fintype ι] {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {a : ℕ → Word ι}  [Nonempty ι] (hb : sparseSeams U V B) (ha : balancedRows U V a) :
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) jointBias) atTop (𝓝 0) ∧
    Tendsto (fun m => sampleBlocks a (U m) (V m) (B m) worstMass) atTop (𝓝 1) := by sorry

/-- Even a table tailored to the label has error exactly one half under the fair law. -/
theorem Results.flat_error {ι : Type} [Fintype ι]  (i : ι) (P : Word ι → Bool) (hp : blind i P) :
    loss flat i P = 1/2 := by sorry

/-- Cost of requiring all other coordinates to remain fixed. -/
theorem Results.worst_cost {ι : Type} [Fintype ι]  [Nonempty ι] (p : Word ι → ℝ) :
    |worstMass p-1| ≤ 2*spread p := by sorry

/-- Any full product bias costs at most the distance in mass. -/
theorem Results.bias_cost {ι : Type} [Fintype ι]  [Nonempty ι] (p : Word ι → ℝ) : jointBias p ≤ spread p := by sorry

/-- A common fixed gap for every site. The matching at each site has exact
density 2^(-k-1), with a prescribed orientation and no collisions. -/
theorem Results.fixed_pairs {ι : Type} [Fintype ι] {A : ι → ℕ} {b : ι → ℤ} {a : ℕ → Word ι}
    (hg : prefixWords) (ha : ∀ i, 0<A i)
    (hs : ∀ i j, (A i:ℤ)*b j=(A j:ℤ)*b i → i=j) (hr : reads a A b) :
    ∃ S D : ℕ, 0<D ∧ ∀ i : ι, Tendsto
      (fun X : ℕ => ((links a i S D X).card:ℝ)/X) atTop (𝓝 (((2:ℝ)^Fintype.card ι)⁻¹/2)) := by sorry

/-- Endpoint validity, disjointness and the exact sign change. -/
theorem Results.links_correct {ι : Type} (a : ℕ → Word ι) (i : ι) (S D X : ℕ) :
    ∀ n ∈ links a i S D X, 1 ≤ n ∧ n+D ≤ X ∧ n+D ∉ links a i S D X ∧
      a n i=false ∧ a (n+D) i=true ∧ ∀ j, j≠i → a (n+D) j=a n j := by sorry

/-- Asymptotic decorrelation of a fixed bank of arbitrary size suffices,
even if a rule selects block labels after seeing every entry. -/
theorem Results.local_vanish {U V : ℕ → ℕ} {B : ℕ → ℕ → ℕ} {f : ℕ → ℝ}  (hb : sparseSeams U V B) (hf : ∀ n, 0<n → |f n| ≤ 1)
    (T : ℕ → ℕ)
    (hc : ∀ i j : ℕ, i≠j → Tendsto (fun m => harm (U m) (V m)
      (fun n => f (n+T i)*f (n+T j)) / volume (U m) (V m)) atTop (𝓝 0)) :
    Tendsto (fun m => localSum (U m) (V m) (B m) f / volume (U m) (V m)) atTop (𝓝 0) := by sorry

/-- A one-sided correlation bound suffices. There is no independence assumption
on the choice of the labels or on the choice of the predicting rule. -/
theorem Results.local_bank {u v M : ℕ} {f : ℕ → ℝ} {T : ℕ → ℕ}  (hu : 0<u) (hv : u≤v) (hM : 0<M) (hw : 0≤volume u v)
    (hf : ∀ n, 0<n → |f n| ≤ 1) (b : ℕ → ℕ)
    (hc : ∀ i∈range M, ∀ j∈range M, i≠j →
      harm u v (fun n => f (n+T i)*f (n+T j)) ≤ volume u v/M)
    {ε : ℝ} (he : 0<ε) (hm : 8 ≤ ε^2 * M)
    (hb : ∀ i∈range M, T i*(2/(u:ℝ) + 2*seams u v b) ≤ ε/2 * volume u v) :
    localSum u v b f ≤ ε*volume u v := by sorry

/-- A single modulus separates all original roots and all translates.
Its size is independent of the number of rows to be used. -/
theorem Results.spacing {ι : Type} [Fintype ι] {A C : ι → ℕ}  (ha : ∀ i, 0<A i) (hs : ∀ i j, A i*C j=A j*C i → i=j) :
    ∃ D : ℕ, 0<D ∧ ∀ i j t s, A i*(C j+A j*(D*s))=A j*(C i+A i*(D*t)) → i=j ∧ t=s := by sorry

/-- Add one to the observable before telescoping. The whole harmonic
translation error is then charged to the first site. -/
theorem Results.harm_translate {u v : ℕ} {f : ℕ → ℝ}  (hu : 0<u) (hv : u≤v) (hf : ∀ n, 0<n → |f n| ≤ 1) :
    harm u v f ≤ harm u v (fun n => f (n+1)) + 2/u := by sorry

/-- Single conditional test shared by the rectangle and exact prediction arguments. -/
theorem Results.conditional_test {Ω : Type} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}  {J : Type} [Fintype J] (m : MeasurableSpace Ω)
    (F Z : Ω → ℝ) (D : J → Ω → ℝ) (d : Ω → ℝ)
    (hf : Integrable F μ) (hz : Integrable Z μ) (hd : ∀ i, Integrable (D i) μ)
    (hn : ∀ ω, 0 ≤ Z ω) (ht : ∀ ω, F ω ≤ Z ω + ∑ i, D i ω)
    (he : ∀ i, μ[D i | m] =ᵐ[μ] d) :
    ∀ᵐ ω ∂μ, max (μ[F | m] ω - (Fintype.card J : ℝ) * d ω) 0 ≤ μ[Z | m] ω := by sorry

/-- Lemma 4.1 on one grid point, conditional on the invariant information.
A countable class of tables suffices. No measurable tie-breaking rule is needed. -/
theorem Results.exact_test {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}  [IsProbabilityMeasure μ] {I J : Type} [Countable I] [Fintype J]
    (hm : m ≤ m₀) (Z : Ω → ℝ) (D : I → J → Ω → ℝ) (d : I → Ω → ℝ) (e : Ω → ℝ)
    (hz : Integrable Z μ) (hd : ∀ i j, Integrable (D i j) μ) (hn : ∀ ω, 0 ≤ Z ω)
    (ht : ∀ i ω, 1 ≤ Z ω + ∑ j, D i j ω)
    (he : ∀ i j, μ[D i j | m] =ᵐ[μ] d i)
    (ho : ∀ᵐ ω ∂μ, ∃ i, d i ω = e ω) :
    (∫ ω, max (1 - (Fintype.card J : ℝ) * e ω) 0 ∂μ) ≤ ∫ ω, Z ω ∂μ := by sorry

/-- Conditional mean vanishes from pairwise orthogonality and equal conditional
means at each time. This gives the array part of Corollary 2.2. -/
theorem Results.balance {Ω : Type} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {μ : Measure Ω}  [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    (X : ℕ → Ω → ℝ) (C : Ω → ℝ) (hi : ∀ i, Integrable (X i) μ)
    (ho : iso μ (fun ω i => X i ω)) (he : ∀ i, μ[X i | m] =ᵐ[μ] C) :
    C =ᵐ[μ] 0 := by sorry

/-- Lemma 3.1. The alphabet may be arbitrary, and no last slope need equal D. -/
theorem Results.rectangle {ι : Type} {α : Type} {k D L : ℕ} {d : ι → ℕ} {g : ι → ℕ → α} {w : ι → α} [Fintype ι] (i₀ : ι) (hk : k = Fintype.card ι)
    (hd : ∀ i, d i ≤ D) (hin : Function.Injective d) (h0 : d i₀ = 0)
    (hr : ∀ i, ∀ t < k, ∀ u < D, g i (d i * t + u) = w i)
    (hn : ∀ t < k, ∀ u < L, ¬ singleChange d g w t u) :
    ∀ u < L, g i₀ u = w i₀ := by sorry

/-- The parity obstruction for even run lengths. -/
theorem Results.test_floor {L : ℕ} (b : Bool) (x : Fin L → Bool) :
    bonus L ≤ (∑ i, aligned b x i)^2 := by sorry

/-- The test costs are nonnegative. -/
theorem Results.test_nonneg {L : ℕ} (hl : 0 < L) (b : Bool) (x : Fin L → Bool) : 0 ≤ runTest b x := by sorry

/-- Every prescribed run has unit test cost. -/
theorem Results.test_fires {L : ℕ} (hl : 0 < L) {b : Bool} {x : Fin L → Bool} (hx : ∀ i, x i = b) :
    runTest b x = 1 := by sorry

/-- The expected cost is 1/(L+1) for odd L and 1/(L+2) for positive even L. -/
theorem Results.test_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℕ} [IsProbabilityMeasure μ] {b : Bool} {x : Ω → Fin L → Bool}
    (hl : 0 < L) (ho : iso μ (fun ω => aligned b (x ω))) :
    Integrable (fun ω => runTest b (x ω)) μ ∧
    (∫ ω, runTest b (x ω) ∂μ) = 1 / runCost L := by sorry

/-- Proposition 3.2 after the finite rectangle theorem and the convex transfer.
The tested event is one prescribed sign. Distinct runs need not be independent. -/
theorem Results.neighbour_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℕ} [IsProbabilityMeasure μ] {J : Type} [Fintype J] (b : Bool)
    (x : J → Ω → Fin L → Bool) (Z : Ω → ℝ) (α : ℝ) (ha : 0 ≤ α) (hi : Integrable Z μ)
    (hz : ∀ ω, Z ω ≤ 1) (hl : 0 < L)
    (hr : ∀ ω, α ≤ Z ω → ∃ j, ∀ i, x j ω i = b)
    (ho : ∀ j, iso μ (fun ω => aligned b (x j ω))) :
    (∫ ω, Z ω ∂μ) ≤ α + (Fintype.card J : ℝ) / runCost L := by sorry

/-- Every admissible projection has at least twice as many words as sites.
The proof counts local charges, without a cycle or forest argument. -/
theorem Results.support_bound {ι : Type} {A : Finset (Word ι)} {F : Finset ι} {G : Finset ι} (h : rich A F) (hG : G ⊆ F) (hg : 2 ≤ G.card) :
    2 * G.card ≤ (project A G).card := by sorry

/-- Lemma 3.3 for any finite list of sites. -/
theorem Results.graph {ι : Type} {A : Finset (Word ι)} {F : Finset ι}  (h : rich A F) (hf : 2 ≤ F.card) : 2 * F.card ≤ A.card := by sorry

/-- At small threshold, no missing direction is consistent with the risk bound. -/
theorem Results.axes_seed {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ} {t : ℝ} (hu : unpredictable p e) (ht : 0 ≤ t)
    (hc : 2 ^ Fintype.card ι * t ≤ e) : allAxes (heavy p t) := by sorry

/-- For fair bits, the error of the parity predictor is twice a specified cell. -/
theorem Results.parity_loss {ι : Type} [Fintype ι] {p : Word ι → ℝ} (hf : fair p) (i j : ι) (a b : Bool) :
    loss p i (fun x => if x j = b then !a else a) =
      2 * ∑ x, if x i = a ∧ x j = b then p x else 0 := by sorry

/-- Large prediction errors and balance force all pairs to be full. -/
theorem Results.squares_seed {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ} {t : ℝ} (hu : unpredictable p e) (hf : fair p) (ht : 0 ≤ t)
    (hc : 2 * (2 ^ Fintype.card ι * t) ≤ e) : squares (heavy p t) := by sorry

/-- Every deletion costs at least one word down to the last square. -/
theorem Results.seed_card {J : Type} {B : Finset (Word J)} {S : Finset J}
    (ha : allAxes B) (hs : squares B) (hn : 2 ≤ S.card) :
    S.card + 2 ≤ (project B S).card := by sorry

/-- An initial k+2 heavy words require just fairness and the prescribed-site bound. -/
theorem Results.initial_words {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ} {t : ℝ} (hu : unpredictable p e) (hf : fair p) (ht : 0 ≤ t)
    (hc : 2 * (2 ^ Fintype.card ι * t) ≤ e) (hk : 2 ≤ Fintype.card ι) :
    Fintype.card ι + 2 ≤ (heavy p t).card := by sorry

/-- If the heavy set stalls, the graph lemma applies. -/
theorem Results.grow {ι : Type} [Fintype ι] {p : Word ι → ℝ} {s t N : ℝ} (hp : ∀ x, 0 ≤ p x) (hk : 2 ≤ Fintype.card ι) (hs : 0 ≤ s) (hst : s ≤ t)
    (hN : 0 ≤ N) (hsq : squares (heavy p t))
    (hd : ∀ G : Finset ι, 2 ≤ G.card → ∀ w ∈ project (heavy p t) G,
      defect p G w N < t - N * (2 ^ Fintype.card ι * s)) :
    min (2 * Fintype.card ι) ((heavy p t).card + 1) ≤ (heavy p s).card := by sorry

/-- The quantitative core of Theorem 1.2 with a prediction seed.
Only k-2 layers of neighbour tests are needed. -/
theorem Results.coexist {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ}  (hp : ∀ x, 0 ≤ p x) (hf : fair p) (hu : unpredictable p e)
    (hk : 2 ≤ Fintype.card ι) (τ n : ℕ → ℝ) (ht : ∀ l, 0 ≤ τ l)
    (hm : Antitone τ) (hn : ∀ l, 0 ≤ n l)
    (he : 2 * (2 ^ Fintype.card ι * τ 0) ≤ e)
    (hd : ∀ l < Fintype.card ι - 2, ∀ G : Finset ι, 2 ≤ G.card →
      ∀ w ∈ project (heavy p (τ l)) G,
      defect p G w (n l) < τ l - n l * (2 ^ Fintype.card ι * τ (l+1))) :
    2 * Fintype.card ι ≤ (heavy p (τ (Fintype.card ι - 2))).card := by sorry

/-- If there are too few heavy words, some normalised test fires. -/
theorem Results.penalty_large {ι : Type} [Fintype ι] {p : Word ι → ℝ} {e : ℝ}  (hp : ∀ x, 0 ≤ p x) (hf : fair p) (hu : unpredictable p e)
    (hk : 2 ≤ Fintype.card ι) (τ n : ℕ → ℝ) (ht : ∀ l, 0 < τ l)
    (hm : Antitone τ) (hn : ∀ l, 0 ≤ n l)
    (he : 2 * (2 ^ Fintype.card ι * τ 0) ≤ e)
    (hs : ∀ l, n l * (2 ^ Fintype.card ι * τ (l+1)) ≤ τ l / 2)
    (hbad : (heavy p (τ (Fintype.card ι - 2))).card < 2 * Fintype.card ι) :
    1 ≤ penalty p τ n := by sorry

/-- Probability contribution of the projection tests, for arbitrary dependence. -/
theorem Results.penalty_mean {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}  (p : Ω → Word ι → ℝ) (τ n : ℕ → ℝ) (η : ℝ)
    (hi : ∀ l, ∀ z ∈ tests ι, Integrable (fun ω => wordTest (p ω) τ n l z) μ)
    (hb : ∀ l < Fintype.card ι - 2, ∀ z ∈ tests ι,
      (∫ ω, wordTest (p ω) τ n l z ∂μ) ≤ η) :
    (∫ ω, penalty (p ω) τ n ∂μ) ≤
      ((Fintype.card ι - 2 : ℕ):ℝ) * ((tests ι).card * η) := by sorry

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
      μ.real {ω | ¬ unpredictable (p ω) e} + ((Fintype.card ι - 2 : ℕ):ℝ) * ((tests ι).card * η) := by sorry

/-- The signed displacement identity works with slopes of either sign. -/
theorem Results.signed_shift {ι : Type} [Fintype ι]  (c d q : ι → ℤ) (D x h : ℤ) (j : ι) (hd : d j * c j = D) :
    D * x + d j * slope c (back q h j) = D * (x-h) + d j * slope c q := by sorry

/-- Lemma 4.2, with the finite corner guarantee as a hypothesis. -/
theorem Results.finite_past {ι : Type} [Fintype ι] {Q : Type} [Fintype Q] {a : ℕ → Bool} {B : ℕ → Q → Word ι} {W M N : ℕ} (R : Q → ℕ → ι → Q) (valid : Q → ℕ → Prop)
    (hr : ∀ q h, valid q h → ∀ j x, h ≤ x → x < N → B (x-h) q j = B x (R q h j) j)
    (hd : corners R valid W M)
    (hz : 4 ^ Fintype.card ι * M < (exactPoints a B N).card + 4 ^ Fintype.card ι) : memory a W N := by sorry

/-- The first P-1 positions suffice for the transient, and it suffices to
test periods strictly greater than P/2. -/
theorem Results.periodic_tail {a : ℕ → Bool} {W N P T : ℕ} (hm : memory a W N) (hp : 2^W ≤ P) (hn : P - 1 + T ≤ N) :
    ∃ m ∈ periods P, repeats a (P-1) T m := by sorry

/-- Degree is the summatory totient. -/
theorem Results.ann_degree (P : ℕ) : (annihilator P).natDegree = budget P := by sorry

/-- A common multiple of every period polynomial, without repeated roots. -/
theorem Results.ann_dvd {P p : ℕ} (hp : 0 < p) (hle : p ≤ P) : (X^p - 1) ∣ annihilator P := by sorry

/-- One linear reconstruction works for all periods up to P. -/
theorem Results.periodic_recovery {P p : ℕ} (hp : 0 < p) (hle : p ≤ P)
    (x : ℕ → ℝ) (h : ∀ i, x (i+p) = x i) (i : ℕ) :
    ∑ j : Fin (budget P), ((X^i %ₘ annihilator P).coeff j.val) * x j.val = x i := by sorry

/-- All short periodic sign strings lie in one subspace of rank at most
the summatory totient, including segments shorter than their period. -/
theorem Results.periodic_range {P p s T : ℕ} {a : ℕ → Bool} (hr : repeats a s T p) (hp : 0 < p) (hle : p ≤ P) :
    column s T a ∈ LinearMap.range (synthesis P T) := by sorry

/-- Dimension bound for the reconstruction space. -/
theorem Results.period_rank (P T : ℕ) :
    Module.finrank ℝ (LinearMap.range (synthesis P T)) ≤ budget P := by sorry

/-- The whole second-moment calculation needs just products of pairs. -/
theorem Results.square_test {ι : Type} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}  [Fintype ι] {X : Ω → ι → ℝ} (h : iso μ X) (c : ι → ℝ) :
    Integrable (fun ω => (∑ i, c i * X ω i)^2) μ ∧
    (∫ ω, (∑ i, c i * X ω i)^2 ∂μ) = ∑ i, (c i)^2 := by sorry

/-- Mean squared projection length equals rank. -/
theorem Results.energy_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin T)))
    (Y : Ω → EuclideanSpace ℝ (Fin T)) (h : iso μ (fun ω => (Y ω).ofLp)) :
    Integrable (fun ω => energy V (Y ω)) μ ∧
    (∫ ω, energy V (Y ω) ∂μ) = Module.finrank ℝ V := by sorry

/-- Improved bound for the mean proportion of exact grid points.
There is no independence hypothesis and no finite-support restriction on μ. -/
theorem Results.prediction_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ} [IsProbabilityMeasure μ] {a : Ω → ℕ → Bool} {P W N : ℕ}
    (Z : Ω → ℝ) (α : ℝ) (ha : 0 ≤ α) (hi : Integrable Z μ) (hz : ∀ ω, Z ω ≤ 1)
    (ht : 0 < T) (hp : 2^W ≤ P) (hn : P - 1 + T ≤ N)
    (hm : ∀ ω, α ≤ Z ω → memory (a ω) W N)
    (ho : iso μ (fun ω => (column (P-1) T (a ω)).ofLp)) :
    (∫ ω, Z ω ∂μ) ≤ α + (budget P : ℝ) / T := by sorry

/-- The probability conclusion for the prescribed-site test on a limiting law. -/
theorem Results.prescribed_site {ι : Type} [Fintype ι] {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]  (N : ℕ) (hN : 0 < N) (α : ℝ) (d : ι → Ω → ℝ)
    (hi : ∀ i, Integrable (fun ω => predictorTest N (d i ω)) μ)
    (he : ∀ i, (∫ ω, predictorTest N (d i ω) ∂μ) ≤ 2*α)
    (hm : MeasurableSet {ω | ∃ i, d i ω ≤ 1/(2*N)}) :
    μ.real {ω | ∃ i, d i ω ≤ 1/(2*N)} ≤ 4 * Fintype.card ι * α := by sorry

/-- Corollary 5.1, the exact finite matching identity. Greedy deletion works
even when the minority class is unknown. -/
theorem Results.match_errors {R C : Type} (S : Finset R) (a : R → Bool) (B : R → C) :
    ∃ M P, matching S a B M ∧ errors S a B P = M.card ∧ ∀ Q, M.card ≤ errors S a B Q := by sorry

/-- Compactness step of Corollary 5.2. The coordinate set may be uncountable.
The two disjoint compact sets can be the two central-sign slices of the support. -/
theorem Results.support_pair {I A : Type} [TopologicalSpace A] [T2Space A] (i : I)
    (S R : Set (I → A)) (hs : IsCompact S) (hr : IsCompact R)
    (hd : ∀ x ∈ S, ∀ y ∈ R, x i ≠ y i)
    (h : ∀ F : Finset I, ∃ x ∈ S, ∃ y ∈ R, ∀ j ∈ F, j ≠ i → x j = y j) :
    ∃ x ∈ S, ∃ y ∈ R, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j := by sorry

/-- The two equal risks and the least mass of a balanced two-site law. -/
theorem Results.balanced_pair {a b d u : ℝ} (hn : a+b+d+u=1) (h0 : a+b=1/2) (h1 : a+d=1/2) :
    let r := a-b-d+u
    a = (1+r)/4 ∧ d = (1-r)/4 ∧ u = a ∧ b = d ∧
    min a d + min b u = risk r ∧ min a b + min d u = risk r ∧
    min (min a b) (min d u) = risk r / 2 := by sorry

/-- The event comparison from rearrangement implies the required call inequality.
The proof also works beyond the unit interval. -/
theorem Results.call_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → ℝ} (hc : Measurable c) (hi : Integrable c μ)
    (hr : ∀ E, MeasurableSet E → (∫ ω in E, c ω ∂μ) ≤ μ.real E - (μ.real E)^2) (b : ℝ) :
    Integrable (fun ω => call (c ω) b) μ ∧ (∫ ω, call (c ω) b ∂μ) ≤ (1-b)^2 / 4 := by sorry

/-- Theorem 1.3, mean bound for any law obeying the two call comparisons. -/
theorem Results.mean_risk {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → ℝ} (h : calls μ c) : 1/4 ≤ ∫ ω, risk (c ω) ∂μ := by sorry

/-- Theorem 1.3, including equality at the threshold. Only the two calls
at the single strike 1-4t enter this estimate. -/
theorem Results.small_error {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {c : Ω → ℝ} (h : calls μ c) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4)
    (hm : MeasurableSet {ω | risk (c ω) ≤ t}) :
    μ.real {ω | risk (c ω) ≤ t} ≤ 4*t := by sorry

/-- Uniform explicit endpoint bound for functions in [0,2].
No regularity or periodicity of the cuts is needed. -/
theorem Results.child_cost {u v : ℕ} (hu : 0 < u) (hv : u ≤ v) (f : ℕ → ℝ)
    (hf : ∀ n, 0 < n → 0 ≤ f n ∧ f n ≤ 2) :
    harm u v (fun n => f (2*n) + f (2*n+1)) ≤ 2 * harm u v f + 4 + 2 / u := by sorry

/-- The dyadic identity only uses a constant sign upon doubling. -/
theorem Results.descendants {n : ℕ} {f : ℕ → ℝ} (hf : signs f) (hd : ∀ i, f (2*i) = f 2 * f i) (hn : 0 < n) :
    quartic f n * quartic f (2*n) * quartic f (2*n+1) = pair f n := by sorry

/-- Finite form of the first estimate in Proposition 6.1. The transfer to the
two-site estimate is explicit, including the endpoint and cut costs. -/
theorem Results.quartic_bound {u v : ℕ} {f s : ℕ → ℝ} (hf : signs f) (hd : ∀ i, f (2*i) = f 2 * f i)
    (hs : signs s) (hu : 0 < u) (hv : u ≤ v) :
    3 * score u v s (quartic f) ≤ score u v s (pair f) +
      2 * volume u v + boundary u v s + 4 + 2 / u := by sorry

/-- The actual Liouville product. No limiting or block hypothesis is used. -/
theorem Results.liouville_bound {u v : ℕ} {s : ℕ → ℝ} (hs : signs s) (hu : 0 < u) (hv : u ≤ v) :
    3 * score u v s (quartic liouville) ≤ score u v s (pair liouville) +
      2 * volume u v + boundary u v s + 4 + 2 / u := by sorry

/-- The unmatched mass when the visible product alone must be preserved. -/
theorem Results.product_loss (x y : ℝ) :
    (|x+y| + |x-y|)/2 = max |x| |y| := by sorry

/-- A partition-free finite form. Even non-interval blocks are allowed,
with the price of their cuts explicitly recorded. -/
theorem Results.local_quartic {u v : ℕ} (b : ℕ → ℕ) (hu : 0 < u) (hv : u ≤ v) :
    3 * localSum u v b (quartic liouville) ≤ localSum u v b (pair liouville) +
      2 * volume u v + cutCost u v b + 4 + 2 / u := by sorry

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
      localSum (u i) (v i) (b i) (quartic liouville) ≤ (5/6+ε) * volume (u i) (v i) := by sorry

end
end LocalPrediction
end
