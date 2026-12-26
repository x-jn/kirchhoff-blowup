module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Finite-time blow-up for the unforced classical Kirchhoff equation

The interval results cover Theorem 1 and Theorems A, B and C.
The spectral criterion (Theorem 5) needs only an orthonormal family.
Theorem D starts from the geometry of a nonempty bounded open set.
The time, solution and weak terminal state in each statement are
fixed before the quantifier over positive real orders of divergence.

This is the independent statement file. The named theorem bodies are
deliberately left open for Comparator. Solution imports all proofs
separately. All mathematical definitions here have explicit bodies.
-/

@[expose] public section

noncomputable section

namespace Kirchhoff

open Set Filter MeasureTheory
open scoped Topology ContDiff

/-- A zero-based index enumerates the positive integer frequencies. -/
def freq (n : ℕ) : ℝ := (n : ℝ) + 1

/-- Normalized Dirichlet eigenfunction with eigenvalue `freq n ^ 2`. -/
def sine (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin (freq n * x)

/-- Real sine coefficient with respect to Lebesgue measure. -/
def coeff (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, f x * sine n x

/-- Coefficient of the spectral power `A^s f`. -/
def mode (s : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  freq n ^ (2 * s) * coeff f n

/-- Power domain for the positive Dirichlet Laplacian. -/
def InDomain (s : ℝ) (f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Ioo 0 Real.pi)) ∧
    Summable (fun n => mode s f n ^ 2)

/-- Squared norm of `A^s f`, used together with `InDomain s f`. -/
def normSq (s : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑' n, mode s f n ^ 2

/-- Differentiation in time is from the right at the initial time. -/
def velocity (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  derivWithin (fun r => u r x) (Ici 0) t

/-- Second time derivative. -/
def acceleration (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  velocity (velocity u) t x

/-- Positive Laplacian in the interior. The solution imposes zero endpoint values. -/
def laplacian (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv f) x

/-- Squared norm of the spatial derivative. -/
def strain (f : ℝ → ℝ) : ℝ :=
  ∫ x in Ioo 0 Real.pi, deriv f x ^ 2

/-- The conserved quantity uses the same spatial derivative as the equation. -/
def doubledEnergy (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Ioo 0 Real.pi, velocity u t x ^ 2) + strain (u t) + strain (u t) ^ 2 / 2

/-- Smoothness includes the initial time and both endpoints. The derivative and
integrability conditions make the meaning of every term of the equation explicit. -/
structure SmoothSolution (u : ℝ → ℝ → ℝ) (T : ℝ) (u₀ u₁ : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ Icc 0 Real.pi)
  initial : ∀ x ∈ Icc 0 Real.pi, u 0 x = u₀ x ∧ velocity u 0 x = u₁ x
  boundary : ∀ t ∈ Ico 0 T, u t 0 = 0 ∧ u t Real.pi = 0
  time : ∀ t ∈ Ico 0 T, ∀ x ∈ Icc 0 Real.pi,
    HasDerivWithinAt (fun r => u r x) (velocity u t x) (Ici 0) t ∧
    HasDerivWithinAt (fun r => velocity u r x) (acceleration u t x) (Ici 0) t
  space : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    HasDerivAt (u t) (deriv (u t) x) x ∧
    HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x
  integrable : ∀ t ∈ Ico 0 T,
    IntegrableOn (fun x => deriv (u t) x ^ 2) (Ioo 0 Real.pi) ∧
    IntegrableOn (fun x => velocity u t x ^ 2) (Ioo 0 Real.pi)
  equation : ∀ t ∈ Ico 0 T, ∀ x ∈ Ioo 0 Real.pi,
    acceleration u t x + (1 + strain (u t)) * laplacian (u t) x = 0

/-- Contribution to squared energy-space distance from the pair `(a,b)`.
Here `a` represents coefficients of the half-power of the limiting displacement. -/
def energyDiff (u : ℝ → ℝ → ℝ) (t : ℝ) (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (freq n * coeff (u t) n - a n) ^ 2 + (coeff (velocity u t) n - b n) ^ 2

/-- No strong left limit in the product of the half-power domain and real L². -/
def NoStrongTrace (u : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, Summable (fun n => a n ^ 2 + b n ^ 2) →
    (∀ t ∈ Ico 0 T, Summable (energyDiff u t a b)) ∧
    ¬ Tendsto (fun t => ∑' n, energyDiff u t a b n) (𝓝[<] T) (𝓝 0)

/-- One set of smooth data and one classical solution exhibit the full left-limit
divergence simultaneously for every strictly positive real exponent. -/
def ClassicalBlowup : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
    0 < T ∧
    (∀ k : ℕ, InDomain (k : ℝ) u₀ ∧ InDomain (k : ℝ) u₁) ∧
    SmoothSolution u T u₀ u₁ ∧
    (∀ t ∈ Ico 0 T, ∀ s : ℝ, 0 ≤ s → InDomain s (u t) ∧ InDomain s (velocity u t)) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0) ∧
    NoStrongTrace u T ∧
    ∀ σ : ℝ, 0 < σ →
      Tendsto (fun t => normSq (1 / 2 + σ) (u t) + normSq σ (velocity u t)) (𝓝[<] T) atTop

end Kirchhoff

/-- Let A be the positive Dirichlet Laplacian on (0, π). There are real
initial data in every nonnegative integer power domain of A and a smooth
solution of the unforced Kirchhoff equation for 0 ≤ t < T with finite T > 0.
If S denotes the integral of the squared spatial derivative, the coefficient
of A is 1 + S and the doubled energy is the squared L² norm of the velocity
plus S + S²/2. This energy stays constant.

The pair of displacement and velocity has no strong limit in the energy
space at T. For each positive real σ, the sum of the squared L² norms of
the powers of A of orders 1/2 + σ and σ applied to the respective components
tends to infinity as time approaches T from below. The same data, solution
and time work for all σ. The statement makes no claim about continuation
in weaker classes.

The separate Solution module supplies the proof of this statement. -/
theorem Kirchhoff.classical_blowup : Kirchhoff.ClassicalBlowup := by
  sorry

/-! ## Theorems A–C on the string -/

namespace Kirchhoff

/-- Real square-summable coefficients indexed from zero. -/
abbrev EnergySeq := lp (fun _ : ℕ => ℝ) 2

/-- A sine series with coefficients in normalized coordinates. -/
def sineSeries (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑' n, a n * sine n y

/-- Displacement from frequency-weighted coefficients. -/
def displacement (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  sineSeries (fun n => a n / freq n) y

end Kirchhoff

namespace Kirchhoff.Second
open Set Filter
open scoped Topology RealInnerProductSpace ContDiff

/-- Sine coordinates of the real space H₀¹ × L². -/
abbrev X := EnergySeq × EnergySeq

/-- Square of the energy norm. -/
def sq (z : X) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

/-- Distance for the energy norm. -/
def gap (z w : X) : ℝ := Real.sqrt (sq (z - w))

/-- Doubled energy for the fixed coefficient 1 + S. -/
def energy (z : X) : ℝ := ‖z.2‖ ^ 2 + ‖z.1‖ ^ 2 + (‖z.1‖ ^ 2) ^ 2 / 2

/-- A pair of finite sine sums, allowing zero coefficients. -/
def FiniteData (z : X) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, z.1 n = 0 ∧ z.2 n = 0

/-- Modal equation with one-sided derivatives at the endpoints. -/
def Equation (s : Set ℝ) (Z : ℝ → X) : Prop :=
  ∀ t ∈ s, ∀ n : ℕ,
    HasDerivWithinAt (fun r => (Z r).1 n) (freq n * (Z t).2 n) s t ∧
    HasDerivWithinAt (fun r => (Z r).2 n)
      (-freq n * (1 + ‖(Z t).1‖ ^ 2) * (Z t).1 n) s t

/-- A strongly continuous weak solution in its componentwise formulation. -/
structure Weak (T : ℝ) (Z : ℝ → X) : Prop where
  cont : ContinuousOn Z (Icc 0 T)
  ode : Equation (Icc 0 T) Z

/-- A finite trajectory on the entire real line. -/
structure Global (Z : ℝ → X) : Prop where
  fin : ∃ N : ℕ, ∀ t : ℝ, ∀ n ≥ N, (Z t).1 n = 0 ∧ (Z t).2 n = 0
  cont : Continuous Z
  ode : Equation univ Z
  conserved : ∀ t, energy (Z t) = energy (Z 0)

/-- Physical realization on every translated time strip. -/
def Physical (Z : ℝ → X) : Prop :=
  ∀ a T : ℝ, 0 < T →
    let u := fun t : ℝ => displacement (Z (a + t)).1
    SmoothSolution u T (displacement (Z a).1) (sineSeries (Z a).2) ∧
    ∀ t ∈ Ico 0 T, doubledEnergy u t = energy (Z (a + t)) ∧
      ∀ n, freq n * coeff (u t) n = (Z (a + t)).1 n ∧
        coeff (velocity u t) n = (Z (a + t)).2 n

/-- Vanishing outside the two physical frequencies 5m and 18m. -/
def Two (m : ℕ) (Z : ℝ → X) : Prop :=
  ∀ t : ℝ, ∀ n : ℕ, n + 1 ≠ 5*m → n + 1 ≠ 18*m →
    (Z t).1 n = 0 ∧ (Z t).2 n = 0

/-- Distance with a loss of s derivatives in each component. -/
def weakGap (s : ℝ) (z w : X) : ℝ :=
  Real.sqrt (∑' n : ℕ, freq n ^ (-2*s) *
    (((z - w).1 n)^2 + ((z - w).2 n)^2))

/-- Retain the first `j` positive physical frequencies, indexed from zero. -/
def truncSeq (j : ℕ) (x : EnergySeq) : EnergySeq :=
  ∑ n ∈ Finset.range j, lp.single (E := fun _ : ℕ => ℝ) 2 n (x n)

/-- Fourier projection of both components of the energy state. -/
def trunc (j : ℕ) (z : X) : X := (truncSeq j z.1, truncSeq j z.2)

/-- Squared modal contribution of the pair after applying the `k`-th
power of the Dirichlet Laplacian to displacement and velocity. -/
def weight (k : ℕ) (z : X) (n : ℕ) : ℝ :=
  (freq n ^ (2*k) * (z.1 n / freq n))^2 + (freq n ^ (2*k) * z.2 n)^2

/-- Convergence in all integer powers of the Dirichlet Laplacian. -/
def AllOrders (z : ℕ → X) (x : X) : Prop :=
  ∀ k : ℕ, (∀ j, Summable (weight k (z j - x))) ∧
    Tendsto (fun j => ∑' n, weight k (z j - x) n) atTop (𝓝 0)

/-- The quantitative defect concerns the squared distance. -/
def SampleLimit (B : ℝ) (p : X) (q : ℕ → X) : Prop :=
  Tendsto (fun j => toWeakSpace ℝ X (q j)) atTop (𝓝 (toWeakSpace ℝ X p)) ∧
  2000 ≤ 1 / (1 / 2000 - B) ∧
  1 / (1 / 2000 - B) ≤ liminf (fun j => sq (q j - p)) atTop ∧
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : X, ¬ Tendsto (fun j => q (φ j)) atTop (𝓝 w)

/-- Existence of exact approximants, with a limit independent of any
choice of weak solutions. The times may also approach from the right. -/
def Samples (T B : ℝ) (Y : ℝ → X) (p : X) (z : ℕ → X) : Prop :=
  (∃ Z : ℕ → ℝ → X, ∀ j, Global (Z j) ∧ Z j 0 = z j) ∧
  ∀ Z : ℕ → ℝ → X, (∀ j, Global (Z j) ∧ Z j 0 = z j) →
    (∀ j, Physical (Z j) ∧
      ∀ L : ℝ, 0 < L → Weak L (Z j) ∧
        ∀ V : ℝ → X, Weak L V → V 0 = z j → EqOn V (Z j) (Icc 0 L)) ∧
    (∀ τ ∈ Ioo 0 T, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ t ∈ Icc 0 τ,
      gap (Z j t) (Y t) < ε) ∧
    SampleLimit B p (fun j => Z j T) ∧
    ∀ r : ℕ → ℝ, (∀ j, 0 ≤ r j) → Tendsto r atTop (𝓝 T) →
      SampleLimit B p (fun j => Z j (r j))

/-- The universal assertion and its two canonical sequences of initial data. -/
def FiniteApproximation (T B : ℝ) (Y : ℝ → X) (p : X) : Prop :=
  (∀ z : ℕ → X, (∀ j, FiniteData (z j)) → Tendsto z atTop (𝓝 (Y 0)) →
    Samples T B Y p z) ∧
  (AllOrders (fun j => trunc j (Y 0)) (Y 0) ∧
    Tendsto (fun j => trunc j (Y 0)) atTop (𝓝 (Y 0)) ∧
    Samples T B Y p (fun j => trunc j (Y 0))) ∧
  ∃ a : ℕ → ℝ, (∀ j, 0 < a j) ∧ Tendsto a atTop (𝓝 1) ∧
    (∀ᶠ j in atTop, energy (a j • trunc j (Y 0)) = energy (Y 0)) ∧
    AllOrders (fun j => a j • trunc j (Y 0)) (Y 0) ∧
    Tendsto (fun j => a j • trunc j (Y 0)) atTop (𝓝 (Y 0)) ∧
    Samples T B Y p (fun j => a j • trunc j (Y 0))

/-- Strong continuity and the modal equations on each compact interval. -/
def GlobalWeak (V : ℝ → X) : Prop := ∀ L : ℝ, 0 < L → Weak L V

/-- An increase, when a continuation exists, occurs strictly before T. -/
def Obstruction (T : ℝ) (z : X) : Prop :=
  (¬ ∃ V : ℝ → X, Weak T V ∧ V 0 = z ∧ ∀ t ∈ Icc 0 T, energy (V t) ≤ energy z) ∧
  (¬ ∃ V : ℝ → X, GlobalWeak V ∧ V 0 = z ∧ ∀ t ≥ (0 : ℝ), energy (V t) = energy z) ∧
  (∀ V : ℝ → X, Weak T V → V 0 = z → ∃ t ∈ Ioo 0 T, energy z < energy (V t)) ∧
  ∀ V : ℝ → X, GlobalWeak V → V 0 = z → ∃ t ∈ Ioo 0 T, energy z < energy (V t)

/-- A single classical blow-up with smooth weak terminal trace supplies
both the approximating data and the obstruction to continuation. -/
def ApproximationAndObstruction : Prop :=
  ∃ (T : ℝ) (u₀ u₁ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (Y : ℝ → X)
      (B : ℝ) (f g : ℝ → ℝ) (p : X),
    0 < T ∧ SmoothSolution u T u₀ u₁ ∧
    (∀ k : ℕ, InDomain k u₀ ∧ InDomain k u₁) ∧
    (∀ t ∈ Ico 0 T, ∀ s : ℝ, InDomain s (u t) ∧ InDomain s (velocity u t)) ∧
    (∀ t ∈ Ico 0 T, doubledEnergy u t = doubledEnergy u 0) ∧ NoStrongTrace u T ∧
    (∀ σ : ℝ, 0 < σ → Tendsto (fun t => normSq (1 / 2 + σ) (u t) +
      normSq σ (velocity u t)) (𝓝[<] T) atTop) ∧
    (∀ n, (Y 0).1 n = freq n * coeff u₀ n ∧ (Y 0).2 n = coeff u₁ n) ∧
    (∀ t ∈ Ico 0 T, energy (Y t) = doubledEnergy u t ∧
      ∀ n, (Y t).1 n = freq n * coeff (u t) n ∧ (Y t).2 n = coeff (velocity u t) n) ∧
    B ∈ Icc (0 : ℝ) ((1 / 2000) / 2) ∧
    ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧ f 0 = 0 ∧ f Real.pi = 0 ∧
    g 0 = 0 ∧ g Real.pi = 0 ∧ (∀ s : ℝ, InDomain s f ∧ InDomain s g) ∧
    (∀ n, p.1 n = freq n * coeff f n ∧ p.2 n = coeff g n) ∧
    Tendsto (fun t => toWeakSpace ℝ X (Y t)) (𝓝[<] T) (𝓝 (toWeakSpace ℝ X p)) ∧
    ‖p.1‖ ^ 2 = B / (1 / 2000 - B) ∧
    energy (Y 0) - energy p = (1001 / 2000) / (1 / 2000 - B) ^ 2 ∧
    FiniteApproximation T B Y p ∧ Obstruction T (Y 0)

/-- The same constants work at every positive observation time and scale. -/
def Separation : Prop :=
  ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧
    ∀ T : ℝ, 0 < T → ∀ m : ℕ, 0 < m →
      ∃ Z W : ℝ → X, Global Z ∧ Global W ∧ Physical Z ∧ Physical W ∧
        Two m Z ∧ Two m W ∧ energy (Z 0) = 2002000 ∧ energy (W 0) = 2002000 ∧
        (∀ t : ℝ, t ≤ T → gap (Z t) (W t) ≤ C * Real.exp (-c * (m : ℝ) * (T-t))) ∧
        ∀ t : ℝ, T ≤ t → δ ≤ gap (Z t) (W t)

/-- Failure of uniform continuity at every fixed positive time. -/
def Nonuniform : Prop :=
  ∀ T : ℝ, 0 < T → ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η →
    ∃ (m : ℕ) (Z W : ℝ → X), 0 < m ∧ Global Z ∧ Global W ∧ Physical Z ∧ Physical W ∧
      Two m Z ∧ Two m W ∧ energy (Z 0) = 2002000 ∧ energy (W 0) = 2002000 ∧
      gap (Z 0) (W 0) < η ∧ ε ≤ gap (Z T) (W T)

/-- No positive Hölder exponent survives any fixed finite loss at the output. -/
def NoHolder : Prop :=
  ∀ T : ℝ, 0 < T → ∀ s : ℝ, 0 ≤ s → ∀ α : ℝ, 0 < α → ∀ L : ℝ, 0 < L →
    ∃ (m : ℕ) (Z W : ℝ → X), 0 < m ∧ Global Z ∧ Global W ∧ Physical Z ∧ Physical W ∧
      Two m Z ∧ Two m W ∧ energy (Z 0) = 2002000 ∧ energy (W 0) = 2002000 ∧
      L * (gap (Z 0) (W 0)) ^ α < weakGap s (Z T) (W T)

end Kirchhoff.Second

/-- Theorems A and B. One wave witnesses loss of compactness for exact
finite approximations and failure of strongly energy-continuous weak
continuation under the initial energy bound. -/
theorem Kirchhoff.approximation_and_obstruction : Kirchhoff.Second.ApproximationAndObstruction := by
  sorry

/-- Theorem C. The two-mode trajectories, failure of uniform continuity
and failure of Hölder estimates all concern the interval. -/
theorem Kirchhoff.two_mode_separation :
    Kirchhoff.Second.Separation ∧ Kirchhoff.Second.Nonuniform ∧ Kirchhoff.Second.NoHolder := by
  sorry

/-! ## The spectral criterion on a real Hilbert space -/

namespace Kirchhoff.RealModes
open Filter
open scoped Topology

/-- Two-sided bounds near the full left limit, for the squared higher norm. -/
def RateBounds (T σ : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ l > 0, ∃ h > 0, ∀ᶠ t in 𝓝[<] T,
    l * (Real.log (1 / (T - t)) ^ 2 / (T - t)) ^ (4 * σ) ≤ F t ∧
    F t ≤ h * (Real.log (1 / (T - t)) ^ 2 / (T - t)) ^ (4 * σ)

end Kirchhoff.RealModes

namespace Kirchhoff.RealModes.Hilbert

open Set Filter
open scoped Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Nonnegativity of the quadratic form on the operator graph. -/
def Positive (A : E →ₗ.[ℝ] E) : Prop :=
  ∀ x y : E, (x, y) ∈ A.graph → 0 ≤ ⟪y, x⟫_ℝ

/-- Smooth paths for u, its velocity v and their images a and b under A.
The coefficient uses the quadratic form ⟪Au,u⟫ in the original Hilbert space. -/
structure Solution (A : E →ₗ.[ℝ] E) (T : ℝ) (u v a b : ℝ → E) : Prop where
  smoothU : ContDiffOn ℝ ∞ u (Ico 0 T)
  smoothV : ContDiffOn ℝ ∞ v (Ico 0 T)
  smoothA : ContDiffOn ℝ ∞ a (Ico 0 T)
  smoothB : ContDiffOn ℝ ∞ b (Ico 0 T)
  Au : ∀ t ∈ Ico 0 T, (u t, a t) ∈ A.graph
  Av : ∀ t ∈ Ico 0 T, (v t, b t) ∈ A.graph
  du : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (v t) (Ici 0) t
  da : ∀ t ∈ Ico 0 T, HasDerivWithinAt a (b t) (Ici 0) t
  dv : ∀ t ∈ Ico 0 T, HasDerivWithinAt v (-(1 + ⟪a t, u t⟫_ℝ) • a t) (Ici 0) t

/-- Lengths of smooth operator-domain solutions with the specified initial data. -/
def lifespans (A : E →ₗ.[ℝ] E) (u₀ u₁ : E) : Set ℝ :=
  {T | 0 < T ∧ ∃ u v a b, Solution A T u v a b ∧ u 0 = u₀ ∧ v 0 = u₁}

end Kirchhoff.RealModes.Hilbert

namespace Kirchhoff.RealModes.Hilbert

open Set Filter
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The action of the s-th power on single positive eigenvectors of A. -/
def generator (A : E →ₗ.[ℝ] E) (s : ℝ) : Set (E × E) :=
  {z | ∃ r : ℝ, 0 < r ∧ (z.1, r ^ 2 • z.1) ∈ A.graph ∧ z.2 = r ^ (2 * s) • z.1}

/-- Graph of the power on the closed span of positive eigenvectors.
It is the closure of all finite linear combinations of these eigenpairs. -/
def powerGraph (A : E →ₗ.[ℝ] E) (s : ℝ) : Submodule ℝ (E × E) :=
  (Submodule.span ℝ (generator A s)).topologicalClosure

/-- The pair (x,y) lies in that graph, so the spectral power maps x to y. -/
def HasPower (A : E →ₗ.[ℝ] E) (s : ℝ) (x y : E) : Prop := (x, y) ∈ powerGraph A s

/-- All iterated applications are required in the actual graph of the operator. -/
def SmoothVector (A : E →ₗ.[ℝ] E) (x : E) : Prop :=
  ∃ z : ℕ → E, z 0 = x ∧ ∀ k, (z k, z (k+1)) ∈ A.graph

/-- All real powers, with the graph recursion displayed independently. -/
structure Powers (A : E →ₗ.[ℝ] E) (U : ℝ → E) : Prop where
  spectral : ∀ s, HasPower A s (U 0) (U s)
  step : ∀ s, (U s, U (s+1)) ∈ A.graph

end Kirchhoff.RealModes.Hilbert

namespace Kirchhoff.RealModes.Hilbert

open Set Filter
open scoped Topology ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Doubled energy for x equal to the square-root image of the displacement. -/
def doubled (x v : E) : ℝ := ‖v‖ ^ 2 + ‖x‖ ^ 2 + (‖x‖ ^ 2) ^ 2 / 2

/-- Squared norms at orders 1/2+σ and σ of displacement and velocity. -/
def higher (U V : ℝ → ℝ → E) (σ t : ℝ) : ℝ :=
  ‖U (1/2 + σ) t‖ ^ 2 + ‖V σ t‖ ^ 2

/-- The lifetime, data, path and trace are common to all real orders. -/
structure Profile (A : E →ₗ.[ℝ] E) (T : ℝ) (U V : ℝ → ℝ → E) (P Q : ℝ → E) : Prop where
  pos : 0 < T
  initial : SmoothVector A (U 0 0) ∧ SmoothVector A (V 0 0)
  solution : Solution A T (U 0) (V 0) (U 1) (V 1)
  powers : ∀ t ∈ Ico 0 T, Powers A (fun s => U s t) ∧ Powers A (fun s => V s t)
  smooth : ∀ s, ContDiffOn ℝ ∞ (U s) (Ico 0 T) ∧ ContDiffOn ℝ ∞ (V s) (Ico 0 T)
  derivative : ∀ s t, t ∈ Ico 0 T → HasDerivWithinAt (U s) (V s t) (Ici 0) t
  maximal : IsGreatest (lifespans A (U 0 0) (V 0 0)) T
  energy : ∀ t ∈ Ico 0 T, doubled (U (1/2) t) (V 0 t) = doubled (U (1/2) 0) (V 0 0)
  terminal : Powers A P ∧ Powers A Q
  smoothTrace : SmoothVector A (P 0) ∧ SmoothVector A (Q 0)
  weakTrace : Tendsto (fun t => toWeakSpace ℝ _ ((U 0 t, U (1/2) t), V 0 t))
    (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ ((P 0, P (1/2)), Q 0)))
  gap : doubled (P (1/2)) (Q 0) < doubled (U (1/2) 0) (V 0 0)
  noLimit : ¬ ∃ x v : E, Tendsto (fun t => (U (1/2) t, V 0 t)) (𝓝[<] T) (𝓝 (x,v))
  noStrongSeq : ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝[<] T) → ∀ z : E × E,
    ¬ Tendsto (fun n => (U (1/2) (τ n), V 0 (τ n))) atTop (𝓝 z)
  rate : ∀ σ : ℝ, 0 < σ → RateBounds T σ (higher U V σ)
  blowup : ∀ σ : ℝ, 0 < σ → Tendsto (higher U V σ) (𝓝[<] T) atTop

/-- A single maximal solution with all powered paths U,V and terminal profiles P,Q. -/
def Blowup (A : E →ₗ.[ℝ] E) : Prop := ∃ T U V P Q, Profile A T U V P Q

end Kirchhoff.RealModes.Hilbert

namespace Kirchhoff
open RealModes

/-- Abstract spectral theorem. Only an orthonormal family is needed. There
is no restriction on the spectral type of its orthogonal complement. -/
theorem spectral_blowup {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E →ₗ.[ℝ] E) (hA : IsSelfAdjoint A) (hpos : Hilbert.Positive A)
    (b : ι → E) (ν : ι → ℝ) (hon : Orthonormal ℝ b)
    (heig : ∀ i, 0 < ν i ∧ (b i, ν i ^ 2 • b i) ∈ A.graph)
    (cover : ∃ C > 0, ∃ r₀ > 0, ∀ r : ℝ, r₀ ≤ r → ∃ i, |ν i - r| ≤ C) :
    Hilbert.Blowup A := by
  sorry

end Kirchhoff

/-! ## Theorem D on a smooth bounded open set in Euclidean space -/

namespace Kirchhoff.Domains

open MeasureTheory Set
open scoped ContDiff

/-- Real Euclidean space of dimension d with its standard norm and volume. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The i-th unit coordinate vector. -/
def dir (i : Fin d) : Space d := EuclideanSpace.single i 1

/-- Coordinate derivative via the real Fréchet differential. -/
def partialD (i : Fin d) (f : Space d → ℝ) (x : Space d) : ℝ :=
  fderiv ℝ f x (dir i)

/-- Negative sum of the second coordinate derivatives in the open set. -/
def negLap (f : Space d → ℝ) (x : Space d) : ℝ :=
  -∑ i, partialD i (partialD i f) x

/-- The usual local regular defining function criterion for smooth boundary.
The sign convention chooses the positive side inside the domain. -/
def RegularBoundary (Ω : Set (Space d)) : Prop :=
  ∀ p ∈ frontier Ω, ∃ (U : Set (Space d)) (f : Space d → ℝ),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ f p = 0 ∧ fderiv ℝ f p ≠ 0 ∧
    ∀ x ∈ U, x ∈ Ω ↔ 0 < f x

/-- Lebesgue volume restricted to Ω. -/
abbrev μ (Ω : Set (Space d)) : Measure (Space d) := volume.restrict Ω
/-- Real L² for the restricted Lebesgue measure. -/
abbrev H (Ω : Set (Space d)) := Lp ℝ 2 (μ Ω)
/-- Square-integrable vector fields with the sum-of-squares norm. -/
abbrev Grad (Ω : Set (Space d)) := PiLp 2 (fun _ : Fin d => H Ω)
/-- Hilbert product of the value and gradient spaces. -/
abbrev Pair (Ω : Set (Space d)) := WithLp 2 (H Ω × Grad Ω)

/-- Globally smooth real functions with compact support contained in Ω. -/
structure Test (Ω : Set (Space d)) where
  f : Space d → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ Ω

variable {Ω : Set (Space d)}

namespace Test

/-- A partial derivative, again a test function on Ω. -/
def der (φ : Test Ω) (i : Fin d) : Test Ω where
  f := partialD i φ.f
  smooth := (φ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  compact := φ.compact.fderiv_apply ℝ (dir i)
  inside := (tsupport_fderiv_apply_subset ℝ (dir i)).trans φ.inside

theorem memLp (φ : Test Ω) : MemLp φ.f 2 (μ Ω) :=
  (φ.smooth.continuous.memLp_of_hasCompactSupport (μ := volume) φ.compact).restrict _

theorem partial_memLp (φ : Test Ω) (i : Fin d) : MemLp (partialD i φ.f) 2 (μ Ω) :=
  (φ.der i).memLp

/-- The class of the test function in real L². -/
def val (φ : Test Ω) : H Ω := φ.memLp.toLp φ.f

/-- The L² vector of its coordinate derivatives. -/
def grad (φ : Test Ω) : Grad Ω := WithLp.toLp 2 (fun i => (φ.der i).val)

/-- The test function and its gradient, viewed in the graph norm. -/
def pair (φ : Test Ω) : Pair Ω := WithLp.toLp 2 (φ.val, φ.grad)

/-- Pointwise sum of two tests. -/
def plus (φ ψ : Test Ω) : Test Ω where
  f := φ.f + ψ.f
  smooth := φ.smooth.add ψ.smooth
  compact := φ.compact.add ψ.compact
  inside := (tsupport_add _ _).trans (union_subset φ.inside ψ.inside)

/-- Scalar multiple of a test. -/
def scale (a : ℝ) (φ : Test Ω) : Test Ω where
  f := a • φ.f
  smooth := contDiff_const.smul φ.smooth
  compact := φ.compact.smul_left (f := fun _ => a)
  inside := (tsupport_smul_subset_right (fun _ => a) φ.f).trans φ.inside

theorem pair_plus (φ ψ : Test Ω) : (φ.plus ψ).pair = φ.pair + ψ.pair := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (φ.memLp.toLp_add ψ.memLp) (PiLp.ext fun i => ?_)
  refine Eq.trans (b := ((φ.partial_memLp i).add (ψ.partial_memLp i)).toLp _)
    (MemLp.toLp_congr ((φ.plus ψ).partial_memLp i) _ ?_)
    ((φ.partial_memLp i).toLp_add (ψ.partial_memLp i))
  filter_upwards with x
  simp only [partialD, plus, fderiv_add (φ.smooth.differentiable (by simp) x)
    (ψ.smooth.differentiable (by simp) x), Pi.add_apply]
  rfl

theorem pair_scale (a : ℝ) (φ : Test Ω) : (φ.scale a).pair = a • φ.pair := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext (φ.memLp.toLp_const_smul a) (PiLp.ext fun i => ?_)
  refine Eq.trans (b := ((φ.partial_memLp i).const_smul a).toLp _)
    (MemLp.toLp_congr ((φ.scale a).partial_memLp i) _ ?_)
    ((φ.partial_memLp i).toLp_const_smul a)
  filter_upwards with x
  simp only [partialD, scale, fderiv_const_smul (φ.smooth.differentiable (by simp) x),
    Pi.smul_apply]
  rfl

end Test

/-- The graph of the gradient before completion. -/
def testGraph (Ω : Set (Space d)) : Submodule ℝ (Pair Ω) where
  carrier := range (Test.pair (Ω := Ω))
  zero_mem' := by
    let φ : Test Ω := ⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩
    exact ⟨φ.scale 0, by rw [Test.pair_scale, zero_smul]⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    exact ⟨φ.plus ψ, φ.pair_plus ψ⟩
  smul_mem' := by
    rintro a _ ⟨φ, rfl⟩
    exact ⟨φ.scale a, φ.pair_scale a⟩

/-- The Sobolev space with zero trace, with its full graph norm. -/
abbrev V (Ω : Set (Space d)) := ↥(testGraph Ω).topologicalClosure

namespace V

/-- Projection of a completed graph element onto its L² value. -/
def proj (Ω : Set (Space d)) : V Ω →L[ℝ] H Ω :=
  (WithLp.fstL 2 ℝ _ _).comp (testGraph Ω).topologicalClosure.subtypeL

/-- Projection onto its weak gradient. -/
def gradient (Ω : Set (Space d)) : V Ω →L[ℝ] Grad Ω :=
  (WithLp.sndL 2 ℝ _ _).comp (testGraph Ω).topologicalClosure.subtypeL

/-- The L² representative class of a Sobolev element. -/
def val (u : V Ω) := proj Ω u
/-- The weak gradient of a Sobolev element. -/
def grad (u : V Ω) := gradient Ω u
/-- The bilinear Dirichlet form, integrating the inner product of gradients. -/
def energy (u v : V Ω) := inner ℝ (grad u) (grad v)

end V

open scoped InnerProductSpace

/-- Dirichlet modes normalized in real Lebesgue space, with the positive
square roots of their eigenvalues. -/
structure DirichletBasis (Ω : Set (Space d)) where
  ι : Type
  basis : HilbertBasis ι ℝ (H Ω)
  ν : ι → ℝ
  pos : ∀ i, 0 < ν i
  mode : ι → V Ω
  rep : ∀ i, V.val (mode i) = basis i
  weak : ∀ i z, V.energy (mode i) z = ν i ^ 2 * ⟪basis i, V.val z⟫_ℝ

namespace DirichletBasis
variable (B : DirichletBasis Ω)

/-- Square summability of the coefficients after applying the spectral power. -/
def InDomain (s : ℝ) (u : H Ω) : Prop :=
  Summable (fun i => (B.ν i ^ (2 * s) * ⟪B.basis i, u⟫_ℝ) ^ 2)

/-- The s-th power in the real Dirichlet basis, used on its specified domain. -/
def applyPower (s : ℝ) (u : H Ω) : H Ω :=
  ∑' i, (B.ν i ^ (2 * s) * ⟪B.basis i, u⟫_ℝ) • B.basis i

end DirichletBasis

/-- The variational graph `f = -Δ_D u`, defined without choosing modes. -/
def IsDirichletImage (u f : H Ω) : Prop :=
  ∃ z : V Ω, V.val z = u ∧ ∀ v : V Ω, V.energy z v = ⟪f, V.val v⟫_ℝ

/-- The graph obtained by actual repeated application of the operator. -/
def DirichletIterate : ℕ → H Ω → H Ω → Prop
  | 0, u, f => u = f
  | n + 1, u, f => ∃ g, DirichletIterate n u g ∧ IsDirichletImage g f

/-- Smooth vectors for the positive Dirichlet Laplacian. -/
def DInfinity (u : H Ω) : Prop := ∀ k, ∃ f, DirichletIterate k u f

end Kirchhoff.Domains

namespace Kirchhoff.Domains

open Set MeasureTheory
open scoped Gradient ContDiff

variable {d : ℕ}

/-- Integral of the squared Euclidean gradient over Ω. -/
def strain (Ω : Set (Space d)) (f : Space d → ℝ) : ℝ :=
  ∫ x in Ω, ‖∇ f x‖ ^ 2

/-- Squared velocity norm plus strain and half the square of strain. -/
def doubledEnergy (Ω : Set (Space d)) (f g : Space d → ℝ) : ℝ :=
  (∫ x in Ω, g x ^ 2) + strain Ω f + (strain Ω f) ^ 2 / 2

/-- Joint smoothness on the half-open closed-domain cylinder, initial
values, zero boundary data and the unforced equation. Time derivatives at zero are right derivatives. -/
structure SmoothSolution (Ω : Set (Space d)) (u v : ℝ → Space d → ℝ)
    (T : ℝ) (u₀ u₁ : Space d → ℝ) : Prop where
  smoothU : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ closure Ω)
  smoothV : ContDiffOn ℝ ∞ (Function.uncurry v) (Ico 0 T ×ˢ closure Ω)
  initial : ∀ x ∈ closure Ω, u 0 x = u₀ x ∧ v 0 x = u₁ x
  boundary : ∀ t ∈ Ico 0 T, ∀ x ∈ frontier Ω, u t x = 0 ∧ v t x = 0
  time : ∀ t ∈ Ico 0 T, ∀ x ∈ closure Ω,
    HasDerivWithinAt (fun r => u r x) (v t x) (Ici 0) t
  equation : ∀ t ∈ Ico 0 T, ∀ x ∈ Ω,
    HasDerivWithinAt (fun r => v r x) (-(1 + strain Ω (u t)) * negLap (u t) x) (Ici 0) t

/-- Lengths of classical solutions for the given displacement and velocity. -/
def lifespans (Ω : Set (Space d)) (u₀ u₁ : Space d → ℝ) : Set ℝ :=
  {T | 0 < T ∧ ∃ u v, SmoothSolution Ω u v T u₀ u₁}

end Kirchhoff.Domains

namespace Kirchhoff.Domains

open Set Filter MeasureTheory RealModes
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)}

/-- Identify real functions with both components of their energy state. -/
def Represents (z : V Ω × H Ω) (f g : Space d → ℝ) : Prop :=
  (V.val z.1 : Space d → ℝ) =ᵐ[μ Ω] f ∧ (z.2 : Space d → ℝ) =ᵐ[μ Ω] g

/-- Both components are in the domains of every nonnegative integer power. -/
def SmoothData (z : V Ω × H Ω) : Prop :=
  DInfinity (V.val z.1) ∧ DInfinity z.2

/-- Squared Hilbert norms of the powered displacement and velocity. -/
def higher (B : DirichletBasis Ω) (σ : ℝ) (z : V Ω × H Ω) : ℝ :=
  ‖B.applyPower (1/2 + σ) (V.val z.1)‖ ^ 2 + ‖B.applyPower σ z.2‖ ^ 2

/-- All properties concern the same solution, time, initial data and trace. -/
structure Profile (Ω : Set (Space d)) (T : ℝ)
    (u v : ℝ → Space d → ℝ) (Z : ℝ → V Ω × H Ω)
    (p q : Space d → ℝ) (z : V Ω × H Ω) : Prop where
  pos : 0 < T
  initial : SmoothData (Z 0)
  solution : SmoothSolution Ω u v T (u 0) (v 0)
  states : ∀ t ∈ Ico 0 T, Represents (Z t) (u t) (v t) ∧ SmoothData (Z t)
  maximal : IsGreatest (lifespans Ω (u 0) (v 0)) T
  unique : ∀ (S : ℝ) (w y : ℝ → Space d → ℝ), SmoothSolution Ω w y S (u 0) (v 0) →
    ∀ t ∈ Ico 0 T, t ∈ Ico 0 S → ∀ x ∈ closure Ω, u t x = w t x ∧ v t x = y t x
  energy : ∀ t ∈ Ico 0 T, doubledEnergy Ω (u t) (v t) = doubledEnergy Ω (u 0) (v 0)
  smoothTrace : Represents z p q ∧ SmoothData z ∧
    ContDiffOn ℝ ∞ p (closure Ω) ∧ ContDiffOn ℝ ∞ q (closure Ω) ∧
    ∀ x ∈ frontier Ω, p x = 0 ∧ q x = 0
  weakTrace : Tendsto (fun t => toWeakSpace ℝ _ (Z t)) (𝓝[<] T) (𝓝 (toWeakSpace ℝ _ z))
  gap : doubledEnergy Ω p q < doubledEnergy Ω (u 0) (v 0)
  noLimit : ∀ w, ¬ Tendsto Z (𝓝[<] T) (𝓝 w)
  noStrongSeq : ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝[<] T) → ∀ w, ¬ Tendsto (Z ∘ τ) atTop (𝓝 w)
  domains : ∀ B : DirichletBasis Ω, ∀ t ∈ Ico 0 T, ∀ s : ℝ,
    B.InDomain s (V.val (Z t).1) ∧ B.InDomain s (Z t).2
  rate : ∀ B : DirichletBasis Ω, ∀ σ : ℝ, 0 < σ → RateBounds T σ (higher B σ ∘ Z)
  blowup : ∀ B : DirichletBasis Ω, ∀ σ : ℝ, 0 < σ →
    Tendsto (higher B σ ∘ Z) (𝓝[<] T) atTop

/-- Existence of a real Dirichlet basis and one solution for all exponents.
The basis is constructed from Ω, and the estimates hold in every such basis. -/
def Blowup (Ω : Set (Space d)) : Prop :=
  Nonempty (DirichletBasis Ω) ∧ ∃ T u v Z p q z, Profile Ω T u v Z p q z

end Kirchhoff.Domains

namespace Kirchhoff
open Domains
variable {d : ℕ} {Ω : Set (Space d)}

/-- Theorem D. Every nonempty smooth bounded open subset of real Euclidean
space in positive dimension admits unforced classical finite-time blow-up.
No spectral or analytic hypotheses are imposed on the set. -/
theorem domain_blowup (hd : 0 < d) (hne : Ω.Nonempty) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hreg : RegularBoundary Ω) : Domains.Blowup Ω := by
  sorry

end Kirchhoff
