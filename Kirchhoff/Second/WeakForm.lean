module

public import Kirchhoff.Second.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Strong time regularity from the componentwise weak equation

The displacement in the pivot Hilbert space is obtained by dividing each
energy coordinate by its frequency. Testing a vector-valued primitive
coordinate by coordinate identifies the derivative in the Hilbert norm
on the entire closed interval, including the one-sided endpoint derivatives.
-/

noncomputable section
namespace Kirchhoff.Second

open Filter Set MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

variable {Z : ℝ → X} {T t : ℝ}

/-- Inverse square root of the Dirichlet operator in spectral coordinates. -/
def unweight (x : EnergySeq) : EnergySeq :=
  ⟨fun n => x n / freq n, mem_energySeq_iff.mpr <|
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => by
      have h : 1 ≤ freq n := le_add_of_nonneg_left (Nat.cast_nonneg n)
      rw [div_pow]
      exact div_le_self (sq_nonneg _) (one_le_pow₀ h)) (EnergySeq.summable_sq x)⟩

@[simp] theorem unweight_apply (x : EnergySeq) (n : ℕ) :
    unweight x n = x n / freq n := rfl

/-- The scalar equations determine the Hilbert space primitive. -/
theorem integral_of_coordinate_derivatives {f g : ℝ → EnergySeq}
    (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (fun r => f r n) (g t n) (Icc 0 T) t)
    (ht : t ∈ Icc 0 T) :
    (∫ r in (0 : ℝ)..t, g r) = f t - f 0 := by
  have hs : Icc (0 : ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  apply lp.ext
  funext n
  let L := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n
  change L (∫ r in (0 : ℝ)..t, g r) = L (f t - f 0)
  rw [← L.intervalIntegral_comp_comm ((hg.mono hs).intervalIntegrable_of_Icc ht.1), L.map_sub]
  have hc : ContinuousOn (fun r => L (f r)) (Icc 0 T) :=
    fun r hr => (hd r hr n).continuousWithinAt
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hc.mono hs) ?_
    ((L.continuous.comp_continuousOn (hg.mono hs)).intervalIntegrable_of_Icc ht.1)
  intro r hr
  have h : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_le ht.2⟩
  exact (hd r (Ioo_subset_Icc_self h) n).hasDerivAt (Icc_mem_nhds h.1 h.2)

/-- A primitive on the closed interval, using continuity solely on that interval. -/
theorem integral_derivative_on {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {g : ℝ → F} (hg : ContinuousOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun y => ∫ r in (0 : ℝ)..y, g r) (g t) (Icc 0 T) t := by
  let p (r : ℝ) := max 0 (min r T)
  have hp : Continuous p := continuous_const.max (continuous_id.min continuous_const)
  have he (r : ℝ) (hr : r ∈ Icc 0 T) : p r = r := by
    exact (congrArg (max 0) (min_eq_left hr.2)).trans (max_eq_right hr.1)
  have hc := hg.comp_continuous hp
    (fun _ => ⟨le_max_left .., max_le (ht.1.trans ht.2) (min_le_right ..)⟩)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  rw [Function.comp_apply, he t ht] at hd
  refine hd.hasDerivWithinAt.congr_of_mem ?_ ht
  intro y hy
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hy.1]
  intro r hr
  rw [Function.comp_apply, he r (Icc_subset_Icc_right hy.2 hr)]

theorem derivative_of_coordinate_derivatives {f g : ℝ → EnergySeq}
    (hg : ContinuousOn g (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, ∀ n, HasDerivWithinAt (fun r => f r n) (g t n) (Icc 0 T) t)
    (ht : t ∈ Icc 0 T) : HasDerivWithinAt f (g t) (Icc 0 T) t := by
  refine ((integral_derivative_on hg ht).add_const (f 0)).congr_of_mem ?_ ht
  intro y hy
  rw [integral_of_coordinate_derivatives hg hd hy, sub_add_cancel]

theorem Weak.coordinate_derivative (h : Weak T Z) (ht : t ∈ Icc 0 T) (n : ℕ) :
    HasDerivWithinAt (fun r => unweight (Z r).1 n) ((Z t).2 n) (Icc 0 T) t := by
  have hn : freq n ≠ 0 := by unfold freq; positivity
  exact ((h.ode t ht n).1.div_const (freq n)).congr_deriv (mul_div_cancel_left₀ _ hn)

/-- In spectral coordinates the difference of the two displacements is
the Bochner integral of the continuous velocity. -/
theorem Weak.h_integral (h : Weak T Z) (ht : t ∈ Icc 0 T) :
    (∫ r in (0 : ℝ)..t, (Z r).2) = unweight (Z t).1 - unweight (Z 0).1 :=
  integral_of_coordinate_derivatives (f := fun r => unweight (Z r).1)
    h.cont.snd (fun _ hr => h.coordinate_derivative hr) ht

/-- The strong time derivative of the displacement in the pivot Hilbert space. -/
theorem Weak.h_derivative (h : Weak T Z) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => unweight (Z r).1) (Z t).2 (Icc 0 T) t :=
  derivative_of_coordinate_derivatives h.cont.snd (fun _ hr => h.coordinate_derivative hr) ht

/-- The scalar acceleration for the unweighted displacement. -/
theorem Weak.coordinate_acceleration (h : Weak T Z) (ht : t ∈ Icc 0 T) (n : ℕ) :
    HasDerivWithinAt (fun r => (Z r).2 n)
      (-(freq n) ^ 2 * (1 + ‖(Z t).1‖ ^ 2) * unweight (Z t).1 n) (Icc 0 T) t := by
  have hn : freq n ≠ 0 := by unfold freq; positivity
  apply (h.ode t ht n).2.congr_deriv
  rw [unweight_apply]
  field_simp

/-- Each modal coefficient satisfies the second-order equation everywhere
on the closed time interval, with one-sided derivatives at the endpoints. -/
theorem Weak.coordinate_equation (h : Weak T Z) (hT : 0 < T) (ht : t ∈ Icc 0 T) (n : ℕ) :
    derivWithin (derivWithin (fun r => unweight (Z r).1 n) (Icc 0 T)) (Icc 0 T) t +
      freq n ^ 2 * (1 + ‖(Z t).1‖ ^ 2) * unweight (Z t).1 n = 0 := by
  have hu := uniqueDiffOn_Icc hT
  have hd := (h.coordinate_acceleration ht n).congr_of_mem
    (f₁ := derivWithin (fun r => unweight (Z r).1 n) (Icc 0 T))
    (fun r hr => (h.coordinate_derivative hr n).derivWithin (hu r hr)) ht
  rw [hd.derivWithin (hu t ht)]
  ring

theorem Weak.h_C1 (h : Weak T Z) (hT : 0 < T) :
    ContDiffOn ℝ 1 (fun r => unweight (Z r).1) (Icc 0 T) := by
  have hu := uniqueDiffOn_Icc hT
  refine (contDiffOn_one_iff_derivWithin hu).mpr ⟨fun _ ht =>
    (h.h_derivative ht).differentiableWithinAt, ?_⟩
  exact h.cont.snd.congr fun r hr => (h.h_derivative hr).derivWithin (hu r hr)

theorem Weak.coordinate_C2 (h : Weak T Z) (hT : 0 < T) (n : ℕ) :
    ContDiffOn ℝ 2 (fun r => unweight (Z r).1 n) (Icc 0 T) := by
  have hu := uniqueDiffOn_Icc hT
  have hv : ContDiffOn ℝ 1 (fun r => (Z r).2 n) (Icc 0 T) := by
    refine (contDiffOn_one_iff_derivWithin hu).mpr ⟨fun _ ht =>
      (h.ode _ ht n).2.differentiableWithinAt, ?_⟩
    have hc : ContinuousOn (fun r => -freq n * (1 + ‖(Z r).1‖ ^ 2) * (Z r).1 n) (Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_const.add (h.cont.fst.norm.pow 2))).mul
        ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp_continuousOn h.cont.fst)
    exact hc.congr fun r hr => (h.ode r hr n).2.derivWithin (hu r hr)
  refine (contDiffOn_succ_iff_derivWithin (n := 1) hu).mpr ⟨fun _ ht =>
    (h.coordinate_derivative ht n).differentiableWithinAt, by simp, ?_⟩
  exact hv.congr fun r hr => (h.coordinate_derivative hr n).derivWithin (hu r hr)

/-- In these coordinates, applying the same inverse frequency weight to
the velocity gives the representative of the velocity in the dual of the
form domain. Its derivative only uses continuity in the energy norm. -/
theorem Weak.dual_derivative (h : Weak T Z) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r => unweight (Z r).2)
      ((-(1 + ‖(Z t).1‖ ^ 2)) • (Z t).1) (Icc 0 T) t := by
  apply derivative_of_coordinate_derivatives
    (g := fun r => (-(1 + ‖(Z r).1‖ ^ 2)) • (Z r).1)
    ((continuousOn_const.add (h.cont.fst.norm.pow 2)).neg.smul h.cont.fst) _ ht
  intro r hr n
  have hn : freq n ≠ 0 := by unfold freq; positivity
  apply ((h.ode r hr n).2.div_const (freq n)).congr_deriv
  change -freq n * (1 + ‖(Z r).1‖ ^ 2) * (Z r).1 n / freq n =
    -(1 + ‖(Z r).1‖ ^ 2) * (Z r).1 n
  field_simp

theorem inner_unweight (x y : EnergySeq) :
    ⟪x, unweight y⟫ = ⟪unweight x, y⟫ := by
  rw [← (lp.hasSum_inner (𝕜 := ℝ) x (unweight y)).tsum_eq,
      ← (lp.hasSum_inner (𝕜 := ℝ) (unweight x) y).tsum_eq]
  exact tsum_congr fun n => by simp only [Real.inner_apply, unweight_apply]; ring

end Kirchhoff.Second
