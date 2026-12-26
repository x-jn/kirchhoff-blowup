module

public import Kirchhoff.Second.WeakFormTesting
public import Kirchhoff.Second.PhysicalWeak
public import Kirchhoff.Second.Conclusions
public import Kirchhoff.PDE.Topology

@[expose] public section

/-!
# The variational identity on the Dirichlet energy space

The homeomorphism to Fourier coordinates identifies energy-space
curves in both directions. The testing identity uses the real Hilbert
space on the interval and the square root of the Dirichlet operator.
-/

noncomputable section
namespace Kirchhoff.Second

open Set Dirichlet
open scoped RealInnerProductSpace

variable {T : ℝ} {Z : ℝ → X} {V : ℝ → EnergySpace}

/-- A continuous curve in the Dirichlet energy space with strong velocity in L². -/
structure HilbertCurve (T : ℝ) (V : ℝ → EnergySpace) : Prop where
  cont : ContinuousOn V (Icc 0 T)
  time : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun r => (V r).1.val.1) (V t).2 (Icc 0 T) t

/-- The variational formulation for the real Dirichlet operator. -/
structure HilbertWeak (T : ℝ) (V : ℝ → EnergySpace) : Prop extends HilbertCurve T V where
  test : ∀ W : ℝ → EnergySpace, HilbertCurve T W → (W 0).1.val.1 = 0 → (W T).1.val.1 = 0 →
    (∫ r in (0 : ℝ)..T, ⟪(V r).2, (W r).2⟫) =
      ∫ r in (0 : ℝ)..T, (1 + ‖(V r).1.val.2‖ ^ 2) * ⟪(V r).1.val.2, (W r).1.val.2⟫

theorem unweight_coordinates (z : EnergySpace) :
    unweight (coordinates z).1 = sineBasis.repr z.1.val.1 := by
  refine lp.ext (funext fun n => ?_)
  change sineBasis.repr z.1.val.2 n / freq n = _
  rw [z.1.property n, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
    mul_div_cancel_left₀ _ (freq_pos n).ne']

theorem coordinates_fst_zero_iff (z : EnergySpace) :
    (coordinates z).1 = 0 ↔ z.1.val.1 = 0 := by
  constructor
  · intro h
    apply sineBasis.repr.injective
    rw [← unweight_coordinates, h, map_zero]
    exact unweightL.map_zero
  · intro h
    refine lp.ext (funext fun n => ?_)
    change sineBasis.repr z.1.val.2 n = 0
    rw [z.1.property n, h, map_zero]
    exact mul_zero _

private theorem repr_derivative_iff {t : ℝ} {v : ℝ → H} {w : H} :
    HasDerivWithinAt (fun r => sineBasis.repr (v r)) (sineBasis.repr w) (Icc 0 T) t ↔
      HasDerivWithinAt v w (Icc 0 T) t := by
  constructor
  · intro hd
    have h := sineBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      |>.comp_hasDerivWithinAt t hd
    change HasDerivWithinAt (fun r => sineBasis.repr.symm (sineBasis.repr (v r)))
      (sineBasis.repr.symm (sineBasis.repr w)) (Icc 0 T) t at h
    simpa only [LinearIsometryEquiv.symm_apply_apply] using h
  · exact fun hd =>
      sineBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
        |>.comp_hasDerivWithinAt t hd

theorem energyCurve_iff_hilbertCurve :
    EnergyCurve T (coordinates ∘ V) ↔ HilbertCurve T V := by
  constructor
  · intro h
    refine ⟨?_, fun t ht => repr_derivative_iff.mp ?_⟩
    · simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
        coordinates.symm.continuous.comp_continuousOn h.cont
    · simpa only [Function.comp_apply, unweight_coordinates] using! h.time t ht
  · intro h
    refine ⟨coordinates.continuous.comp_continuousOn h.cont, fun t ht => ?_⟩
    simp only [Function.comp_apply, unweight_coordinates]
    exact repr_derivative_iff.mpr (h.time t ht)

theorem variational_iff_hilbertWeak :
    Variational T (coordinates ∘ V) ↔ HilbertWeak T V := by
  constructor
  · intro h
    refine ⟨energyCurve_iff_hilbertCurve.mp h.toEnergyCurve, ?_⟩
    intro W hw h₀ h₁
    have ht := h.test (coordinates ∘ W) (energyCurve_iff_hilbertCurve.mpr hw)
      ((coordinates_fst_zero_iff _).mpr h₀) ((coordinates_fst_zero_iff _).mpr h₁)
    simpa only [Function.comp_apply, coordinates_apply, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map] using ht
  · intro h
    refine ⟨energyCurve_iff_hilbertCurve.mpr h.toHilbertCurve, ?_⟩
    intro Φ hΦ h₀ h₁
    let W := coordinates.symm ∘ Φ
    have he : coordinates ∘ W = Φ := funext fun _ => coordinates.apply_symm_apply _
    rw [← he] at hΦ h₀ h₁ ⊢
    have ht := h.test W (energyCurve_iff_hilbertCurve.mp hΦ)
      ((coordinates_fst_zero_iff _).mp h₀) ((coordinates_fst_zero_iff _).mp h₁)
    simpa only [Function.comp_apply, coordinates_apply, LinearIsometryEquiv.inner_map_map,
      LinearIsometryEquiv.norm_map] using ht

theorem weak_iff_hilbertWeak (hT : 0 < T) :
    Weak T (coordinates ∘ V) ↔ HilbertWeak T V :=
  (weak_iff_variational hT).trans variational_iff_hilbertWeak

theorem Weak.hilbertWeak (h : Weak T Z) (hT : 0 < T) :
    HilbertWeak T (coordinates.symm ∘ Z) := by
  apply (weak_iff_hilbertWeak hT).mp
  simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using h

/-- In particular every global finite-mode trajectory is a weak solution
in the Dirichlet Hilbert space on each compact time interval. -/
theorem Global.hilbertWeak (h : Global Z) (hT : 0 < T) :
    HilbertWeak T (coordinates.symm ∘ Z) :=
  (h.weak T).hilbertWeak hT

/-- The closed-interval obstruction applies to the variational identity
on the Dirichlet energy space, with an increase in the open interval. -/
theorem Obstruction.increase_hilbert {z : X} (h : Obstruction T z) (hT : 0 < T)
    (hv : HilbertWeak T V) (h₀ : V 0 = coordinates.symm z) :
    ∃ t ∈ Ioo 0 T, energy z < energy (coordinates (V t)) := by
  apply h.2.2.1 (coordinates ∘ V) ((weak_iff_hilbertWeak hT).mpr hv)
  rw [Function.comp_apply, h₀, Homeomorph.apply_symm_apply]

end Kirchhoff.Second
