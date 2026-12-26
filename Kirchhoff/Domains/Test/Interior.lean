module

public import Kirchhoff.Domains.Test.Green
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

/-!
# Identifying the interior differential operators

The closed gradient agrees almost everywhere with the ordinary gradient of
any representative smooth on the open set. The corresponding form Laplacian
agrees with the ordinary negative Laplacian. No smooth extension through the
boundary is used.
-/

noncomputable section

namespace Kirchhoff.Domains

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {f : Space d → ℝ}

namespace Test

theorem smooth_partial (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin d) :
    ContDiffOn ℝ ∞ (partialD i f) Ω :=
  (hf.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem smooth_negLap (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (negLap f) Ω :=
  (ContDiffOn.sum (s := Finset.univ) (f := fun i => partialD i (partialD i f))
    (fun i _ => smooth_partial hΩ (smooth_partial hΩ hf i) i)).neg

theorem integrable_mul (φ : Test Ω) (hΩ : IsOpen Ω) (hf : ContinuousOn f Ω) :
    Integrable (fun x => φ.f x * f x) :=
  ((φ.smooth.continuous.continuousOn.mul hf).continuous_of_tsupport_subset hΩ
    (tsupport_mul_subset_left.trans φ.inside)).integrable_of_hasCompactSupport
      (φ.compact.mul_right (f' := f))

private theorem integral_mul (φ : Test Ω) (g : Space d → ℝ) :
    ∫ x, φ.f x * g x ∂μ Ω = ∫ x, φ.f x * g x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (mt (@φ.inside x) hx), zero_mul]

/-- Interior integration by parts with only one compactly supported factor. -/
theorem by_parts_on (φ : Test Ω) (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin d) :
    ∫ x, φ.f x * partialD i f x ∂μ Ω = -∫ x, (φ.der i).f x * f x ∂μ Ω := by
  rw [φ.integral_mul, (φ.der i).integral_mul]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ.f) (g := f) (v := dir i)
    ((φ.der i).integrable_mul hΩ hf.continuousOn)
    (φ.integrable_mul hΩ (smooth_partial hΩ hf i).continuousOn)
    (φ.integrable_mul hΩ hf.continuousOn)
    (fun x _ => φ.smooth.differentiable (by simp) x)
    (fun _ hx => (hf.differentiableOn (by simp)).differentiableAt
      (hΩ.mem_nhds (φ.inside hx)))

end Test

/-- A scalar Lebesgue class identified against all tests has the indicated
continuous interior representative. -/
theorem ae_eq_of_inner_test (hΩ : IsOpen Ω) {u : H Ω} (hf : ContinuousOn f Ω)
    (hu : ∀ φ : Test Ω, ⟪u, φ.val⟫ = ∫ x, φ.f x * f x ∂μ Ω) :
    (u : Space d → ℝ) =ᵐ[μ Ω] f := by
  have hu' := ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hsub := hu'.sub (hf.locallyIntegrableOn hΩ.measurableSet)
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hsub (by
    intro g hg hc hi
    let φ : Test Ω := ⟨g, hg, hc, hi⟩
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    exact (integral_sub (φ.memLp.integrable_mul (Lp.memLp u))
      (φ.integrable_mul hΩ hf).integrableOn).trans
        (sub_eq_zero.mpr ((φ.inner_val u).symm.trans (hu φ))))
  filter_upwards [hz, ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx hmem
  exact sub_eq_zero.mp (hx hmem)

namespace V

theorem grad_ae (hΩ : IsOpen Ω) (u : V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) (i : Fin d) :
    (V.grad u i : Space d → ℝ) =ᵐ[μ Ω] partialD i f := by
  refine ae_eq_of_inner_test hΩ (Test.smooth_partial hΩ hf i).continuousOn fun φ => ?_
  rw [weak, (φ.der i).inner_val, φ.by_parts_on hΩ hf i]
  exact congrArg Neg.neg (integral_congr_ae (he.mono fun x hx => congrArg ((φ.der i).f x * ·) hx))

theorem energy_test_integral (hΩ : IsOpen Ω) (u : V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) (φ : Test Ω) :
    V.energy u φ.toV = ∫ x, φ.f x * negLap f x ∂μ Ω := by
  rw [V.energy, φ.grad_toV, PiLp.inner_apply]
  simp only [negLap, mul_neg, Finset.mul_sum, integral_neg]
  have hint (i : Fin d) : Integrable (fun x => φ.f x * partialD i (partialD i f) x) (μ Ω) :=
    (φ.integrable_mul hΩ (Test.smooth_partial hΩ (Test.smooth_partial hΩ hf i) i).continuousOn).integrableOn
  rw [integral_finsetSum _ (fun i _ => hint i), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪V.grad u i, (φ.der i).val⟫ = _
  rw [(φ.der i).inner_val, φ.by_parts_on hΩ (Test.smooth_partial hΩ hf i) i, neg_neg]
  exact integral_congr_ae ((grad_ae hΩ u hf he i).mono fun x hx => congrArg ((φ.der i).f x * ·) hx)

/-- The negative classical Laplacian of an interior smooth representative,
when square integrable, realizes the form operator. -/
theorem energy_of_negLap (hΩ : IsOpen Ω) (u : V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) {w : H Ω}
    (hw : (w : Space d → ℝ) =ᵐ[μ Ω] negLap f) (v : V Ω) :
    V.energy u v = ⟪w, V.val v⟫ := by
  refine (Test.denseRange_toV Ω).induction_on
    (p := fun z => V.energy u z = ⟪w, V.val z⟫) v ?_ ?_
  · exact isClosed_eq (continuous_const.inner (V.gradient Ω).continuous)
      (continuous_const.inner (V.proj Ω).continuous)
  · intro φ
    rw [energy_test_integral hΩ u hf he, φ.val_toV, φ.inner_val]
    exact integral_congr_ae (hw.symm.mono fun x hx => congrArg (φ.f x * ·) hx)

/-- Testing the form against compactly supported smooth functions suffices
to identify the operator in the interior. -/
theorem negLap_ae_of_test (hΩ : IsOpen Ω) (u : V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) {w : H Ω}
    (hw : ∀ φ : Test Ω, V.energy u φ.toV = ⟪w, φ.val⟫) :
    (w : Space d → ℝ) =ᵐ[μ Ω] negLap f := by
  refine ae_eq_of_inner_test hΩ (Test.smooth_negLap hΩ hf).continuousOn fun φ => ?_
  exact (hw φ).symm.trans (energy_test_integral hΩ u hf he φ)

theorem negLap_ae (hΩ : IsOpen Ω) (u : V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) {w : H Ω}
    (hw : ∀ v : V Ω, V.energy u v = ⟪w, V.val v⟫) :
    (w : Space d → ℝ) =ᵐ[μ Ω] negLap f :=
  negLap_ae_of_test hΩ u hf he fun φ => hw φ.toV

/-- Continuity of the right hand side upgrades the weak equation to a
pointwise equation throughout the open set. -/
theorem negLap_eq_on (hΩ : IsOpen Ω) (u : V Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (he : (V.val u : Space d → ℝ) =ᵐ[μ Ω] f) {w : H Ω}
    (hw : ∀ v : V Ω, V.energy u v = ⟪w, V.val v⟫) {g : Space d → ℝ}
    (hg : ContinuousOn g Ω) (hrep : (w : Space d → ℝ) =ᵐ[μ Ω] g) :
    EqOn (negLap f) g Ω :=
  Measure.eqOn_of_ae_eq ((negLap_ae hΩ u hf he hw).symm.trans hrep)
    (Test.smooth_negLap hΩ hf).continuousOn hg (by rw [hΩ.interior_eq]; exact subset_closure)

end V

end Kirchhoff.Domains
