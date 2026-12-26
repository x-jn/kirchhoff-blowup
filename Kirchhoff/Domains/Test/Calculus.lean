module

public import Kirchhoff.Domains.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-!
# Calculus of real tests

The specified representatives identify the real inner product with an
ordinary integral. Compact support in the open set permits integration by
parts in the ambient Euclidean space.
-/

noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Set Filter Function
open scoped RealInnerProductSpace ContDiff

variable {d : ℕ} {Ω : Set (Space d)}

/-- Integrate against the specified representative of a test. -/
theorem Test.inner_val (φ : Test Ω) (u : H Ω) :
    ⟪u, φ.val⟫ = ∫ x, φ.f x * u x ∂μ Ω := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.val_ae] with x hx
  simp only [RCLike.inner_apply, hx, conj_trivial]

namespace Test

/-- A test may be integrated over the ambient Euclidean space without
introducing a boundary term. -/
theorem inner_test (φ ψ : Test Ω) :
    ⟪φ.val, ψ.val⟫ = ∫ x, ψ.f x * φ.f x := by
  rw [ψ.inner_val]
  refine (integral_congr_ae (μ := μ Ω) (g := fun x => ψ.f x * φ.f x) ?_).trans ?_
  · filter_upwards [φ.val_ae] with x hx
    rw [hx]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@ψ.inside x) hx), zero_mul]

theorem by_parts (φ ψ : Test Ω) (i : Fin d) :
    ⟪(φ.der i).val, ψ.val⟫ = -⟪φ.val, (ψ.der i).val⟫ := by
  rw [inner_test, inner_test]
  have L (f g : Test Ω) : Integrable (fun x => f.f x * g.f x) :=
    (f.smooth.continuous.mul g.smooth.continuous).integrable_of_hasCompactSupport
      (f.compact.mul_right (f' := g.f))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := ψ.f) (g := φ.f) (v := dir i)
    (L (ψ.der i) φ) (L ψ (φ.der i)) (L ψ φ)
    (fun x _ => ψ.smooth.differentiable (by simp) x)
    (fun x _ => φ.smooth.differentiable (by simp) x)

theorem tsupport_negLap_subset (φ : Test Ω) : tsupport (negLap φ.f) ⊆ tsupport φ.f := by
  refine closure_minimal (support_subset_iff'.mpr ?_) (isClosed_tsupport _)
  intro x hx
  have hz (i : Fin d) : partialD i (partialD i φ.f) x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (fun h => tsupport_fderiv_apply_subset ℝ (dir i)
      (tsupport_fderiv_apply_subset ℝ (dir i) h)) hx)
  simp only [negLap, hz, Finset.sum_const_zero, neg_zero]

/-- The test obtained by applying the positive Laplacian. -/
def laplacian (φ : Test Ω) : Test Ω where
  f := negLap φ.f
  smooth := (ContDiff.sum (s := Finset.univ)
    (f := fun i => partialD i (partialD i φ.f))
    (fun i _ => ((φ.der i).der i).smooth)).neg
  compact := φ.compact.of_isClosed_subset (isClosed_tsupport _) φ.tsupport_negLap_subset
  inside := φ.tsupport_negLap_subset.trans φ.inside

theorem laplacian_val (φ : Test Ω) :
    φ.laplacian.val = -(∑ i, ((φ.der i).der i).val) := by
  apply Lp.ext
  have ha : ∀ᵐ x ∂μ Ω, ∀ i, ((φ.der i).der i).val x = partialD i (partialD i φ.f) x :=
    ae_all_iff.mpr (fun i => ((φ.der i).der i).val_ae)
  filter_upwards [φ.laplacian.val_ae, Lp.coeFn_neg (∑ i, ((φ.der i).der i).val),
    Lp.coeFn_finsetSum Finset.univ (fun i => ((φ.der i).der i).val), ha] with x hx hn hs h
  rw [hx, hn, Pi.neg_apply, hs, Finset.sum_apply]
  simp only [h]
  rfl

end Test

end Kirchhoff.Domains
