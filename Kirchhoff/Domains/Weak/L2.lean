module

public import Kirchhoff.Domains.Weak.Basic
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section

/-!
# Local distributional representatives of square-integrable functions

The ambient measure in every pairing is Lebesgue measure restricted to the
original open set. Test functions in a smaller patch are automatically zero
off that patch. A multiplier continuous on the closure acts on the ambient
Hilbert space whenever the domain is bounded.
-/

noncomputable section

namespace Kirchhoff.Domains.Weak

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

variable {d : ℕ} {Ω : Set (Space d)} {a : Space d → ℝ}

theorem locallyIntegrable (U : Opens (Space d)) (f : H Ω) :
    LocallyIntegrableOn f U (μ Ω) :=
  ((Lp.memLp f).locallyIntegrable one_le_two).locallyIntegrableOn _

/-- Restrict an ambient function to the patch by duality on tests. -/
def ofL2 (U : Opens (Space d)) : H Ω →ₗ[ℝ] D U where
  toFun f := Distribution.ofFun U f (μ Ω) ⊤
  map_add' f g := by
    rw [← Distribution.ofFun_add (locallyIntegrable U f) (locallyIntegrable U g)]
    exact Distribution.ofFun_congr_ae (ae_restrict_of_ae (Lp.coeFn_add f g))
  map_smul' c f := by
    change Distribution.ofFun U (c • f : H Ω) (μ Ω) ⊤ =
      c • Distribution.ofFun U f (μ Ω) ⊤
    rw [← Distribution.ofFun_smul]
    exact Distribution.ofFun_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul c f))

theorem ofL2_apply (U : Opens (Space d)) (f : H Ω) (φ : 𝓓(U, ℝ)) :
    ofL2 U f φ = ∫ x, φ x * f x ∂μ Ω :=
  Distribution.ofFun_apply (locallyIntegrable U f)

theorem ofL2_congr (U : Opens (Space d)) {f g : H Ω}
    (h : ∀ᵐ x ∂μ Ω, x ∈ U → f x = g x) : ofL2 U f = ofL2 U g :=
  Distribution.ofFun_congr_ae ((ae_restrict_iff' U.isOpen.measurableSet).mpr h)

theorem ofL2_eq_iff (U : Opens (Space d)) {f g : H Ω} :
    ofL2 U f = ofL2 U g ↔ ∀ᵐ x ∂μ Ω, x ∈ U → f x = g x :=
  ⟨fun h => (ae_restrict_iff' U.isOpen.measurableSet).mp
    (Distribution.ofFun_injective (locallyIntegrable U f) (locallyIntegrable U g) h),
    ofL2_congr U⟩

theorem continuous_memLp_top (hb : Bornology.IsBounded Ω) (ha : Continuous a) :
    MemLp a ⊤ (μ Ω) := by
  obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn ha.continuousOn
  refine memLp_top_of_bound ha.aestronglyMeasurable C ?_
  apply ae_restrict_of_ae_restrict_of_subset (subset_closure (s := Ω))
  exact (ae_restrict_iff' isClosed_closure.measurableSet).mpr (.of_forall hC)

/-- Multiplication by a fixed smooth coefficient on the bounded set. -/
def multiplier (hb : Bornology.IsBounded Ω) (ha : ContDiff ℝ ∞ a) : H Ω →L[ℝ] H Ω :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (μ Ω) ⊤ 2 2
    ((continuous_memLp_top hb ha.continuous).toLp a)

theorem multiplier_coe_ae (hb : Bornology.IsBounded Ω) (ha : ContDiff ℝ ∞ a) (f : H Ω) :
    multiplier hb ha f =ᵐ[μ Ω] fun x => a x * f x := by
  have h := continuous_memLp_top hb ha.continuous
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (h.toLp a) f,
    h.coeFn_toLp] with x hfg hx
  exact hfg.trans (congrArg (fun c => c * f x) hx)

theorem mul_ofL2 (U : Opens (Space d)) (hb : Bornology.IsBounded Ω)
    (ha : ContDiff ℝ ∞ a) (f : H Ω) :
    mul a (ofL2 U f) = ofL2 U (multiplier hb ha f) := by
  ext φ
  rw [mul_apply, ofL2_apply, ofL2_apply, TestFunction.smulLeftCLM_apply ha]
  apply integral_congr_ae
  filter_upwards [multiplier_coe_ae hb ha f] with x hx
  rw [hx, smul_eq_mul, mul_comm (a x), mul_assoc]

end Kirchhoff.Domains.Weak
