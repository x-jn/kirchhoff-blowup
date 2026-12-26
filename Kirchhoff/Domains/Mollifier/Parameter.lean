module

public import Kirchhoff.Domains.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! # Differentiating an integral against a square-integrable function

The weight is independent of the parameter. A compact neighborhood in
parameter space and the compact closure of the domain give a common bound
on the derivatives of the kernel, without regularity of the weight.
-/

noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)}

theorem parameter_integral {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p : P} {K : Set P} (hp : K ∈ 𝓝 p) (hK : IsCompact K)
    (hb : Bornology.IsBounded Ω) (u : H Ω)
    {F : P → Space d → ℝ}
    (hF : ∀ q ∈ K, ∀ y, ContDiffAt ℝ 1 F.uncurry (q, y)) :
    ∃ D : P →L[ℝ] ℝ,
      HasFDerivAt (fun q => ∫ y, F q y * u y ∂μ Ω) D p ∧
      ∀ w, D w = ∫ y, fderiv ℝ (fun q => F q y) p w * u y ∂μ Ω := by
  let : IsFiniteMeasure (μ Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hpk : p ∈ K := mem_of_mem_nhds hp
  let L (q : P) (y : Space d) : P →L[ℝ] ℝ :=
    (fderiv ℝ F.uncurry (q, y)).comp (ContinuousLinearMap.inl ℝ P (Space d))
  have hL (q : P) (hq : q ∈ K) (y : Space d) :
      HasFDerivAt (fun t => F t y) (L q y) q := by
    have hf := ((hF q hq y).differentiableAt one_ne_zero).hasFDerivAt
    exact hf.comp q (hasFDerivAt_prodMk_left (𝕜 := ℝ) q y)
  have hcL (q : P) (hq : q ∈ K) (y : Space d) :
      ContinuousAt (Function.uncurry L) (q, y) :=
    ((hF q hq y).continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have hc (q : P) (hq : q ∈ K) : Continuous (F q) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hF q hq y).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hLp : Continuous (L p) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hcL p hpk y).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  have hLc : ContinuousOn L.uncurry (K ×ˢ closure Ω) :=
    fun z hz => (hcL z.1 hz.1 z.2).continuousWithinAt
  obtain ⟨C, hC⟩ := (hK.prod hb.isCompact_closure).exists_bound_of_continuousOn hLc
  have hu : Integrable (fun y => u y) (μ Ω) := (Lp.memLp u).integrable one_le_two
  have hmeas : ∀ᶠ q in 𝓝 p, AEStronglyMeasurable (fun y => F q y * u y) (μ Ω) := by
    filter_upwards [hp] with q hq
    exact (hc q hq).aestronglyMeasurable.mul hu.aestronglyMeasurable
  have hint : Integrable (fun y => F p y * u y) (μ Ω) := by
    obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
      (hc p hpk).continuousOn
    exact hu.bdd_mul (hc p hpk).aestronglyMeasurable
      (ae_restrict_of_ae_restrict_of_subset subset_closure
        (ae_restrict_of_forall_mem isClosed_closure.measurableSet hM))
  let G (q : P) (y : Space d) := u y • L q y
  have hg : AEStronglyMeasurable (G p) (μ Ω) :=
    hu.aestronglyMeasurable.smul hLp.aestronglyMeasurable
  have hbound : ∀ᵐ y ∂μ Ω, ∀ q ∈ K, ‖G q y‖ ≤ C * ‖u y‖ := by
    apply ae_restrict_of_ae_restrict_of_subset subset_closure
    apply ae_restrict_of_forall_mem isClosed_closure.measurableSet
    intro y hy q hq
    rw [show G q y = u y • L q y from rfl, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC (q, y) ⟨hq, hy⟩) (norm_nonneg _)
  have hgi : Integrable (G p) (μ Ω) :=
    (hu.norm.const_mul C).mono' hg (hbound.mono fun _ h => h p hpk)
  refine ⟨∫ y, G p y ∂μ Ω, ?_, ?_⟩
  · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := G)
      hp hmeas hint hg hbound (hu.norm.const_mul C)
      (.of_forall fun y q hq => (hL q hq y).mul_const (u y))
  · intro w
    rw [ContinuousLinearMap.integral_apply hgi]
    apply integral_congr_ae
    filter_upwards with y
    rw [(hL p hpk y).fderiv, mul_comm]
    rfl

end Kirchhoff.Domains.Embedding
