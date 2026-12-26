module

public import Kirchhoff.Domains.Embedding.Definitions

@[expose] public section

/-! # An initial bound for one-sided averages

Only the norm of the constant majorant on the bounded domain enters the
estimate. In particular the bound is independent of the center, even when
it is outside the domain.
-/

noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set

variable {d : ℕ} {Ω : Set (Space d)}

theorem Kernel.bound (φ : Kernel d) (hb : Bornology.IsBounded Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : H Ω) (s : ℝ), 0 < s → ∀ x, |φ.avg u s x| ≤ C * ‖u‖ / s ^ d := by
  let : IsFiniteMeasure (μ Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨M, hM⟩ := φ.compact.exists_bound_of_continuous φ.smooth.continuous
  have hconst : MemLp (fun _ : Space d => M) 2 (μ Ω) := memLp_const M
  let c : H Ω := hconst.toLp _
  refine ⟨‖c‖, norm_nonneg _, ?_⟩
  intro u s hs x
  let k := fun y : Space d => φ.f (s⁻¹ • (y - x))
  have hk : Continuous k := φ.smooth.continuous.comp (by fun_prop)
  have hbound : ∀ᵐ y ∂μ Ω, ‖k y‖ ≤ ‖M‖ :=
    .of_forall fun y => (hM _).trans (le_abs_self M)
  have hmem : MemLp k 2 (μ Ω) := hconst.of_le hk.aestronglyMeasurable hbound
  let v : H Ω := hmem.toLp _
  have hv : ‖v‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hmem.coeFn_toLp, hconst.coeFn_toLp, hbound] with y hy hc hb'
    exact (congrArg norm hy).le.trans (hb'.trans (congrArg norm hc).ge)
  have hpair : φ.avg u s x = (s ^ d)⁻¹ * inner ℝ v u := by
    rw [Kernel.avg, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with y hy
    rw [Real.inner_apply, mul_assoc]
    exact congrArg (fun z => (s ^ d)⁻¹ * (z * u y)) hy.symm
  rw [hpair, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hs d)), ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right ((abs_real_inner_le_norm v u).trans
    (mul_le_mul_of_nonneg_right hv (norm_nonneg u))) (pow_pos hs d).le

end Kirchhoff.Domains.Embedding
