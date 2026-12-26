module

public import Kirchhoff.Domains.Test.Green
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section

/-!
# The zero extension

A compactly supported smooth function on Euclidean space can test the
zero extension of any element of the Dirichlet form domain. This second
integration by parts identity has no restriction on the test at the boundary.
-/

noncomputable section

namespace Kirchhoff.Domains

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

private theorem inner_toLp (u : H Ω) {g : Space d → ℝ} (hg : MemLp g 2 (μ Ω)) :
    ⟪u, hg.toLp g⟫ = ∫ x, u x * g x ∂μ Ω := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, hx, conj_trivial, mul_comm]

private theorem Test.inner_toLp (φ : Test Ω) {g : Space d → ℝ} (hg : MemLp g 2 (μ Ω)) :
    ⟪φ.val, hg.toLp g⟫ = ∫ x, φ.f x * g x := by
  rw [real_inner_comm, φ.inner_val]
  refine (integral_congr_ae (μ := μ Ω) (g := fun x => φ.f x * g x) ?_).trans ?_
  · filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  · apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (mt (@φ.inside x) hx), zero_mul]

/-- The gradient extends by zero with the function. The test need not vanish
on the boundary. -/
theorem V.weak_full (u : V Ω) {ψ : Space d → ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (i : Fin d) :
    ∫ x, V.val u x * partialD i ψ x ∂μ Ω = - ∫ x, V.grad u i x * ψ x ∂μ Ω := by
  let g : Test (univ : Set (Space d)) := ⟨ψ, hs, hc, subset_univ _⟩
  have hg : MemLp ψ 2 (μ Ω) := hs.continuous.memLp_of_hasCompactSupport hc
  have hd : MemLp (partialD i ψ) 2 (μ Ω) :=
    (g.der i).smooth.continuous.memLp_of_hasCompactSupport (g.der i).compact
  rw [← inner_toLp (V.val u) hd, ← inner_toLp (V.grad u i) hg]
  refine (Test.denseRange_toV Ω).induction_on
    (p := fun w => ⟪V.val w, hd.toLp _⟫ = -⟪V.grad w i, hg.toLp _⟫) u ?_ ?_
  · apply isClosed_eq
    · exact (V.proj Ω).continuous.inner continuous_const
    · exact (((PiLp.continuous_apply _ _ i).comp (V.gradient Ω).continuous).inner
        continuous_const).neg
  · intro φ
    change ⟪φ.val, hd.toLp _⟫ = -⟪(φ.der i).val, hg.toLp _⟫
    rw [φ.inner_toLp, (φ.der i).inner_toLp]
    let f : Test (univ : Set (Space d)) := ⟨φ.f, φ.smooth, φ.compact, subset_univ _⟩
    have h := g.by_parts f i
    rw [Test.inner_test, Test.inner_test] at h
    exact h

end Kirchhoff.Domains
