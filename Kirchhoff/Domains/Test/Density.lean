module

public import Kirchhoff.Domains.Test.Calculus
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

/-!
# Test functions in the real Dirichlet space

Orthogonality to compactly supported smooth tests forces local vanishing on
the open set. Orthogonal complements then give density of the value projection
of the completed Dirichlet form. No regularity of the boundary is needed.
-/

noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Set Filter
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

/-- An element of the restricted Lebesgue space is determined by its action on
smooth functions supported compactly in the open set. -/
theorem eq_zero_of_inner_test (hΩ : IsOpen Ω) {u : H Ω}
    (hu : ∀ φ : Test Ω, ⟪u, φ.val⟫ = 0) : u = 0 := by
  have hu' := ((Lp.memLp u).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hu' (by
    intro g hg hc hi
    let φ : Test Ω := ⟨g, hg, hc, hi⟩
    exact (φ.inner_val u).symm.trans (hu φ))
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (μ Ω)).symm
  filter_upwards [hz, ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx hmem
  exact hx hmem

/-- The projection of the Dirichlet form domain has dense image in real
Lebesgue space, since its image contains the tests. -/
theorem V.dense_proj (hΩ : IsOpen Ω) : DenseRange (V.proj Ω) := by
  let W := (V.proj Ω).toLinearMap.range
  have hz : Wᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun u hu => eq_zero_of_inner_test hΩ (fun φ => ?_)
    exact (W.mem_orthogonal' u).mp hu φ.val ⟨φ.toV, φ.val_toV⟩
  change Dense (W : Set (H Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    ← Submodule.orthogonal_orthogonal_eq_closure, hz, Submodule.bot_orthogonal_eq_top]

/-- Real compactly supported smooth tests on the open set are dense in its
Lebesgue space. -/
theorem Test.denseRange_val (hΩ : IsOpen Ω) : DenseRange (Test.val (Ω := Ω)) :=
  (V.dense_proj hΩ).comp (Test.denseRange_toV Ω) (V.proj Ω).continuous

end Kirchhoff.Domains
