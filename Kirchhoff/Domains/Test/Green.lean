module

public import Kirchhoff.Domains.Test.Density

@[expose] public section

/-!
# Green's identity and the first Dirichlet space

The coordinate integration by parts formula on smooth functions supported
inside the open set passes to the graph closure. This proves closability of
the gradient and identifies the form pairing with a test as the pairing
with its negative Laplacian.
-/

noncomputable section

namespace Kirchhoff.Domains

open Function
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)}

namespace V

/-- Each coordinate of the closed gradient is the distributional derivative
of the value projection. -/
theorem weak (u : V Ω) (φ : Test Ω) (i : Fin d) :
    ⟪V.grad u i, φ.val⟫ = -⟪V.val u, (φ.der i).val⟫ := by
  refine (Test.denseRange_toV Ω).induction_on
    (p := fun w => ⟪V.grad w i, φ.val⟫ = -⟪V.val w, (φ.der i).val⟫) u ?_ ?_
  · apply isClosed_eq
    · exact ((PiLp.continuous_apply _ _ i).comp (V.gradient Ω).continuous).inner
        continuous_const
    · exact ((V.proj Ω).continuous.inner continuous_const).neg
  · exact fun ψ => ψ.by_parts φ i

/-- Two elements of the Dirichlet graph with equal values have equal gradients.
This identifies the graph with a subspace of the scalar Lebesgue space. -/
theorem injective_proj (hΩ : IsOpen Ω) : Injective (V.proj Ω) := by
  intro u v huv
  change V.val u = V.val v at huv
  have hg : V.grad u = V.grad v := by
    apply PiLp.ext
    intro i
    apply sub_eq_zero.mp
    apply eq_zero_of_inner_test hΩ
    intro φ
    rw [inner_sub_left, weak, weak, huv, sub_self]
  exact Subtype.ext ((WithLp.ext_iff 2).mpr (Prod.ext huv hg))

/-- On compactly supported tests, the operator associated with the form
acts by the negative ordinary Laplacian. -/
theorem energy_test (u : V Ω) (φ : Test Ω) :
    V.energy u φ.toV = ⟪V.val u, φ.laplacian.val⟫ := by
  rw [V.energy, φ.grad_toV, PiLp.inner_apply, φ.laplacian_val, inner_neg_right, inner_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => weak u (φ.der i) i

end V

end Kirchhoff.Domains
