module

public import Kirchhoff.Domains.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# A real Dirichlet eigenbasis

The modes belong to the completion of the test functions for the graph
norm. The weak equation uses the closed Dirichlet form on the whole of
that space. Indices retain multiplicities.
-/

noncomputable section

namespace Kirchhoff.Domains

open scoped InnerProductSpace

variable {d : ℕ}

namespace DirichletBasis

variable {Ω : Set (Space d)} (B : DirichletBasis Ω)

/-- The shifted form with a mode on the left. -/
theorem inner_mode (i : B.ι) (z : V Ω) :
    ⟪B.mode i, z⟫_ℝ = (1 + B.ν i ^ 2) * ⟪B.basis i, V.val z⟫_ℝ := by
  rw [V.inner_eq, V.mass, B.rep, B.weak, add_mul, one_mul]

theorem norm_sq_grad_mode (i : B.ι) : ‖V.grad (B.mode i)‖ ^ 2 = B.ν i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change V.energy (B.mode i) (B.mode i) = _
  rw [B.weak, B.rep, real_inner_self_eq_norm_sq, B.basis.orthonormal.1, one_pow, mul_one]

theorem norm_sq_mode (i : B.ι) : ‖B.mode i‖ ^ 2 = 1 + B.ν i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, B.inner_mode, B.rep, real_inner_self_eq_norm_sq,
    B.basis.orthonormal.1, one_pow, mul_one]

end DirichletBasis
end Kirchhoff.Domains
