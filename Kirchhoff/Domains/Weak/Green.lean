module

public import Kirchhoff.Domains.Weak.L2
public import Kirchhoff.Domains.Test.Green

@[expose] public section

/-!
# Local weak derivatives of Dirichlet eigenfunctions

We restrict the graph and the variational identity to arbitrary open patches.
The test functions vanish near the boundary, so no boundary regularity of an
eigenfunction is used to obtain the distributional equation.
-/

noncomputable section

namespace Kirchhoff.Domains.Weak

open MeasureTheory Set TopologicalSpace
open scoped Distributions RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} {U : Opens (Space d)}

def liftTest (hU : ↑U ⊆ Ω) (φ : 𝓓(U, ℝ)) : Test Ω :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hU⟩

theorem ofL2_test (hU : ↑U ⊆ Ω) (f : H Ω) (φ : 𝓓(U, ℝ)) :
    ofL2 U f φ = ⟪f, (liftTest hU φ).val⟫ := by
  rw [ofL2_apply, Test.inner_val]
  rfl

theorem der_ofL2_test (hU : ↑U ⊆ Ω) (f : H Ω) (i : Fin d) (φ : 𝓓(U, ℝ)) :
    der i (ofL2 U f) φ = -⟪f, ((liftTest hU φ).der i).val⟫ := by
  rw [der_apply, ofL2_apply, test_der, Test.inner_val]
  rfl

theorem ofL2_grad (hU : ↑U ⊆ Ω) (u : V Ω) (i : Fin d) :
    der i (ofL2 U (V.val u)) = ofL2 U (V.grad u i) := by
  ext φ
  rw [der_ofL2_test hU, ofL2_test hU, V.weak]

/-- The distributional Laplacian paired with a test is minus the form. -/
theorem ofL2_laplacian (hU : ↑U ⊆ Ω) (u : V Ω) (φ : 𝓓(U, ℝ)) :
    (∑ i, der i (der i (ofL2 U (V.val u)))) φ =
      -V.energy u (liftTest hU φ).toV := by
  let L : D U →ₗ[ℝ] ℝ := ⟨⟨fun T => T φ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  change L (∑ i, der i (der i (ofL2 U (V.val u)))) = _
  rw [map_sum, V.energy, Test.grad_toV, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ofL2_grad hU]
  exact der_ofL2_test hU (V.grad u i) i φ

/-- The weak Dirichlet eigenvalue equation on the patch, in distribution form. -/
theorem ofL2_eigen (hU : ↑U ⊆ Ω) {u : V Ω} {lam : ℝ}
    (he : ∀ z, V.energy u z = lam * V.mass u z) :
    (∑ i, der i (der i (ofL2 U (V.val u)))) = (-lam) • ofL2 U (V.val u) := by
  ext φ
  rw [ofL2_laplacian hU, he, V.mass, Test.val_toV, ← ofL2_test hU, ← neg_mul]
  rfl

end Kirchhoff.Domains.Weak
