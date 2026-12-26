module

public import Kirchhoff.Domains.Quasimode.Distance
public import Kirchhoff.Domains.Quasimode.Residual
public import Kirchhoff.Domains.Spectrum.Basis
public import Kirchhoff.Domains.Test.Green

@[expose] public section

/-!
# Uniform frequency coverage of the Dirichlet spectrum

Green's identity identifies the spectral coefficients of each defect.
The paired real waves then yield one coverage radius for all real targets
above one. The proof works for every Dirichlet basis of the specified set.
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Quasimode Real
open scoped RealInnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} (B : DirichletBasis Ω)

theorem defect_coefficient (φ : Test Ω) (r : ℝ) (k : B.ι) :
    ⟪B.basis k, defect φ r⟫ = (B.ν k ^ 2 - r ^ 2) * ⟪B.basis k, φ.val⟫ := by
  have h := B.weak k φ.toV
  rw [V.energy_test, B.rep, φ.val_toV] at h
  rw [defect, inner_sub_right, inner_smul_right, h, sub_mul]

/-- Both estimates concern the same real, normalized eigenmode.
The radius may depend on the interior cutoff. -/
theorem eigenvalue_cover (hd : 0 < d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r →
      ∃ k, |B.ν k ^ 2 - r ^ 2| ≤ C * r ∧ |B.ν k - r| ≤ C := by
  obtain ⟨χ, hχ⟩ := exists_cutoff hΩ hne
  let i : Fin d := ⟨0, hd⟩
  refine cover B.basis (fun k => (B.pos k).le)
    (A := ‖χ.laplacian.val‖ ^ 2 + 4 * ‖(χ.der i).val‖ ^ 2) hχ ?_
  intro r hr
  exact ⟨_, _, _, _, mass χ i r, defect_bound χ i hr,
    B.defect_coefficient _ _, B.defect_coefficient _ _⟩

/-- All sufficiently high real frequencies lie within a fixed distance of
the square root of a Dirichlet eigenvalue. -/
theorem frequency_cover (hd : 0 < d) (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∃ k, |B.ν k - r| ≤ C := by
  obtain ⟨C, hC, h⟩ := B.eigenvalue_cover hd hΩ hne
  refine ⟨C, hC, fun r hr => ?_⟩
  obtain ⟨k, _, hk⟩ := h r hr
  exact ⟨k, hk⟩

end Kirchhoff.Domains.DirichletBasis
