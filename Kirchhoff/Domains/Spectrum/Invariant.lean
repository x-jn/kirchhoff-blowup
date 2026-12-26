module

public import Kirchhoff.Domains.Spectrum.Graph

@[expose] public section

/-!
# Independence of the Dirichlet eigenbasis

The change of basis matrix is supported on pairs of equal frequencies.
Consequently every real spectral power has the same graph in every real
Dirichlet eigenbasis. No choice inside a multiple eigenspace matters.
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} (B C : DirichletBasis Ω)

theorem freq_eq_of_inner_ne_zero (i : B.ι) (j : C.ι)
    (h : ⟪B.basis i, C.basis j⟫_ℝ ≠ 0) : B.ν i = C.ν j := by
  have hs := (B.image_basis i).symmetric (C.image_basis j)
  rw [real_inner_smul_left, real_inner_smul_right] at hs
  have ht := congrArg Real.sqrt (mul_right_cancel₀ h hs)
  rwa [Real.sqrt_sq (B.pos i).le, Real.sqrt_sq (C.pos j).le] at ht

variable {s : ℝ} {u f : H Ω}

theorem transfer_image (h : B.IsPowerImage s u f) : C.IsPowerImage s u f := by
  intro i
  rw [← B.basis.tsum_inner_mul_inner (C.basis i) f,
    ← B.basis.tsum_inner_mul_inner (C.basis i) u, ← tsum_mul_left]
  apply tsum_congr
  intro j
  by_cases hij : ⟪C.basis i, B.basis j⟫_ℝ = 0
  · rw [hij, zero_mul, zero_mul, mul_zero]
  · rw [h j, C.freq_eq_of_inner_ne_zero B i j hij, mul_left_comm]

theorem power_image_congr : B.IsPowerImage s u f ↔ C.IsPowerImage s u f :=
  ⟨B.transfer_image C, C.transfer_image B⟩

theorem domain_congr : B.InDomain s u ↔ C.InDomain s u := by
  rw [B.inDomain_iff_exists, C.inDomain_iff_exists]
  exact exists_congr fun _ => B.power_image_congr C

theorem applyPower_congr (h : B.InDomain s u) :
    B.applyPower s u = C.applyPower s u :=
  (C.isPowerImage_iff.mp (B.transfer_image C (s := s) (u := u)
    (f := B.applyPower s u) (B.power_coeff h))).2.symm

end Kirchhoff.Domains.DirichletBasis
