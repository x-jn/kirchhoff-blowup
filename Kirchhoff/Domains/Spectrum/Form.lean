module

public import Kirchhoff.Domains.Spectrum.Powers
public import Kirchhoff.Domains.Test.Green
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral characterization of the form domain

Renormalizing each mode by its full graph norm gives a Hilbert basis of
the form domain. Subtracting the ambient Parseval identity from the graph
identity recovers the gradient pairing. Synthesis in the graph basis proves
the converse inclusion for the square-root domain.
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open scoped InnerProductSpace

variable {d : ℕ} {Ω : Set (Space d)} (B : DirichletBasis Ω)

/-- Graph norm of a normalized eigenmode. -/
def scale (i : B.ι) : ℝ := √(1 + B.ν i ^ 2)

theorem scale_pos (i : B.ι) : 0 < B.scale i :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))

theorem sq_scale (i : B.ι) : B.scale i ^ 2 = 1 + B.ν i ^ 2 :=
  Real.sq_sqrt (add_nonneg zero_le_one (sq_nonneg _))

def unitMode (i : B.ι) : V Ω := (B.scale i)⁻¹ • B.mode i

theorem inner_unitMode (i : B.ι) (v : V Ω) :
    ⟪B.unitMode i, v⟫_ℝ = B.scale i * ⟪B.basis i, V.val v⟫_ℝ := by
  refine (real_inner_smul_left (B.mode i) v (B.scale i)⁻¹).trans ?_
  rw [B.inner_mode, ← B.sq_scale, sq,
    ← mul_assoc, inv_mul_cancel_left₀ (B.scale_pos i).ne']

theorem unitMode_orthonormal : Orthonormal ℝ B.unitMode := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [B.inner_unitMode, unitMode, V.val, map_smul, ← V.val, B.rep, real_inner_smul_right,
    (orthonormal_iff_ite.mp B.basis.orthonormal)]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, mul_one, mul_inv_cancel₀ (B.scale_pos i).ne']
  · rw [ite_eq_right h, mul_zero, mul_zero]

theorem unitMode_complete (ho : IsOpen Ω) :
    (Submodule.span ℝ (Set.range B.unitMode))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro z hz
  apply (Submodule.mem_bot ℝ).mpr
  apply V.injective_proj ho
  rw [map_zero]
  apply Coordinates.ext B.basis
  intro i
  have h : ⟪B.unitMode i, z⟫_ℝ = 0 := hz _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [B.inner_unitMode] at h
  rw [inner_zero_right]
  exact (mul_eq_zero.mp h).resolve_left (B.scale_pos i).ne'

/-- The form basis, with the same index set as the ambient basis. -/
def formBasis (ho : IsOpen Ω) : HilbertBasis B.ι ℝ (V Ω) :=
  HilbertBasis.mkOfOrthogonalEqBot B.unitMode_orthonormal (B.unitMode_complete ho)

theorem inner_formBasis (ho : IsOpen Ω) (i : B.ι) (v : V Ω) :
    ⟪B.formBasis ho i, v⟫_ℝ = B.scale i * ⟪B.basis i, V.val v⟫_ℝ := by
  rw [formBasis, HilbertBasis.coe_mkOfOrthogonalEqBot, B.inner_unitMode]

theorem form_parseval (ho : IsOpen Ω) (u v : V Ω) :
    HasSum (fun i => B.ν i ^ 2 * ⟪B.basis i, V.val u⟫_ℝ * ⟪B.basis i, V.val v⟫_ℝ)
      (V.energy u v) := by
  have h := ((B.formBasis ho).hasSum_inner_mul_inner u v).sub
    (B.basis.hasSum_inner_mul_inner (V.val u) (V.val v))
  rw [V.inner_eq, V.mass, add_sub_cancel_left] at h
  refine h.congr_fun fun i => ?_
  rw [← real_inner_comm u, B.inner_formBasis, B.inner_formBasis, ← real_inner_comm (V.val u),
    mul_mul_mul_comm (B.scale i), ← sq, B.sq_scale]
  ring

theorem gradient_parseval (ho : IsOpen Ω) (v : V Ω) :
    HasSum (fun i => (B.ν i * ⟪B.basis i, V.val v⟫_ℝ) ^ 2) (‖V.grad v‖ ^ 2) := by
  have h := B.form_parseval ho v v
  rw [V.energy, real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun i => ?_
  ring

theorem half_val (ho : IsOpen Ω) (v : V Ω) : B.InDomain (1/2) (V.val v) :=
  B.inDomain_half_iff.mpr (B.gradient_parseval ho v).summable

theorem norm_sq_half (ho : IsOpen Ω) (v : V Ω) :
    ‖B.applyPower (1/2) (V.val v)‖ ^ 2 = ‖V.grad v‖ ^ 2 := by
  rw [B.norm_sq_power (B.half_val ho v)]
  simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    using (B.gradient_parseval ho v).tsum_eq

/-- The exact square-root domain is the image of the graph of the
closed zero-boundary gradient. -/
theorem half_iff_exists_val (ho : IsOpen Ω) {u : H Ω} :
    B.InDomain (1/2) u ↔ ∃ v : V Ω, V.val v = u := by
  constructor
  · intro hu
    let a := fun i => B.scale i * ⟪B.basis i, u⟫_ℝ
    have ha : Summable (fun i => a i ^ 2) := by
      refine ((Coordinates.parseval B.basis u).summable.add (B.inDomain_half_iff.mp hu)).congr ?_
      intro i
      unfold a
      rw [mul_pow, mul_pow, B.sq_scale, add_mul, one_mul]
    refine ⟨∑' i, a i • B.formBasis ho i, Coordinates.ext B.basis ?_⟩
    intro i
    have h := Coordinates.inner_tsum (B.formBasis ho) ha i
    rw [B.inner_formBasis] at h
    exact mul_left_cancel₀ (B.scale_pos i).ne' h
  · rintro ⟨v, rfl⟩
    exact B.half_val ho v

end Kirchhoff.Domains.DirichletBasis
