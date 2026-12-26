module

public import Kirchhoff.Dynamics.Flow

@[expose] public section

/-!
# Two-mode norm comparison under the physical scaling

The normalized trajectories use a product maximum norm. Their images in
the energy space have four squared coordinates with weights 2000 and
4000000. The comparison constants are independent of the two mode indices.
-/

noncomputable section

namespace Kirchhoff.Second.Scale

/-- Squared physical norm of a normalized two-mode displacement in phase space. -/
def scaledSquare (z : Modal.State (Fin 2)) : ℝ :=
  (∑ i, (z.1 i / Real.sqrt (1 / 2000)) ^ 2) + ∑ i, (z.2 i / (1 / 2000)) ^ 2

theorem scaledSquare_eq (z : Modal.State (Fin 2)) :
    scaledSquare z = 2000 * ((z.1 0) ^ 2 + (z.1 1) ^ 2) +
      4000000 * ((z.2 0) ^ 2 + (z.2 1) ^ 2) := by
  simp only [scaledSquare, Fin.sum_univ_two, div_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2000 by norm_num)]
  ring

theorem norm_le_scaled (z : Modal.State (Fin 2)) :
    ‖z‖ ≤ Real.sqrt (scaledSquare z) := by
  rw [Prod.norm_def, scaledSquare_eq]
  apply max_le
  all_goals
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
      linarith only [sq_nonneg (z.1 0), sq_nonneg (z.1 1),
        sq_nonneg (z.2 0), sq_nonneg (z.2 1)]

theorem scaled_le_norm (z : Modal.State (Fin 2)) :
    Real.sqrt (scaledSquare z) ≤ 3000 * ‖z‖ := by
  have hx (i : Fin 2) : (z.1 i) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg z)]
    exact (norm_le_pi_norm z.1 i).trans (norm_fst_le z)
  have hv (i : Fin 2) : (z.2 i) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg z)]
    exact (norm_le_pi_norm z.2 i).trans (norm_snd_le z)
  rw [scaledSquare_eq, Real.sqrt_le_iff]
  exact ⟨by positivity, by linarith only [hx 0, hx 1, hv 0, hv 1, sq_nonneg ‖z‖]⟩

end Kirchhoff.Second.Scale
