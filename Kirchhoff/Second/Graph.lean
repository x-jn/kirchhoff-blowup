module

public import Kirchhoff.Second.Basic

@[expose] public section

/-! # The graph norm and the energy norm in sine coordinates -/

noncomputable section
namespace Kirchhoff.Second

/-- Adding the displacement term increases the squared energy norm by at
most a factor of two, since the first Dirichlet frequency is one. -/
theorem graph_bounds {f g : ℝ → ℝ} (hf : InDomain (1 / 2) f) (hg : InDomain 0 g) :
    normSq (1 / 2) f + normSq 0 g ≤ normSq 0 f + normSq (1 / 2) f + normSq 0 g ∧
    normSq 0 f + normSq (1 / 2) f + normSq 0 g ≤
      2 * (normSq (1 / 2) f + normSq 0 g) := by
  have h₀ := hf.of_le (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hf₀ : 0 ≤ normSq 0 f := h₀.2.hasSum.nonneg (fun _ => sq_nonneg _)
  have hg₀ : 0 ≤ normSq 0 g := hg.2.hasSum.nonneg (fun _ => sq_nonneg _)
  have h : normSq 0 f ≤ normSq (1 / 2) f := by
    refine h₀.2.tsum_le_tsum (fun n => ?_) hf.2
    rw [mode_zero, mode_half, mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _)
      (one_le_pow₀ (show 1 ≤ freq n from le_add_of_nonneg_left (Nat.cast_nonneg n)))
  constructor <;> linarith only [hf₀, hg₀, h]

end Kirchhoff.Second
