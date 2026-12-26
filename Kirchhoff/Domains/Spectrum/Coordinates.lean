module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Real Hilbert coordinates

These lemmas use real squares and arbitrary index types, so no enumeration
of a repeated eigenspace enters the synthesis map.
-/

noncomputable section

namespace Kirchhoff.Domains.Coordinates

open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : HilbertBasis ι ℝ E)

theorem parseval (x : E) : HasSum (fun i => ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using b.hasSum_norm_inner_sq x

theorem ext {x y : E} (h : ∀ i, ⟪b i, x⟫_ℝ = ⟪b i, y⟫_ℝ) : x = y := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.repr_apply_apply, b.repr_apply_apply, h]

theorem mem_lp {a : ι → ℝ} (h : Summable (fun i => a i ^ 2)) : Memℓp a 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using h

/-- Real synthesis, with unconditional summation. -/
theorem hasSum {a : ι → ℝ} (h : Summable (fun i => a i ^ 2)) :
    HasSum (fun i => a i • b i) (b.repr.symm ⟨a, mem_lp h⟩) :=
  b.hasSum_repr_symm ⟨a, mem_lp h⟩

theorem inner_tsum {a : ι → ℝ} (h : Summable (fun i => a i ^ 2)) (i : ι) :
    ⟪b i, ∑' j, a j • b j⟫_ℝ = a i := by
  rw [(hasSum b h).tsum_eq, ← b.repr_apply_apply, b.repr.apply_symm_apply]
  rfl

theorem norm_sq_tsum {a : ι → ℝ} (h : Summable (fun i => a i ^ 2)) :
    ‖∑' j, a j • b j‖ ^ 2 = ∑' i, a i ^ 2 := by
  rw [← (parseval b _).tsum_eq]
  simp only [inner_tsum b h]

theorem eq_tsum (x : E) : x = ∑' i, ⟪b i, x⟫_ℝ • b i := by
  simpa only [b.repr_apply_apply] using (b.hasSum_repr x).tsum_eq.symm

end Kirchhoff.Domains.Coordinates
