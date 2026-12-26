module

public import Kirchhoff.Domains.Mollifier.Pairing
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Kernel identities for displacement and dilation

Spatial differentiation gives the negative derivative in the integration
variable. The scale derivative is the negative divergence of the coordinate
weighted kernels. The derivative of the volume factor gives exactly the
sum of the derivatives of the coordinate weights.
-/

noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set

variable {d : ℕ}

theorem sum_coord_apply (L : Space d →L[ℝ] ℝ) (w : Space d) :
    ∑ i, w i * L (dir i) = L w := by
  have hw : ∑ i, w i • dir i = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, dir] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w
  simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L hw

theorem Kernel.scaled_partial (φ : Kernel d) (i : Fin d) (s : ℝ) (x y : Space d) :
    partialD i (φ.scaled s x) y =
      (s ^ d)⁻¹ * (s⁻¹ * partialD i φ.f (s⁻¹ • (y - x))) := by
  have hf := (φ.smooth.differentiable (by simp) (s⁻¹ • (y - x))).hasFDerivAt
  have hg := (hasFDerivAt_sub_const (𝕜 := ℝ) (x := y) x).const_smul s⁻¹
  have hk := ((hf.comp y hg).const_mul (s ^ d)⁻¹).fderiv
  change fderiv ℝ (φ.scaled s x) y = _ at hk
  rw [partialD, hk]
  simp [partialD]

theorem Kernel.scaled_center (φ : Kernel d) (i : Fin d) (s : ℝ) (x y : Space d) :
    fderiv ℝ (fun z => φ.scaled s z y) x (dir i) = -partialD i (φ.scaled s x) y := by
  have hf := (φ.smooth.differentiable (by simp) (s⁻¹ • (y - x))).hasFDerivAt
  have hg := ((hasFDerivAt_id (𝕜 := ℝ) x).const_sub y).const_smul s⁻¹
  have hk := ((hf.comp x hg).const_mul (s ^ d)⁻¹).fderiv
  change fderiv ℝ (fun z => φ.scaled s z y) x = _ at hk
  rw [hk, φ.scaled_partial]
  simp [partialD]

theorem Kernel.partial_weight (φ : Kernel d) (i : Fin d) (w : Space d) :
    partialD i (φ.weight i).f w = w i * partialD i φ.f w + φ.f w := by
  have hw := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := w)).mul
    (φ.smooth.differentiable (by simp) w).hasFDerivAt
  have hk := hw.fderiv
  change fderiv ℝ (φ.weight i).f w = _ at hk
  rw [partialD, hk]
  simp [dir, partialD, EuclideanSpace.proj]

private theorem volume_factor {s : ℝ} (hs : 0 < s) (d : ℕ) :
    HasDerivAt (fun t : ℝ => (t ^ d)⁻¹)
      (-(d : ℝ) * ((s ^ d)⁻¹ * s⁻¹)) s := by
  have h := hasDerivAt_zpow (-(d : ℤ)) s (.inl hs.ne')
  rw [zpow_sub₀ hs.ne', zpow_one, div_eq_mul_inv] at h
  simpa only [Int.cast_neg, Int.cast_natCast, zpow_neg, zpow_natCast] using h

theorem Kernel.scaled_scale (φ : Kernel d) {s : ℝ} (hs : 0 < s) (x y : Space d) :
    HasDerivAt (fun t => φ.scaled t x y)
      (-(∑ i, partialD i ((φ.weight i).scaled s x) y)) s := by
  let w := s⁻¹ • (y - x)
  have hw : HasDerivAt (fun t : ℝ => t⁻¹ • (y - x)) ((-s⁻¹) • w) s := by
    simpa only [w, smul_smul, neg_mul, sq, mul_inv] using
      (hasDerivAt_inv hs.ne').smul_const (y - x)
  have hf := (φ.smooth.differentiable (by simp) w).hasFDerivAt
  have hp := (volume_factor hs d).mul (hf.comp_hasDerivAt s hw)
  convert! hp using 1
  simp only [scaled_partial, partial_weight, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [partialD, sum_coord_apply, Function.comp_apply, map_smul, smul_eq_mul, w]
  ring

end Kirchhoff.Domains.Embedding
