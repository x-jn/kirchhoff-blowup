module

public import Kirchhoff.Domains.Reconstruction.Basic
public import Kirchhoff.RealModes.TimeJet
public import Kirchhoff.Domains.Identification.UniqueDiff
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# Counting weights for derivatives of the selected eigenfunctions
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set Filter RealModes
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {B : DirichletBasis Ω}
  {f : B.ι → Space d → ℝ} {e : ℕ ↪ B.ι}

/-- On the physical grid a polynomial spectral loss costs just finitely
many moments of the frequency index. -/
theorem Regular.poly (h : B.Regular f) (o : Orbit (B.ν ∘ e)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ l : ℕ, ∀ n, ∀ x ∈ closure Ω,
      ‖iteratedFDerivWithin ℝ k (f (e n)) (closure Ω) x‖ ≤ C * freq n ^ l := by
  obtain ⟨_, _, R, hR, hν⟩ := o.bounds
  obtain ⟨C, hC, l, hB⟩ := h.bound k
  refine ⟨C * (1 + R) ^ l, by positivity, l, fun n x hx => (hB (e n) x hx).trans ?_⟩
  rw [abs_of_pos (B.pos _), mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := B.pos (e n); positivity) ?_ l) hC
  rw [add_mul, one_mul]
  exact add_le_add (by simp [freq]) (hν n).2

theorem Regular.value_bound (h : B.Regular f) (o : Orbit (B.ν ∘ e)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ l : ℕ, ∀ n, ∀ x ∈ closure Ω,
      |f (e n) x| ≤ C * freq n ^ l := by
  simpa only [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs] using h.poly o 0

theorem Regular.rapid_times_mode (h : B.Regular f) (o : Orbit (B.ν ∘ e))
    {T : ℝ} {a : ℝ → ℕ → ℝ} (ha : RapidOn T a) {x : Space d} (hx : x ∈ closure Ω) :
    RapidOn T (fun t n => a t n * f (e n) x) := by
  obtain ⟨C, hC, l, hb⟩ := h.value_bound o
  have hh := ha.mul_weight (j := l) (w := fun n => f (e n) x) hC (fun n => hb n x hx)
  exact hh.congr (fun _ _ _ => mul_comm ..)

theorem Regular.series_zero (h : B.Regular f) (e : ℕ ↪ B.ι)
    (a : ℕ → ℝ) {x : Space d} (hx : x ∈ frontier Ω) :
    B.series e f a x = 0 := by
  simp [series, fun i => h.boundary i x hx]

/-- The iterated differential does not gain a factor when pulling a
function back by either coordinate projection. -/
theorem pullback_bound {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Set E} {A : Set F}
    {g : F → ℝ} (P : E →L[ℝ] F) (hP : ‖P‖ ≤ 1) (h : ContDiffOn ℝ ∞ g A)
    (hu : UniqueDiffOn ℝ A) (hv : UniqueDiffOn ℝ S)
    (hw : UniqueDiffOn ℝ (P ⁻¹' A)) (hm : MapsTo P S A)
    (k : ℕ) {x : E} (hx : x ∈ S) :
    ‖iteratedFDerivWithin ℝ k (g ∘ P) S x‖ ≤ ‖iteratedFDerivWithin ℝ k g A (P x)‖ := by
  have hc : ContDiffOn ℝ k (g ∘ P) (P ⁻¹' A) :=
    (h.of_le (by simp)).comp P.contDiff.contDiffOn (fun _ hy => hy)
  rw [iteratedFDerivWithin_subset (show S ⊆ P ⁻¹' A from hm) hv hw hc hx,
    P.iteratedFDerivWithin_comp_right h hu hw (hm hx) (by simp : (k : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hP)

end Kirchhoff.Domains.DirichletBasis
