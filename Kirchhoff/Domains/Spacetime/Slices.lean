module

public import Kirchhoff.Domains.Spacetime.Lebesgue
public import Kirchhoff.Domains.Identification.UniqueDiff
public import Kirchhoff.Domains.Test.Energy
public import Kirchhoff.Domains.Test.Closure
public import Kirchhoff.Domains.Equation
import Mathlib.Analysis.Calculus.TangentCone.Prod

@[expose] public section

/-!
# Continuous spatial slices and graph representatives

Joint differentiation on the closed cylinder gives continuous extensions
of each spatial derivative. The derivatives of the ambient function on
the boundary itself are never used.
-/

noncomputable section

namespace Kirchhoff.Domains.Spacetime

open Set MeasureTheory Filter
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {T : ℝ} {u : ℝ → Space d → ℝ}

/-- A directional derivative taken within the cylinder. -/
def spaceD (Ω : Set (Space d)) (T : ℝ) (i : Fin d) (u : ℝ → Space d → ℝ)
    (t : ℝ) (x : Space d) : ℝ :=
  fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ closure Ω) (t, x) (0, dir i)

theorem smooth_slice (h : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ closure Ω))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiffOn ℝ ∞ (u t) (closure Ω) :=
  h.comp (f := fun x => (t, x)) (contDiffOn_const.prodMk contDiffOn_id)
    (fun _ hx => ⟨ht, hx⟩)

theorem smooth_spaceD (hΩ : SmoothBounded Ω)
    (h : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ closure Ω)) (i : Fin d) :
    ContDiffOn ℝ ∞ (Function.uncurry (spaceD Ω T i u)) (Ico 0 T ×ˢ closure Ω) :=
  (h.fderivWithin ((uniqueDiffOn_Ico 0 T).prod hΩ.uniqueDiffOn_closure)
    (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem spaceD_eq (hΩ : IsOpen Ω)
    (h : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ closure Ω))
    {t : ℝ} (ht : t ∈ Ico 0 T) (i : Fin d) {x : Space d} (hx : x ∈ Ω) :
    spaceD Ω T i u t x = partialD i (u t) x := by
  have hd := (h.differentiableOn (by simp) (t, x) ⟨ht, subset_closure hx⟩).hasFDerivWithinAt
  have hm : ∀ᶠ y in 𝓝 x, (t, y) ∈ Ico 0 T ×ˢ closure Ω :=
    (hΩ.eventually_mem hx).mono (fun _ hy => ⟨ht, subset_closure hy⟩)
  have hi := hd.comp_hasFDerivAt x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x)) hm
  unfold partialD
  exact (congrArg (fun l : Space d →L[ℝ] ℝ => l (dir i)) hi.fderiv).symm

def lapExt (Ω : Set (Space d)) (T : ℝ) (u : ℝ → Space d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  -∑ i, spaceD Ω T i (spaceD Ω T i u) t x

theorem smooth_lapExt (hΩ : SmoothBounded Ω)
    (h : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ closure Ω)) :
    ContDiffOn ℝ ∞ (Function.uncurry (lapExt Ω T u)) (Ico 0 T ×ˢ closure Ω) :=
  (ContDiffOn.sum (s := Finset.univ)
    (f := fun i => Function.uncurry (spaceD Ω T i (spaceD Ω T i u)))
    (fun i _ => smooth_spaceD hΩ (smooth_spaceD hΩ h i) i)).neg

theorem lapExt_eq (hΩ : SmoothBounded Ω)
    (h : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ closure Ω))
    {t : ℝ} (ht : t ∈ Ico 0 T) {x : Space d} (hx : x ∈ Ω) :
    lapExt Ω T u t x = negLap (u t) x := by
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [spaceD_eq hΩ.isOpen (smooth_spaceD hΩ h i) ht i hx]
  have he : spaceD Ω T i u t =ᶠ[𝓝 x] partialD i (u t) :=
    (hΩ.isOpen.eventually_mem hx).mono (fun _ hy => spaceD_eq hΩ.isOpen h ht i hy)
  rw [partialD, he.fderiv_eq, partialD]

theorem continuous_V (hΩ : SmoothBounded Ω)
    (h : ContDiffOn ℝ ∞ (Function.uncurry u) (Ico 0 T ×ˢ closure Ω))
    {U : ℝ → V Ω} (hu : ∀ t ∈ Ico 0 T, (V.val (U t) : Space d → ℝ) =ᵐ[μ Ω] u t) :
    ContinuousOn U (Ico 0 T) := by
  have hv : ContinuousOn (fun t => V.val (U t)) (Ico 0 T) :=
    continuous_H hΩ.isOpen hΩ.bounded h.continuousOn hu
  have hg : ContinuousOn (fun t => V.grad (U t)) (Ico 0 T) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin d => H Ω)).comp_continuousOn
      (f := fun t i => V.grad (U t) i)
    refine continuousOn_pi.mpr fun i => ?_
    refine continuous_H hΩ.isOpen hΩ.bounded (smooth_spaceD hΩ h i).continuousOn ?_
    intro t ht
    apply (V.grad_ae hΩ.isOpen (U t) ((smooth_slice h ht).mono subset_closure) (hu t ht) i).trans
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
    exact (spaceD_eq hΩ.isOpen h ht i hx).symm
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (H Ω) (Grad Ω)).symm.continuous.comp_continuousOn
    (hv.prodMk hg)

end Kirchhoff.Domains.Spacetime
