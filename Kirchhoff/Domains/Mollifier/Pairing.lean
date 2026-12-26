module

public import Kirchhoff.Domains.Embedding.Definitions
public import Kirchhoff.Domains.Weak.L2

@[expose] public section

/-!
# Averages as test function pairings

Admissibility places the entire support inside the patch. This lets us use
the weak equation even when the center itself lies outside the domain.
-/

noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set
open scoped ContDiff Distributions

variable {d : ℕ} {Ω : Set (Space d)}

/-- Translate and dilate the kernel, including the volume factor. -/
def Kernel.scaled (φ : Kernel d) (s : ℝ) (x y : Space d) : ℝ :=
  (s ^ d)⁻¹ * φ.f (s⁻¹ • (y - x))

theorem Kernel.scaled_smooth (φ : Kernel d) (s : ℝ) (x : Space d) :
    ContDiff ℝ ∞ (φ.scaled s x) :=
  contDiff_const.mul (φ.smooth.comp (by fun_prop))

theorem Kernel.scaled_support (φ : Kernel d) {s : ℝ} (hs : 0 < s) (x : Space d) :
    tsupport (φ.scaled s x) ⊆ (fun w => x + s • w) '' tsupport φ.f := by
  have hc : Continuous (fun y : Space d => s⁻¹ • (y - x)) := by fun_prop
  have h := (tsupport_mul_subset_right (f := fun _ => (s ^ d)⁻¹)
    (g := φ.f ∘ fun y => s⁻¹ • (y - x))).trans (tsupport_comp_subset_preimage φ.f hc)
  intro y hy
  exact ⟨_, h hy, by simp [smul_inv_smul₀ hs.ne']⟩

theorem Kernel.scaled_compact (φ : Kernel d) {s : ℝ} (hs : 0 < s) (x : Space d) :
    HasCompactSupport (φ.scaled s x) :=
  ((show IsCompact (tsupport φ.f) from φ.compact).image
    (show Continuous (fun w => x + s • w) by fun_prop)).of_isClosed_subset
      (isClosed_tsupport _) (φ.scaled_support hs x)

theorem Kernel.integrable_partial (φ : Kernel d) {s : ℝ} (hs : 0 < s) (x : Space d)
    (i : Fin d) (u : H Ω) :
    Integrable (fun y => partialD i (φ.scaled s x) y * u y) (μ Ω) := by
  have hm : MemLp (partialD i (φ.scaled s x)) 2 (μ Ω) :=
    ((Weak.partialD_smooth i (φ.scaled_smooth s x)).continuous.memLp_of_hasCompactSupport
       (μ := volume) ((φ.scaled_compact hs x).fderiv_apply ℝ (dir i))).restrict _
  exact hm.integrable_mul (Lp.memLp u)

theorem Kernel.pair_partial (φ : Kernel d) {U : TopologicalSpace.Opens (Space d)}
    {u v : H Ω} {i : Fin d} (hv : Weak.der i (Weak.ofL2 U u) = Weak.ofL2 U v)
    {s : ℝ} (hs : 0 < s) {x : Space d} (h : Admissible U φ s x) :
    -(∫ y, partialD i (φ.scaled s x) y * u y ∂μ Ω) = φ.avg v s x := by
  let ψ : 𝓓(U, ℝ) := ⟨φ.scaled s x, φ.scaled_smooth s x, φ.scaled_compact hs x,
    (φ.scaled_support hs x).trans (image_subset_iff.mpr h)⟩
  have hψ := congrArg (fun T : Weak.D U => T ψ) hv
  change Weak.der i (Weak.ofL2 U u) ψ = Weak.ofL2 U v ψ at hψ
  rw [Weak.der_apply, Weak.ofL2_apply, Weak.test_der, Weak.ofL2_apply] at hψ
  exact hψ

end Kirchhoff.Domains.Embedding
