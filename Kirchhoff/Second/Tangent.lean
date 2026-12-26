module

public import Kirchhoff.Second.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

/-!
# Differentiation along the regular trajectory

On a compact time interval the summable majorant for the modal velocities
permits differentiation of the displacement in the energy norm. Only the
reference trajectory is differentiated in that norm.
-/

noncomputable section

namespace Kirchhoff.Second.Regular

open Set
open scoped RealInnerProductSpace

variable {T t : ℝ} {Y : ℝ → X}

/-- The time derivative of the frequency-weighted displacement. -/
def tangent (_h : Regular T Y) (t : ℝ) : EnergySeq :=
  ∑' n, lp.single 2 n (freq n * (Y t).2 n)

private theorem majorant (h : Regular T Y) :
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ n, ∀ s ∈ Icc 0 T,
      ‖(lp.single 2 n (freq n * (Y s).2 n) : EnergySeq)‖ ≤ M n := by
  obtain ⟨M,hM,hle⟩ := h.rapid
  refine ⟨M,hM,fun n s hs => ?_⟩
  have hf : 0 ≤ freq n := by unfold freq; positivity
  rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_mul, abs_of_nonneg hf]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hf).trans
    (hle s hs n)

theorem tangent_apply (h : Regular T Y) (ht : t ∈ Icc 0 T) (n : ℕ) :
    h.tangent t n = freq n * (Y t).2 n := by
  obtain ⟨M,hM,hle⟩ := h.majorant
  have hs : Summable (fun j => (lp.single 2 j (freq j * (Y t).2 j) : EnergySeq)) :=
    .of_norm_bounded hM (fun j => hle j t ht)
  change lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n (h.tangent t) = _
  rw [tangent, ContinuousLinearMap.map_tsum _ hs, tsum_eq_single n]
  · exact lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 n (freq n * (Y t).2 n)
  · intro i hi
    exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 i (freq i * (Y t).2 i) hi.symm

theorem tangent_continuousOn (h : Regular T Y) : ContinuousOn h.tangent (Icc 0 T) := by
  obtain ⟨M,hM,hle⟩ := h.majorant
  apply continuousOn_tsum _ hM hle
  intro n
  have hc := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp_continuousOn h.cont.snd
  exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp_continuousOn
    (continuousOn_const.mul hc)

theorem tangent_bound (h : Regular T Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ‖h.tangent t‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h.tangent_continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun t ht => (hC t ht).trans (le_max_right _ _)⟩

/-- Uniform convergence of the derivative series gives the strong derivative. -/
theorem hasDerivAt_fst (h : Regular T Y) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => (Y s).1) (h.tangent t) t := by
  let f (n : ℕ) (s : ℝ) : EnergySeq := lp.single 2 n ((Y s).1 n)
  let d (n : ℕ) (s : ℝ) : EnergySeq := lp.single 2 n (freq n * (Y s).2 n)
  obtain ⟨M,hM,hle⟩ := h.majorant
  have hd (n : ℕ) (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivAt (f n) (d n s) s := by
    have hc := (h.ode s (Ioo_subset_Icc_self hs) n).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 n).hasFDerivAt.comp_hasDerivAt s hc
  have hf (s : ℝ) : HasSum (fun n => f n s) (Y s).1 := lp.hasSum_single (by norm_num) _
  have he : (fun s => ∑' n, f n s) = fun s => (Y s).1 := funext fun s => (hf s).tsum_eq
  have hsum := hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo isPreconnected_Ioo hd
    (fun n s hs => hle n s (Ioo_subset_Icc_self hs)) ht (hf t).summable ht
  rw [he] at hsum
  exact hsum

theorem hasDerivAt_sq (h : Regular T Y) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => ‖(Y s).1‖ ^ 2) (2 * ⟪(Y t).1, h.tangent t⟫) t :=
  (h.hasDerivAt_fst ht).norm_sq

end Kirchhoff.Second.Regular
