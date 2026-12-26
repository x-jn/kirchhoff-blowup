module

public import Kirchhoff.Second.Physical

@[expose] public section

/-! # Joint smoothness on the full real time axis -/

noncomputable section
namespace Kirchhoff.Second

open Set Filter
open scoped ContDiff Topology

variable {Z : ℝ → X}

theorem Physical.smooth_strip (h : Physical Z) (a T : ℝ) (hT : 0 < T) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => displacement (Z p.1).1 p.2)
      (Ico a (a + T) ×ˢ Icc 0 Real.pi) := by
  let g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 - a, p.2)
  have hg : ContDiff ℝ ∞ g := (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hmap : MapsTo g (Ico a (a + T) ×ˢ Icc 0 Real.pi) (Ico 0 T ×ˢ Icc 0 Real.pi) := by
    intro p hp
    exact ⟨⟨sub_nonneg.mpr hp.1.1, sub_lt_iff_lt_add'.mpr hp.1.2⟩, hp.2⟩
  have hs := (h a T hT).1.smooth.comp hg.contDiffOn hmap
  refine hs.congr ?_
  intro p _
  change displacement (Z p.1).1 p.2 = displacement (Z (a + (p.1 - a))).1 p.2
  rw [show a + (p.1 - a) = p.1 by ring]

/-- Smoothness includes both spatial boundary points at every real time. -/
theorem Physical.smooth (h : Physical Z) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => displacement (Z p.1).1 p.2)
      (univ ×ˢ Icc 0 Real.pi) := by
  intro p hp
  have h₁ : p.1 - 1 < p.1 := by linarith
  have h₂ : p.1 < p.1 - 1 + 2 := by linarith
  have hs := h.smooth_strip (p.1 - 1) 2 (by norm_num) p ⟨⟨h₁.le, h₂⟩, hp.2⟩
  apply hs.mono_of_mem_nhdsWithin
  have ht : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ Ico (p.1 - 1) (p.1 - 1 + 2) :=
    continuous_fst.continuousAt (Ico_mem_nhds h₁ h₂)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht, self_mem_nhdsWithin] with q hq hq'
  exact ⟨hq, hq'.2⟩

theorem Global.smooth (h : Global Z) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => displacement (Z p.1).1 p.2)
      (univ ×ˢ Icc 0 Real.pi) :=
  h.physical.smooth

end Kirchhoff.Second
