module

public import Kirchhoff.Second.Basic

@[expose] public section

/-! # Restricting a global trajectory to a weak solution -/

noncomputable section
namespace Kirchhoff.Second

open Set

theorem Global.weak {Z : ℝ → X} (h : Global Z) (T : ℝ) : Weak T Z where
  cont := h.cont.continuousOn
  ode t _ n :=
    let e := h.ode t (mem_univ t) n
    ⟨e.1.mono (subset_univ _), e.2.mono (subset_univ _)⟩

end Kirchhoff.Second
