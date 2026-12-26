module

public import Kirchhoff.Second.Basic

@[expose] public section

/-! # Weak and regular cross terms for the relative energy -/

noncomputable section
namespace Kirchhoff.Second

open Set
open scoped RealInnerProductSpace

/-- Cross term linear in the weak trajectory, with stiffness evaluated at
the regular trajectory. -/
def cross (z y : X) : ℝ :=
  ⟪z.2, y.2⟫ + (1 + ‖y.1‖ ^ 2) * ⟪z.1, y.1⟫

theorem Weak.continuousOn_cross {τ : ℝ} {V Y : ℝ → X} (hV : Weak τ V) (hY : Weak τ Y) :
    ContinuousOn (fun r => cross (V r) (Y r)) (Icc 0 τ) :=
  (hV.cont.snd.inner (𝕜 := ℝ) hY.cont.snd).add
    ((continuousOn_const.add (hY.cont.fst.norm.pow 2)).mul (hV.cont.fst.inner (𝕜 := ℝ) hY.cont.fst))

end Kirchhoff.Second
