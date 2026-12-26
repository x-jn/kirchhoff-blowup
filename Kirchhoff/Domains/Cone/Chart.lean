module

public import Kirchhoff.Domains.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The signed height in a boundary chart

Translating along the distinguished coordinate changes the signed height
by exactly the signed translation. This describes both sides of the chart
and keeps track of the exterior of the closure.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Chart

open Set Filter Metric
open scoped ContDiff Topology

variable {d : ℕ} {Ω : Set (Space d)} {p x : Space d} (c : Chart Ω p)

/-- The side of the graph lying in the domain has positive height. -/
def height (x : Space d) : ℝ := c.sign * (x c.i - c.g x)

theorem height_smooth : ContDiff ℝ ∞ c.height :=
  contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) c.i).contDiff.sub c.smooth)

theorem height_add_vertical (x : Space d) (t : ℝ) :
    c.height (x + (t * c.sign) • dir c.i) = c.height x + t := by
  have hu : c.sign ^ 2 = 1 := by rw [← sq_abs, c.unit, one_pow]
  simp only [height, c.flat, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hi : (dir c.i) c.i = 1 := by simp [dir]
  rw [hi]
  linear_combination t * hu

theorem height_nonneg (hx : x ∈ closure Ω) (hb : x ∈ ball p c.r) :
    0 ≤ c.height x := by
  have hs : Ω ∩ ball p c.r ⊆ c.height ⁻¹' Ici 0 :=
    fun y hy => ((c.graph y hy.2).mp hy.1).le
  exact closure_minimal hs (isClosed_Ici.preimage c.height_smooth.continuous)
    (isOpen_ball.closure_inter ⟨hx, hb⟩)

theorem height_zero (ho : IsOpen Ω) (hp : p ∈ frontier Ω) : c.height p = 0 := by
  have hb := mem_ball_self (x := p) c.pos
  rw [ho.frontier_eq] at hp
  exact le_antisymm (le_of_not_gt (fun h => hp.2 ((c.graph p hb).mpr h)))
    (c.height_nonneg hp.1 hb)

/-- The distinguished coordinate crosses the boundary from the exterior
of the closure into the open set. -/
theorem cross (ho : IsOpen Ω) (hp : p ∈ frontier Ω) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, p + (t * c.sign) • dir c.i ∈ Ω ∧
      p + (-(t * c.sign)) • dir c.i ∈ (closure Ω)ᶜ := by
  have h (a : ℝ) : ∀ᶠ t : ℝ in 𝓝[>] 0, p + (t * a) • dir c.i ∈ ball p c.r := by
    have hc : Continuous (fun t : ℝ => p + (t * a) • dir c.i) :=
      continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
    exact hc.continuousWithinAt (x := 0) (s := Ioi 0)
      (isOpen_ball.mem_nhds (by simpa using (mem_ball_self (x := p) c.pos)))
  filter_upwards [self_mem_nhdsWithin, h c.sign, h (-c.sign)] with t ht hi he
  have ht' : 0 < t := ht
  constructor
  · apply (c.graph _ hi).mpr
    change 0 < c.height _
    rw [c.height_add_vertical, c.height_zero ho hp, zero_add]
    exact ht'
  · rw [mul_neg] at he
    intro hx
    have hh := c.height_nonneg hx he
    rw [← neg_mul, c.height_add_vertical, c.height_zero ho hp, zero_add] at hh
    exact (neg_neg_of_pos ht').not_ge hh

end Kirchhoff.Domains.Chart
