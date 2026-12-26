module

public import Kirchhoff.Second.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Energy deficit and the squared distance to the weak trace

For a fixed upper bound on the squared distance, the nonlinear contribution
is largest when the entire distance comes from the displacement. The two
linear correction terms converge to zero under weak convergence.
-/

noncomputable section
namespace Kirchhoff.Second
open Set Filter
open scoped Topology RealInnerProductSpace

private def crossTerm (x y : EnergySeq) : ℝ := 2 * (⟪x, y⟫ - ‖x‖ ^ 2)

private theorem crossTerm_tendsto {Z : ℕ → X} {p : X}
    (hw : Tendsto (fun j => toWeakSpace ℝ X (Z j)) atTop (𝓝 (toWeakSpace ℝ X p)))
    (L : X →L[ℝ] EnergySeq) :
    Tendsto (fun j => crossTerm (L p) (L (Z j))) atTop (𝓝 0) := by
  let f : X →L[ℝ] ℝ := (innerSL ℝ (L p)).comp L
  have ht : Tendsto (fun j => ⟪L p, L (Z j)⟫) atTop (𝓝 ⟪L p, L p⟫) :=
    ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ X) f).tendsto _).comp hw
  rw [real_inner_self_eq_norm_sq] at ht
  have hm : Tendsto (fun j => crossTerm (L p) (L (Z j))) atTop
      (𝓝 (2 * (‖L p‖ ^ 2 - ‖L p‖ ^ 2))) :=
    (ht.sub_const (‖L p‖ ^ 2)).const_mul 2
  rw [sub_self, mul_zero] at hm
  exact hm

private theorem crossTerm_identity (x y : EnergySeq) :
    ‖y‖ ^ 2 = ‖x‖ ^ 2 + ‖y - x‖ ^ 2 + crossTerm x y := by
  rw [norm_sub_sq_real, real_inner_comm x y, crossTerm]
  ring

private theorem energy_difference (p z : X) :
    energy z - energy p =
      sq (z - p) + crossTerm p.1 z.1 + crossTerm p.2 z.2 +
        ((‖z.1‖ ^ 2) ^ 2 - (‖p.1‖ ^ 2) ^ 2) / 2 := by
  simp only [energy, sq, Prod.fst_sub, Prod.snd_sub]
  linarith only [crossTerm_identity p.1 z.1, crossTerm_identity p.2 z.2]

private theorem energy_upper_at_cut {p z : X} {q : ℝ} (h : sq (z - p) ≤ q) :
    energy z - energy p ≤
      q + crossTerm p.1 z.1 + crossTerm p.2 z.2 +
        ((‖p.1‖ ^ 2 + q + crossTerm p.1 z.1) ^ 2 - (‖p.1‖ ^ 2) ^ 2) / 2 := by
  have hd : ‖z.1 - p.1‖ ^ 2 ≤ q :=
    (le_add_of_nonneg_right (sq_nonneg (‖z.2 - p.2‖))).trans h
  have hx : ‖z.1‖ ^ 2 ≤ ‖p.1‖ ^ 2 + q + crossTerm p.1 z.1 := by
    linarith only [hd, crossTerm_identity p.1 z.1]
  rw [energy_difference]
  linarith only [h, pow_le_pow_left₀ (sq_nonneg _) hx 2]

/-- The squared distances have an eventual upper bound. This is the
coboundedness needed for the real-valued lower limit. -/
private theorem sq_cobounded {Z : ℕ → X} {p : X} {E : ℝ}
    (hw : Tendsto (fun j => toWeakSpace ℝ X (Z j)) atTop (𝓝 (toWeakSpace ℝ X p)))
    (he : Tendsto (fun j => energy (Z j) - energy p) atTop (𝓝 E)) :
    IsCoboundedUnder (· ≥ ·) atTop (fun j => sq (Z j - p)) := by
  have hx : Tendsto (fun j => crossTerm p.1 (Z j).1) atTop (𝓝 0) :=
    crossTerm_tendsto hw (ContinuousLinearMap.fst ℝ EnergySeq EnergySeq)
  have hv : Tendsto (fun j => crossTerm p.2 (Z j).2) atTop (𝓝 0) :=
    crossTerm_tendsto hw (ContinuousLinearMap.snd ℝ EnergySeq EnergySeq)
  refine isCoboundedUnder_ge_of_eventually_le atTop (x := E + 3 + (‖p.1‖ ^ 2) ^ 2 / 2) ?_
  filter_upwards [he.eventually_lt_const (show E < E + 1 by linarith),
    hx.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num),
    hv.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num)] with j hj h₁ h₂
  rw [energy_difference] at hj
  linarith only [hj, h₁, h₂, sq_nonneg (‖(Z j).1‖ ^ 2)]

/-- If the energy discrepancy has the value obtained by adding squared
displacement mass `D`, then the squared energy distance has lower limit at
least `D`. Weak convergence is taken in the full product space. -/
theorem liminf_sq_of_energy_gap {Z : ℕ → X} {p : X} {D : ℝ}
    (hw : Tendsto (fun j => toWeakSpace ℝ X (Z j)) atTop (𝓝 (toWeakSpace ℝ X p)))
    (he : Tendsto (fun j => energy (Z j) - energy p) atTop
      (𝓝 (D + ((‖p.1‖ ^ 2 + D) ^ 2 - (‖p.1‖ ^ 2) ^ 2) / 2))) :
    D ≤ liminf (fun j => sq (Z j - p)) atTop := by
  have hc := sq_cobounded hw he
  have h₀ : 0 ≤ liminf (fun j => sq (Z j - p)) atTop :=
    le_liminf_of_le hc (Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_contra! h
  obtain ⟨q, hq, hqD⟩ := exists_between h
  have hq₀ := h₀.trans_lt hq
  have hx : Tendsto (fun j => crossTerm p.1 (Z j).1) atTop (𝓝 0) :=
    crossTerm_tendsto hw (ContinuousLinearMap.fst ℝ EnergySeq EnergySeq)
  have hv : Tendsto (fun j => crossTerm p.2 (Z j).2) atTop (𝓝 0) :=
    crossTerm_tendsto hw (ContinuousLinearMap.snd ℝ EnergySeq EnergySeq)
  have hcut : Tendsto (fun j =>
      q + crossTerm p.1 (Z j).1 + crossTerm p.2 (Z j).2 +
        ((‖p.1‖ ^ 2 + q + crossTerm p.1 (Z j).1) ^ 2 - (‖p.1‖ ^ 2) ^ 2) / 2)
      atTop (𝓝 (q + ((‖p.1‖ ^ 2 + q) ^ 2 - (‖p.1‖ ^ 2) ^ 2) / 2)) := by
    have h₁ : Tendsto (fun j => q + crossTerm p.1 (Z j).1 + crossTerm p.2 (Z j).2)
        atTop (𝓝 q) := by
      have h' := (hx.const_add q).add hv
      rw [add_zero, add_zero] at h'
      exact h'
    have h₂ := hx.const_add (‖p.1‖ ^ 2 + q)
    rw [add_zero] at h₂
    exact h₁.add (((h₂.pow 2).sub_const ((‖p.1‖ ^ 2) ^ 2)).div_const 2)
  have hlt : q + ((‖p.1‖ ^ 2 + q) ^ 2 - (‖p.1‖ ^ 2) ^ 2) / 2 <
      D + ((‖p.1‖ ^ 2 + D) ^ 2 - (‖p.1‖ ^ 2) ^ 2) / 2 := by
    have hpow := pow_le_pow_left₀ (add_nonneg (sq_nonneg ‖p.1‖) hq₀.le)
      (add_le_add_right hqD.le (‖p.1‖ ^ 2)) 2
    linarith only [hqD, hpow]
  refine hq.not_ge (le_liminf_of_le hc ?_)
  filter_upwards [hcut.eventually_lt he hlt] with j hj
  exact le_of_not_gt fun hsub => hj.not_ge (energy_upper_at_cut hsub.le)

/-- At the parameters of the Kirchhoff cascade the distance is measured
in `X`. The constant 2000 is a lower bound for its square. -/
theorem deficit_liminf {Z : ℕ → X} {p : X} {B : ℝ}
    (hB : B ∈ Icc (0 : ℝ) ((1 / 2000) / 2))
    (hp : ‖p.1‖ ^ 2 = B / (1 / 2000 - B))
    (hw : Tendsto (fun j => toWeakSpace ℝ X (Z j)) atTop (𝓝 (toWeakSpace ℝ X p)))
    (he : Tendsto (fun j => energy (Z j) - energy p) atTop
      (𝓝 ((1001 / 2000) / (1 / 2000 - B) ^ 2))) :
    2000 ≤ 1 / (1 / 2000 - B) ∧
    1 / (1 / 2000 - B) ≤ liminf (fun j => sq (Z j - p)) atTop := by
  have hb : 0 < (1 : ℝ) / 2000 - B := by linarith only [hB.2]
  constructor
  · exact (le_div_iff₀ hb).mpr (by linarith only [hB.1])
  · apply liminf_sq_of_energy_gap hw
    have hid :
        1 / (1 / 2000 - B) +
            ((‖p.1‖ ^ 2 + 1 / (1 / 2000 - B)) ^ 2 - (‖p.1‖ ^ 2) ^ 2) / 2 =
        (1001 / 2000) / (1 / 2000 - B) ^ 2 := by
      rw [hp]
      field_simp
      ring
    rw [hid]
    exact he

/-- A positive limiting deficit excludes strong convergence along every
subsequence, including when the approximating energies vary. -/
theorem no_strong_subseq {Z : ℕ → X} {p : X} {D : ℝ}
    (hw : Tendsto (fun j => toWeakSpace ℝ X (Z j)) atTop (𝓝 (toWeakSpace ℝ X p)))
    (he : Tendsto (fun j => energy (Z j) - energy p) atTop (𝓝 D))
    (hD : 0 < D) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ q : X, ¬ Tendsto (fun j => Z (φ j)) atTop (𝓝 q) := by
  intro φ hφ q hq
  have hlim := hφ.tendsto_atTop
  have hqp : q = p := (toWeakSpace ℝ X).injective (tendsto_nhds_unique
    (WeakSpace.continuous_toWeakSpace.continuousAt.tendsto.comp hq) (hw.comp hlim))
  subst q
  have hx := hq.fst_nhds.norm.pow 2
  have hv := hq.snd_nhds.norm.pow 2
  have henergy : Tendsto (fun j => energy (Z (φ j))) atTop (𝓝 (energy p)) :=
    (hv.add hx).add ((hx.pow 2).div_const 2)
  have hzero := henergy.sub_const (energy p)
  rw [sub_self] at hzero
  exact hD.ne (tendsto_nhds_unique hzero (he.comp hlim))

end Kirchhoff.Second
