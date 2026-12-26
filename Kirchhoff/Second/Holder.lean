module

public import Kirchhoff.Second.Claims
public import Kirchhoff.Second.Weighted
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! # Instability at a fixed positive time

The loss of derivatives on the two active modes costs at most a power of the
frequency scale. The past tracking estimate beats this power even after taking
an arbitrary positive Hölder exponent.
-/

noncomputable section
namespace Kirchhoff.Second
open Filter

/-- Choose one scale at which the exponentially small initial distance
beats the weighted lower bound at the observation time. -/
private theorem exists_scale {C c T α δ : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hT : 0 < T) (hα : 0 < α) (hδ : 0 < δ) (s L : ℝ) :
    ∃ m : ℕ, 0 < m ∧
      L * (C * Real.exp (-c * (m : ℝ) * T)) ^ α < (18 * (m : ℝ)) ^ (-s) * δ := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (c * T * α)
    (by positivity)).comp tendsto_natCast_atTop_atTop).const_mul ((18 : ℝ) ^ s * L * C ^ α)
  rw [mul_zero] at h
  obtain ⟨m, hm, hlt⟩ := ((eventually_gt_atTop 0).and (h.eventually_lt_const hδ)).exists
  refine ⟨m, hm, ?_⟩
  rw [Real.rpow_neg (by positivity), lt_inv_mul_iff₀ (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hC.le (by positivity),
    ← Real.exp_mul]
  refine lt_of_eq_of_lt ?_ hlt
  simp only [Function.comp_apply]
  rw [show -c * (m : ℝ) * T * α = -(c * T * α) * m by ring]
  ac_rfl

/-- Uniform continuity fails on the fixed energy surface for every positive time. -/
theorem Separation.nonuniform (h : Separation) : Nonuniform := by
  obtain ⟨C, c, δ, hC, hc, hδ, sep⟩ := h
  intro T hT
  refine ⟨δ, hδ, ?_⟩
  intro η hη
  obtain ⟨m, hm, small⟩ := exists_scale hC hc hT zero_lt_one hη 0 1
  obtain ⟨Z, W, hZ, hW, pZ, pW, z, w, eZ, eW, past, future⟩ := sep T hT m hm
  refine ⟨m, Z, W, hm, hZ, hW, pZ, pW, z, w, eZ, eW, ?_, future T le_rfl⟩
  apply lt_of_le_of_lt (past 0 hT.le)
  simpa using small

/-- No Hölder estimate holds even with a fixed finite loss of derivatives. -/
theorem Separation.noHolder (h : Separation) : NoHolder := by
  obtain ⟨C, c, δ, hC, hc, hδ, sep⟩ := h
  intro T hT s hs α hα L hL
  obtain ⟨m, hm, small⟩ := exists_scale hC hc hT hα hδ s L
  obtain ⟨Z, W, hZ, hW, pZ, pW, z, w, eZ, eW, past, future⟩ := sep T hT m hm
  refine ⟨m, Z, W, hm, hZ, hW, pZ, pW, z, w, eZ, eW, ?_⟩
  have h0 := past 0 hT.le
  rw [sub_zero] at h0
  calc
    L * gap (Z 0) (W 0) ^ α ≤ L * (C * Real.exp (-c * (m : ℝ) * T)) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.sqrt_nonneg _) h0 hα.le) hL.le
    _ < (18 * (m : ℝ)) ^ (-s) * δ := small
    _ ≤ (18 * (m : ℝ)) ^ (-s) * gap (Z T) (W T) :=
      mul_le_mul_of_nonneg_left (future T le_rfl) (by positivity)
    _ ≤ weakGap s (Z T) (W T) := z.weakGap_lower w hm hs T

end Kirchhoff.Second
