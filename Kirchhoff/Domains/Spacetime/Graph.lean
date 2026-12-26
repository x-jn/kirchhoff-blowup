module

public import Kirchhoff.Domains.Test.Green
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Time differentiation in the form domain

A continuous velocity in the graph norm has a graph-valued primitive.
The value projection commutes with its integral and is injective, so the
primitive agrees with the prescribed displacement up to the initial state.
-/

noncomputable section

namespace Kirchhoff.Domains.Spacetime

open Set MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {Ω : Set (Space d)} {T : ℝ}

private theorem right_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {W : ℝ → E} (hw : ContinuousOn W (Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) (hi : IntervalIntegrable W volume 0 t) :
    HasDerivWithinAt (fun s => ∫ r in (0 : ℝ)..s, W r) (W t) (Ici 0) t := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst t
    have hmem : Ico 0 T ∈ 𝓝[>] (0 : ℝ) :=
      mem_of_superset (Ioo_mem_nhdsGT ht.2) Ioo_subset_Ico_self
    exact intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi 0) hi
      ⟨Ico 0 T, hmem, hw.aestronglyMeasurable measurableSet_Ico⟩
      ((hw 0 ht).mono_of_mem_nhdsWithin hmem)
  · have hmem := Ico_mem_nhds h ht.2
    exact (intervalIntegral.integral_hasDerivAt_right hi
      ⟨Ico 0 T, hmem, hw.aestronglyMeasurable measurableSet_Ico⟩
      (hw.continuousAt hmem)).hasDerivWithinAt

theorem deriv_V (hΩ : IsOpen Ω) {U W : ℝ → V Ω}
    (hw : ContinuousOn W (Ico 0 T))
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun r => V.val (U r)) (V.val (W t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt U (W t) (Ici 0) t := by
  have sub {s : ℝ} (hs : s ∈ Ico 0 T) : Icc 0 s ⊆ Ico 0 T :=
    fun _ hr => ⟨hr.1, hr.2.trans_lt hs.2⟩
  have hi (s : ℝ) (hs : s ∈ Ico 0 T) : IntervalIntegrable W volume 0 s :=
    ContinuousOn.intervalIntegrable (hw.mono (by rw [uIcc_of_le hs.1]; exact sub hs))
  have hpr (s : ℝ) (hs : s ∈ Ico 0 T) :
      U s = (∫ r in (0 : ℝ)..s, W r) + U 0 := by
    apply (V.injective_proj hΩ)
    rw [map_add, ← (V.proj Ω).intervalIntegral_comp_comm (hi s hs), ← sub_eq_iff_eq_add]
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
    · intro r hr
      exact (hd r (sub hs hr)).continuousWithinAt.mono Icc_subset_Ici_self
    · intro r hr
      exact (hd r (sub hs (Ioo_subset_Icc_self hr))).mono
        (fun _ hx => hr.1.le.trans hx.le)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hs.1]
      exact (V.proj Ω).continuous.comp_continuousOn (hw.mono (sub hs))
  refine ((right_primitive hw ht (hi t ht)).add_const (U 0)).congr_of_eventuallyEq ?_ (hpr _ ht)
  have hmem : Ico 0 T ∈ 𝓝[Ici 0] t := inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2)
  filter_upwards [hmem] with s hs using hpr s hs

end Kirchhoff.Domains.Spacetime
