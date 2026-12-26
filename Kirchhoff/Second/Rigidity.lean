module

public import Kirchhoff.Second.Relative

@[expose] public section

/-! # Energy rigidity before the singular time

On each smaller closed interval the relative energy estimate identifies a weak
solution with its regular reference if the initial states agree and the weak
energy stays below its initial value. Strong continuity at the right endpoint
would then supply the missing limit of the reference trajectory.
-/

noncomputable section
namespace Kirchhoff.Second
open Set Filter
open scoped Topology

variable {T τ : ℝ} {V Y : ℝ → X}

/-- Restriction preserves both the strong continuity and the modal equations,
including their one-sided derivatives at the new right endpoint. -/
theorem Weak.restrict (hV : Weak T V) (hτ : τ ≤ T) : Weak τ V := by
  have hi : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc_right hτ
  refine ⟨hV.cont.mono hi, fun t ht n => ?_⟩
  obtain ⟨hx, hv⟩ := hV.ode t (hi ht) n
  exact ⟨hx.mono hi, hv.mono hi⟩

theorem Weak.tendsto_left (hV : Weak T V) (hT : 0 < T) :
    Tendsto V (𝓝[<] T) (𝓝 (V T)) :=
  (hV.cont T (right_mem_Icc.mpr hT.le)).tendsto.mono_left
    (nhdsWithin_le_of_mem (Icc_mem_nhdsLT hT))

private theorem equal_of_sq_le_zero {z w : X} (hs : sq (z - w) ≤ 0) : z = w := by
  rw [sq, Prod.fst_sub, Prod.snd_sub] at hs
  have h₁ : ‖z.1 - w.1‖ ^ 2 ≤ 0 := (le_add_of_nonneg_right (sq_nonneg _)).trans hs
  have h₂ : ‖z.2 - w.2‖ ^ 2 ≤ 0 := (le_add_of_nonneg_left (sq_nonneg _)).trans hs
  exact Prod.ext (by simpa [sub_eq_zero] using h₁.antisymm (sq_nonneg _))
    (by simpa [sub_eq_zero] using h₂.antisymm (sq_nonneg _))

/-- Weak–strong uniqueness under the energy bound relative to time zero. -/
theorem Regular.eqOn_of_initial_bound (hY : Regular τ Y) (hτ : 0 < τ)
    (hV : Weak τ V) (h0 : V 0 = Y 0)
    (he : ∀ t ∈ Icc 0 τ, energy (V t) ≤ energy (V 0)) :
    EqOn V Y (Icc 0 τ) := by
  obtain ⟨_, _, hC⟩ := hY.stability hτ (energy (V 0))
  intro t ht
  apply equal_of_sq_le_zero
  simpa [h0, rel] using hC V hV le_rfl he t ht

/-- Agreement holds on the entire common half-open interval. -/
theorem Weak.eqOn_regular_Ico (hV : Weak T V)
    (h : ∀ τ ∈ Ico 0 T, Regular τ Y) (h0 : V 0 = Y 0)
    (he : ∀ t ∈ Ico 0 T, energy (V t) ≤ energy (V 0)) :
    EqOn V Y (Ico 0 T) := by
  intro t ht
  obtain ⟨τ, htτ, hτT⟩ := exists_between ht.2
  have hτ := ht.1.trans_lt htτ
  exact (h τ ⟨hτ.le, hτT⟩).eqOn_of_initial_bound hτ (hV.restrict hτT.le)
    h0 (fun r hr => he r ⟨hr.1, hr.2.trans_lt hτT⟩) ⟨ht.1, htτ.le⟩

/-- An upper bound on the half-open interval suffices. The argument uses
only continuity of the weak trajectory at the right endpoint. -/
theorem Weak.initial_bound_limit (hV : Weak T V) (hT : 0 < T)
    (h : ∀ τ ∈ Ico 0 T, Regular τ Y) (h0 : V 0 = Y 0)
    (he : ∀ t ∈ Ico 0 T, energy (V t) ≤ energy (V 0)) :
    Tendsto Y (𝓝[<] T) (𝓝 (V T)) := by
  refine (hV.tendsto_left hT).congr' ?_
  filter_upwards [Ico_mem_nhdsLT hT] with t ht
  exact hV.eqOn_regular_Ico h h0 he ht

/-- A strongly continuous weak solution reaching the singular time with the
same initial state must exceed its initial energy strictly before that time. -/
theorem overshoot {T : ℝ} {Y : ℝ → X} (hT : 0 < T)
    (h : ∀ τ ∈ Ico 0 T, Regular τ Y) (hno : ∀ p : X, ¬ Tendsto Y (𝓝[<] T) (𝓝 p))
    {V : ℝ → X} (hV : Weak T V) (h0 : V 0 = Y 0) :
    ∃ t ∈ Ico 0 T, energy (V 0) < energy (V t) := by
  by_contra hn
  exact hno (V T) (hV.initial_bound_limit hT h h0 fun t ht =>
    le_of_not_gt fun hlt => hn ⟨t, ht, hlt⟩)

end Kirchhoff.Second
