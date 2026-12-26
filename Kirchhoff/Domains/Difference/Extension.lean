module

public import Kirchhoff.Domains.Commutator.Mul
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Zero extension of functions on the Dirichlet domain

Both components of the graph can be compared on the whole Euclidean space.
For a compactly supported test this extension recovers the test and each
of its ordinary first derivatives, without a measure on the boundary.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains

open MeasureTheory Filter Set

variable {d : ℕ} {Ω : Set (Space d)}

theorem zeroExt_mem (ho : IsOpen Ω) (u : H Ω) :
    MemLp (Ω.indicator u) 2 volume :=
  (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)

/-- Extension by zero as an isometry of real Lebesgue spaces. -/
def zeroExt (ho : IsOpen Ω) : H Ω →ₗᵢ[ℝ] Full d where
  toFun u := (zeroExt_mem ho u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (zeroExt_mem ho (u + v)).coeFn_toLp.trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).mp
      (Lp.coeFn_add u v)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [(zeroExt_mem ho u).coeFn_toLp, (zeroExt_mem ho v).coeFn_toLp]
      with x hu hv
    by_cases hx : x ∈ Ω <;> simp [hu, hv, hx]
  map_smul' a u := by
    apply Lp.ext
    refine (zeroExt_mem ho (a • u)).coeFn_toLp.trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).mp
      (Lp.coeFn_smul a u)).trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [(zeroExt_mem ho u).coeFn_toLp] with x hu
    by_cases hx : x ∈ Ω <;> simp [hu, hx]
  norm_map' u := by
    change ‖(zeroExt_mem ho u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def,
      eLpNorm_indicator_eq_eLpNorm_restrict ho.measurableSet.nullMeasurableSet]

theorem zeroExt_ae (ho : IsOpen Ω) (f : H Ω) :
    zeroExt ho f =ᵐ[volume] Ω.indicator f :=
  (zeroExt_mem ho f).coeFn_toLp

theorem zeroExt_restrict (ho : IsOpen Ω) (f : H Ω) :
    zeroExt ho f =ᵐ[μ Ω] f :=
  (zeroExt_ae ho f).restrict.trans (indicator_ae_eq_restrict ho.measurableSet.nullMeasurableSet)

theorem Test.zeroExt_val (φ : Test Ω) (ho : IsOpen Ω) :
    zeroExt ho φ.val =ᵐ[volume] φ.f := by
  refine (zeroExt_ae ho φ.val).trans ?_
  refine ((ae_eq_restrict_iff_indicator_ae_eq ho.measurableSet).mp φ.val_ae).trans ?_
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ Ω
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      exact (image_eq_zero_of_notMem_tsupport (fun h => hx (φ.inside h))).symm

theorem Test.zeroExt_grad (φ : Test Ω) (ho : IsOpen Ω) (j : Fin d) :
    zeroExt ho (φ.grad j) =ᵐ[volume] partialD j φ.f :=
  (φ.der j).zeroExt_val ho

end Kirchhoff.Domains
