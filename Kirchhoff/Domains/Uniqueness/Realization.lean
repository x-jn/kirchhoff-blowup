module

public import Kirchhoff.Domains.Spacetime.Slices
public import Kirchhoff.Domains.Uniqueness.Stability

@[expose] public section

/-!
# Comparing pointwise representatives

The graph projection is injective. Hence a pair of Lebesgue representatives
determines at most one state. Equality of states gives equality everywhere
on the closure for representatives continuous up to the boundary.
-/

noncomputable section

namespace Kirchhoff.Domains

open Set MeasureTheory Filter
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {T S t : ℝ}
  {u v w z : ℝ → Space d → ℝ} {u₀ u₁ : Space d → ℝ}

namespace StrongPath

def Represents (a : StrongPath Ω T) (u v : ℝ → Space d → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, (V.val (a.state t).1 : Space d → ℝ) =ᵐ[μ Ω] u t ∧
    ((a.state t).2 : Space d → ℝ) =ᵐ[μ Ω] v t

theorem state_ext (hΩ : IsOpen Ω) {p q : V Ω × H Ω}
    (h : (V.val p.1 : Space d → ℝ) =ᵐ[μ Ω] V.val q.1)
    (k : (p.2 : Space d → ℝ) =ᵐ[μ Ω] q.2) : p = q :=
  Prod.ext (V.injective_proj hΩ (Lp.ext h)) (Lp.ext k)

variable {a : StrongPath Ω T} {b : StrongPath Ω S}

theorem Represents.congr (ha : a.Represents u v) (hb : b.Represents w z)
    (hu : SmoothSolution Ω u v T u₀ u₁) (hw : SmoothSolution Ω w z S u₀ u₁)
    (hΩ : IsOpen Ω) (ht : t ∈ Ico 0 T) (hs : t ∈ Ico 0 S) : a.state t = b.state t := by
  have ht₀ : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hs₀ : (0 : ℝ) ∈ Ico 0 S := ⟨le_rfl, hs.1.trans_lt hs.2⟩
  have h₀ : ∀ᵐ x ∂μ Ω, u 0 x = w 0 x ∧ v 0 x = z 0 x := by
    filter_upwards [ae_restrict_mem (μ := volume) hΩ.measurableSet] with x hx
    obtain ⟨h₁, h₂⟩ := hu.initial x (subset_closure hx)
    obtain ⟨h₃, h₄⟩ := hw.initial x (subset_closure hx)
    exact ⟨h₁.trans h₃.symm, h₂.trans h₄.symm⟩
  have hu₀ : u 0 =ᵐ[μ Ω] w 0 := h₀.mono fun _ h => h.1
  have hv₀ : v 0 =ᵐ[μ Ω] z 0 := h₀.mono fun _ h => h.2
  apply a.unique b _ ht hs
  exact state_ext hΩ
    ((ha 0 ht₀).1.trans (hu₀.trans (hb 0 hs₀).1.symm))
    ((ha 0 ht₀).2.trans (hv₀.trans (hb 0 hs₀).2.symm))

end StrongPath

namespace SmoothSolution

theorem unique_of_paths (hu : SmoothSolution Ω u v T u₀ u₁)
    (hw : SmoothSolution Ω w z S u₀ u₁) (hΩ : IsOpen Ω)
    {a : StrongPath Ω T} {b : StrongPath Ω S} (ha : a.Represents u v) (hb : b.Represents w z)
    (ht : t ∈ Ico 0 T) (hs : t ∈ Ico 0 S) (x : Space d) (hx : x ∈ closure Ω) :
    u t x = w t x ∧ v t x = z t x := by
  have h := ha.congr hb hu hw hΩ ht hs
  obtain ⟨h₁, h₂⟩ := ha t ht
  rw [h] at h₁ h₂
  by_cases hmem : x ∈ Ω
  · have hsub : Ω ⊆ closure (interior Ω) := by rw [hΩ.interior_eq]; exact subset_closure
    exact ⟨Measure.eqOn_of_ae_eq (h₁.symm.trans (hb t hs).1)
      ((Spacetime.smooth_slice hu.smoothU ht).continuousOn.mono subset_closure)
      ((Spacetime.smooth_slice hw.smoothU hs).continuousOn.mono subset_closure) hsub hmem,
      Measure.eqOn_of_ae_eq (h₂.symm.trans (hb t hs).2)
      ((Spacetime.smooth_slice hu.smoothV ht).continuousOn.mono subset_closure)
      ((Spacetime.smooth_slice hw.smoothV hs).continuousOn.mono subset_closure) hsub hmem⟩
  · have hfr : x ∈ frontier Ω := ⟨hx, fun h => hmem (interior_subset h)⟩
    obtain ⟨h₃, h₄⟩ := hu.boundary t ht x hfr
    obtain ⟨h₅, h₆⟩ := hw.boundary t hs x hfr
    exact ⟨h₃.trans h₅.symm, h₄.trans h₆.symm⟩

/-- Any continuation across the right endpoint would provide a strong left
limit, even if the original energy path is given by a different construction. -/
theorem continuation_limit (hu : SmoothSolution Ω u v T u₀ u₁)
    (hw : SmoothSolution Ω w z S u₀ u₁) (hΩ : IsOpen Ω)
    {a : StrongPath Ω T} {b : StrongPath Ω S} (ha : a.Represents u v) (hb : b.Represents w z)
    (hT : 0 < T) (hTS : T < S) (Z : ℝ → V Ω × H Ω)
    (hZ : ∀ t ∈ Ico 0 T, (V.val (Z t).1 : Space d → ℝ) =ᵐ[μ Ω] u t ∧
      ((Z t).2 : Space d → ℝ) =ᵐ[μ Ω] v t) :
    Tendsto Z (𝓝[<] T) (𝓝 (b.state T)) := by
  have hcont : ContinuousAt b.state T :=
    (b.continuous_state T ⟨hT.le, hTS⟩).continuousAt (Ico_mem_nhds hT hTS)
  apply (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [Ico_mem_nhdsLT hT] with r hr
  rw [← ha.congr hb hu hw hΩ hr ⟨hr.1, hr.2.trans hTS⟩]
  exact StrongPath.state_ext hΩ ((ha r hr).1.trans (hZ r hr).1.symm)
    ((ha r hr).2.trans (hZ r hr).2.symm)

end SmoothSolution
end Kirchhoff.Domains
