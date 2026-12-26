module

public import Kirchhoff.Domains.Embedding.Bounds
public import Kirchhoff.Domains.Jets.Approximation

/-!
# Closed-patch derivatives of the averaged limits

For each jet we subtract the first scale derivative multiplied by the
scale. The resulting approximants have quadratic error on the closed patch
and bounded second spatial derivatives throughout the surrounding tube.
Thus their limits have the prescribed relative Fréchet derivatives.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

variable {d : ℕ} {I : Type} {Ω A : Set (Space d)}
  {U : Opens (Space d)} {ρ : I → ℝ}

namespace Controlled

theorem vanishes {δ : ℝ} {F : ℝ → Space d → ℝ} (h : Controlled A δ F) (hδ : 0 < δ)
    {x : Space d} (hx : x ∈ A) :
    Tendsto (fun s => s * F s x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B, _, hb⟩ := h
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun s => s * B) (𝓝[>] 0) (𝓝 0) by simpa using ht.mul_const B)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_pos hs.1]
  exact mul_le_mul_of_nonneg_left (hb s hs x
    ⟨x, hx, by rw [sub_self, norm_zero]; exact mul_nonneg hδ.le hs.1.le⟩) hs.1.le

end Controlled

namespace LocalJet

variable (P : LocalJet Ω U ρ) (c : Cone U A)

/-- The extra prefix `q` distinguishes differentiation in the center from
the coordinate factor introduced by differentiation in the scale. -/
def rate (φ : Kernel d) (w q : List (Fin d)) (a : I) (s : ℝ) (x : Space d) : ℝ :=
  ∑ i, (φ.weight i).avg (P.v (q ++ i :: w) a) s x

def corrected (w q : List (Fin d)) (a : I) (s : ℝ) (x : Space d) : ℝ :=
  c.φ.avg (P.v (q ++ w) a) s x - s * P.rate c.φ w q a s x

theorem rate_bound (hb : Bornology.IsBounded Ω) (w q : List (Fin d)) (a : I)
    (φ : Kernel d) (hφ : tsupport φ.f ⊆ tsupport c.φ.f) :
    Controlled A c.δ (P.rate φ w q a) :=
  Controlled.sum (fun i => P.controlled c hb (q ++ i :: w) a (φ.weight i)
    ((φ.weight_support i).trans hφ))

theorem corrected_bound (hb : Bornology.IsBounded Ω) (w q : List (Fin d)) (a : I) :
    Controlled A c.δ (P.corrected c w q a) :=
  (P.controlled c hb (q ++ w) a c.φ Subset.rfl).correct
    (P.rate_bound c hb w q a c.φ Subset.rfl)

theorem corrected_diff (hb : Bornology.IsBounded Ω) (w q : List (Fin d)) (a : I)
    (s : ℝ) (hs : s ∈ Ioc 0 1) (z : Space d) (hz : Tube A c.δ s z) :
    HasFDerivAt (P.corrected c w q a s)
      (vec (fun i => P.corrected c w (i :: q) a s z)) z := by
  have hf := (c.φ.diff hb (P.der (q ++ w) a) hs.1 (c.fits hs hz)).2
  have hg (i : Fin d) := ((c.φ.weight i).diff hb (P.der (q ++ i :: w) a) hs.1
    (x := z) (fun y hy => c.fits hs hz y (c.φ.weight_support i hy))).2
  have hd := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hg i)
  refine (hf.sub (hd.const_mul s)).congr_fderiv ?_
  suffices h : ∀ i : Fin d,
      (vec (fun i => c.φ.avg (P.v (i :: (q ++ w)) a) s z) -
        s • ∑ j, vec (fun i => (c.φ.weight j).avg (P.v (i :: (q ++ j :: w)) a) s z))
          (dir i) = P.corrected c w (i :: q) a s z by
    apply ContinuousLinearMap.ext
    intro y
    rw [← sum_coord_apply _ y]
    simp only [h]
    simp [vec, mul_comm]
  intro i
  simp [corrected, rate, vec, dir]

/-- The second scale derivative is another sum of averages on the same tube. -/
def acceleration (w : List (Fin d)) (a : I) (s : ℝ) (x : Space d) : ℝ :=
  ∑ i, P.rate (c.φ.weight i) (i :: w) [] a s x

theorem acceleration_bound (hb : Bornology.IsBounded Ω) (w : List (Fin d)) (a : I) :
    Controlled A c.δ (P.acceleration c w a) :=
  Controlled.sum (fun i => P.rate_bound c hb (i :: w) [] a (c.φ.weight i)
    (c.φ.weight_support i))

theorem acceleration_deriv (hb : Bornology.IsBounded Ω) (w : List (Fin d)) (a : I)
    (s : ℝ) (hs : s ∈ Ioc 0 1) (x : Space d) (hx : Tube A c.δ s x) :
    HasDerivAt (fun r => P.rate c.φ w [] a r x) (P.acceleration c w a s x) s := by
  unfold acceleration rate
  apply HasDerivAt.fun_sum
  intro i _
  exact ((c.φ.weight i).diff hb (P.der (i :: w) a) hs.1
    (fun y hy => c.fits hs hx y (c.φ.weight_support i hy))).1

theorem center_mem {x : Space d} (hx : x ∈ A) {s : ℝ} (hs : 0 < s) :
    Tube A c.δ s x :=
  ⟨x, hx, by rw [sub_self, norm_zero]; exact mul_nonneg c.pos.le hs.le⟩

/-- The original and corrected averages have the same limit. On the
whole patch the latter have the error required for relative derivatives. -/
theorem approximation (hb : Bornology.IsBounded Ω) (w : List (Fin d)) (a : I) :
    ∃ f : Space d → ℝ,
      (∀ x ∈ A, Tendsto (fun s => c.φ.avg (P.v w a) s x) (𝓝[>] 0) (𝓝 (f x))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x ∈ A,
        |P.corrected c w [] a s x - f x| ≤ C * s ^ 2 := by
  obtain ⟨B, hB, h₁⟩ := P.rate_bound c hb w [] a c.φ Subset.rfl
  obtain ⟨C, hC, h₂⟩ := P.acceleration_bound c hb w a
  have hv (x : Space d) (hx : x ∈ A) := scale_limit
    (F := fun s => c.φ.avg (P.v w a) s x)
    (G := fun s => P.rate c.φ w [] a s x)
    (J := fun s => P.acceleration c w a s x) hB hC
    (fun s hs => (c.φ.diff hb (P.der w a) hs.1 (c.fits hs (center_mem c hx hs.1))).1)
    (fun s hs => P.acceleration_deriv c hb w a s hs x (center_mem c hx hs.1))
    (fun s hs => h₁ s hs x (center_mem c hx hs.1))
    (fun s hs => h₂ s hs x (center_mem c hx hs.1))
  choose! f hf h using hv
  exact ⟨f, hf, C, hC, fun s hs x hx => h x hx s hs⟩

/-- All limits are taken using the same averaging kernel. Consecutive
coordinate limits are genuine derivatives, also at a boundary point. -/
theorem local_limits (hb : Bornology.IsBounded Ω) :
    ∃ f : List (Fin d) → I → Space d → ℝ,
      (∀ w a, ∀ x ∈ A, Tendsto (fun s => c.φ.avg (P.v w a) s x)
        (𝓝[>] 0) (𝓝 (f w a x))) ∧
      (∀ w a, ∀ x ∈ A, HasFDerivWithinAt (f w a) (vec (fun i => f (i :: w) a x)) A x) ∧
      ∀ w, ∃ C : ℝ, 0 ≤ C ∧ ∃ n : ℕ, ∀ a, ∀ x ∈ A,
        |f w a x| ≤ C * (1 + |ρ a|) ^ n := by
  choose f hf he using P.approximation c hb
  refine ⟨f, hf, ?_, ?_⟩
  · intro w a
    refine approx_hasFDerivWithinAt (f := f w a) (v := fun x i => f (i :: w) a x)
      (F := P.corrected c w [] a) (G := fun s x i => P.corrected c w [i] a s x)
      (H := fun s x i j => P.corrected c w [j, i] a s x) c.pos
      (P.corrected_diff c hb w [] a)
      (fun s hs z hz i => P.corrected_diff c hb w [i] a s hs z hz)
      (fun i j => P.corrected_bound c hb w [j, i] a) (he w a) ?_
    intro x hx i
    have hv := (P.rate_bound c hb w [i] a c.φ Subset.rfl).vanishes c.pos hx
    have hd := (hf (i :: w) a x hx).sub hv
    rw [sub_zero] at hd
    exact hd
  · intro w
    obtain ⟨B, ⟨C, hC, n, hpoly⟩, _, h⟩ := P.estimate c hb w c.φ Subset.rfl
    refine ⟨C, hC, n, fun a x hx => ?_⟩
    apply le_of_tendsto (hf w a x hx).abs
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    exact (h a s hs x (center_mem c hx hs.1)).trans
      ((le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hpoly a))

end LocalJet

end Kirchhoff.Domains.Embedding
