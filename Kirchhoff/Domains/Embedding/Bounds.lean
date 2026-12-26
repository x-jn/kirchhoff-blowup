module

public import Kirchhoff.Domains.Embedding.Scale
public import Kirchhoff.Domains.Mollifier.Diff
public import Kirchhoff.Domains.Regularity.Poly

/-!
# Uniform bounds for derivatives of inward averages

The scale derivative of each average is a finite sum of averages of
coordinate derivatives with the kernel multiplied by one coordinate.
The supports only shrink. We apply the gain in the scale variable to this
whole family at once, retaining polynomial bounds in the spectral parameter.
-/

@[expose] public noncomputable section

namespace Kirchhoff.Domains.Embedding

open MeasureTheory Set TopologicalSpace Regularity

variable {d : ℕ} {I : Type} {Ω A : Set (Space d)}
  {U : Opens (Space d)} {ρ : I → ℝ}

/-- All coordinate derivatives represented by square-integrable functions
on an open patch, with control uniform over the spectral family. -/
structure LocalJet (Ω : Set (Space d)) (U : Opens (Space d)) (ρ : I → ℝ) where
  v : List (Fin d) → I → H Ω
  poly : ∀ w, Poly ρ (v w)
  der : ∀ w a i, Weak.der i (Weak.ofL2 U (v w a)) = Weak.ofL2 U (v (i :: w) a)

namespace LocalJet

variable (P : LocalJet Ω U ρ) (c : Cone U A)

/-- The center can vary in the full tube at this scale. -/
def Bounded (k : ℕ) : Prop :=
  ∀ (w : List (Fin d)) (φ : Kernel d), tsupport φ.f ⊆ tsupport c.φ.f →
    ∃ B : I → ℝ, Poly ρ B ∧ (∀ a, 0 ≤ B a) ∧
      ∀ a, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, Tube A c.δ (t ^ 2) z →
        |φ.avg (P.v w a) (t ^ 2) z| ≤ B a / t ^ k

theorem initial (hb : Bornology.IsBounded Ω) : P.Bounded c (2 * d) := by
  intro w φ _
  obtain ⟨C, hC, hφ⟩ := φ.bound hb
  have hv : Poly ρ (fun a => ‖P.v w a‖) :=
    (P.poly w).of_le (fun _ => (norm_norm _).le)
  refine ⟨fun a => C * ‖P.v w a‖, (Poly.const ρ C).mul hv,
    fun a => mul_nonneg hC (norm_nonneg _), ?_⟩
  intro a t ht z _
  rw [pow_mul]
  exact hφ _ _ (pow_pos ht.1 2) z

/-- Enlargement of the averaging scale preserves admissibility at the
same center. -/
theorem tube_mono {t r : ℝ} {z : Space d} (ht : 0 < t)
    (hz : Tube A c.δ (t ^ 2) z) (hr : t ≤ r) :
    Tube A c.δ (r ^ 2) z := by
  obtain ⟨x, hx, he⟩ := hz
  exact ⟨x, hx, he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.le hr 2) c.pos.le)⟩

/-- The gain uses precisely the same class of kernels as the original bound. -/
theorem improve (hb : Bornology.IsBounded Ω) {k : ℕ}
    (h : P.Bounded c (k + 1)) : P.Bounded c k := by
  intro w φ hφ
  obtain ⟨B, hB, hB₀, he⟩ := h w φ hφ
  choose D hD hD₀ hD' using fun i : Fin d => h (i :: w) (φ.weight i)
    ((φ.weight_support i).trans hφ)
  let C : I → ℝ := fun a => ∑ i, D i a
  have hC : Poly ρ C := Poly.sum hD
  have hC₀ (a : I) : 0 ≤ C a := Finset.sum_nonneg fun i _ => hD₀ i a
  refine ⟨fun a => B a + 2 * C a, hB.add ((Poly.const ρ (2 : ℝ)).mul hC),
    fun a => add_nonneg (hB₀ a) (mul_nonneg (by norm_num) (hC₀ a)), ?_⟩
  intro a t ht z hz
  have htube (r : ℝ) (hr : r ∈ Icc t 1) : Tube A c.δ (r ^ 2) z :=
    tube_mono c ht.1 hz hr.1
  have htime (r : ℝ) (hr : r ∈ Icc t 1) : r ∈ Ioc (0 : ℝ) 1 :=
    ⟨ht.1.trans_le hr.1, hr.2⟩
  refine scale_gain (F := fun s => φ.avg (P.v w a) s z)
    (G := fun s => ∑ i, (φ.weight i).avg (P.v (i :: w) a) s z)
    ht (hB₀ a) (hC₀ a) ?_ ?_ ?_
  · simpa using he a 1 (right_mem_Ioc.mpr zero_lt_one) z (htube 1 (right_mem_Icc.mpr ht.2))
  · intro r hr
    have hsq : r ^ 2 ∈ Ioc (0 : ℝ) 1 :=
      ⟨pow_pos (htime r hr).1 _, pow_le_one₀ (htime r hr).1.le hr.2⟩
    exact (φ.diff hb (P.der w a) hsq.1
      (fun y hy => c.fits hsq (htube r hr) y (hφ hy))).1
  · intro r hr
    unfold C
    rw [Finset.sum_div]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum
      fun i _ => hD' i a r (htime r hr) z (htube r hr)

theorem uniform (hb : Bornology.IsBounded Ω) : P.Bounded c 0 := by
  have h (k : ℕ) : P.Bounded c k → P.Bounded c 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun h => ih (P.improve c hb h)
  exact h _ (P.initial c hb)

/-- Polynomial bounds hold for every scale, with no loss as it tends to zero. -/
theorem estimate (hb : Bornology.IsBounded Ω) (w : List (Fin d))
    (φ : Kernel d) (hφ : tsupport φ.f ⊆ tsupport c.φ.f) :
    ∃ B : I → ℝ, Poly ρ B ∧ (∀ a, 0 ≤ B a) ∧
      ∀ a, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z, Tube A c.δ s z → |φ.avg (P.v w a) s z| ≤ B a := by
  obtain ⟨B, hp, hB, h⟩ := P.uniform c hb w φ hφ
  refine ⟨B, hp, hB, ?_⟩
  intro a s hs z hz
  have ht : Real.sqrt s ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos_of_pos hs.1, Real.sqrt_le_one.mpr hs.2⟩
  revert hz
  simpa only [Real.sq_sqrt hs.1.le, pow_zero, div_one] using h a (Real.sqrt s) ht z

end LocalJet

/-- A bound independent of both the scale and the perturbed center. -/
def Controlled (A : Set (Space d)) (δ : ℝ) (F : ℝ → Space d → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ioc (0 : ℝ) 1, ∀ z, Tube A δ s z → |F s z| ≤ C

namespace Controlled

variable {δ : ℝ} {F G : ℝ → Space d → ℝ}

theorem sum {ι : Type} [Fintype ι] {g : ι → ℝ → Space d → ℝ}
    (h : ∀ i, Controlled A δ (g i)) :
    Controlled A δ (fun s z => ∑ i, g i s z) := by
  unfold Controlled at h
  choose C hC h using h
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC i), fun s hs z hz => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun i _ => h i s hs z hz

theorem correct (hF : Controlled A δ F) (hG : Controlled A δ G) :
    Controlled A δ (fun s z => F s z - s * G s z) := by
  obtain ⟨B, hB, hF⟩ := hF
  obtain ⟨C, hC, hG⟩ := hG
  refine ⟨B + C, add_nonneg hB hC, fun s hs z hz => ?_⟩
  refine (abs_sub _ _).trans (add_le_add (hF s hs z hz) ?_)
  rw [abs_mul, abs_of_pos hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hG s hs z hz)

end Controlled

namespace LocalJet

variable (P : LocalJet Ω U ρ) (c : Cone U A)

theorem controlled (hb : Bornology.IsBounded Ω) (w : List (Fin d)) (a : I)
    (φ : Kernel d) (hφ : tsupport φ.f ⊆ tsupport c.φ.f) :
    Controlled A c.δ (φ.avg (P.v w a)) := by
  obtain ⟨B, _, hB, h⟩ := P.estimate c hb w φ hφ
  exact ⟨B a, hB a, h a⟩

end LocalJet

end Kirchhoff.Domains.Embedding
