module

public import Kirchhoff.Domains.Reconstruction.Spatial

@[expose] public section

/-!
# Time derivatives and the wave equation with modal strain
-/

noncomputable section

namespace Kirchhoff.Domains.DirichletBasis

open Set Filter RealModes
open scoped Topology ContDiff

variable {d : ℕ} {Ω : Set (Space d)} {B : DirichletBasis Ω}
  {f : B.ι → Space d → ℝ} {e : ℕ ↪ B.ι}

private theorem Regular.derives_series (h : B.Regular f) (o : Orbit (B.ν ∘ e))
    {T : ℝ} {a b : ℝ → ℕ → ℝ} (ha : RapidOn T a) (hb : RapidOn T b)
    (hd : TimeJet.Derives T a b) (t : ℝ) (ht : t ∈ Ico 0 T)
    {x : Space d} (hx : x ∈ closure Ω) :
    HasDerivWithinAt (fun s => B.series e f (a s) x) (B.series e f (b t) x) (Ici 0) t :=
  (h.rapid_times_mode o ha hx).hasDerivWithinAt_tsum (h.rapid_times_mode o hb hx)
    (fun s hs n => (hd s hs n).mul_const _) t ht

/-- The closed-domain velocity is the one-sided derivative on the initial face. -/
theorem Regular.time_wave (h : B.Regular f) (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e))
    (t : ℝ) (ht : t ∈ Ico 0 o.T) (x : Space d) (hx : x ∈ closure Ω) :
    HasDerivWithinAt (fun s => B.wave e f o s x) (B.speed e f o t x) (Ici 0) t :=
  h.derives_series o (o.rapid_div_freq o.motion.rapidX) o.motion.rapidV o.du t ht hx

theorem Regular.time_speed (h : B.Regular f) (hΩ : SmoothBounded Ω)
    (e : ℕ ↪ B.ι) (o : Orbit (B.ν ∘ e))
    (t : ℝ) (ht : t ∈ Ico 0 o.T) (x : Space d) (hx : x ∈ Ω) :
    HasDerivWithinAt (fun s => B.speed e f o s x)
      (-(1 + modalStrain o.x t) * negLap (B.wave e f o t) x) (Ici 0) t := by
  let A (s : ℝ) (n : ℕ) := -B.ν (e n) * (1 + modalStrain o.x s) * o.x s n
  have ha : RapidOn o.T A := by
    have hν := (o.jet_mul_freq (o.jetX 0)).rapid
    apply ((hν.add (o.motion.rapidX.modalStrain_mul hν)).const_mul (-1)).congr
    intro s _ n
    simp only [A, Function.comp_apply]
    ring
  have he : -(1 + modalStrain o.x t) * negLap (B.wave e f o t) x = B.series e f (A t) x := by
    rw [h.negLap_wave hΩ e o ht hx, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold A
    ring
  rw [he]
  exact h.derives_series o o.motion.rapidV ha o.motion.dv t ht (subset_closure hx)

end Kirchhoff.Domains.DirichletBasis
