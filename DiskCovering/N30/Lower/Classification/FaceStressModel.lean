module

public import DiskCovering.N30.Lower.Classification.FaceResolvedCoverStress
public import DiskCovering.N30.Lower.Classification.FaceRodCover
public import DiskCovering.Geometry.Circle.CircleIntersection
public import DiskCovering.Geometry.Basic.Projection

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.FaceStressModel
open Geometry.Circle (sqDist_scale)
open Geometry.Basic (cross sqNorm sqNorm_scale vsmul)
open Geometry.Radial (RadialStrictVoronoiCover)

open Filter DiskCovering.N30.Lower.Classification.FaceResolvedCoverStress
open scoped BigOperators Topology Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Each radius row keeps an independent face leg, or one of the two real legs
of its switch. Coincident positions do not identify distinct incidence labels. -/
abbrev Leg := (Σ f : D.Face, {i : Fin D.m // i ∈ f.val}) ⊕ (Fin D.B × Bool)

structure State where
  Q : ℝ
  c : Fin D.m → Point
  w : D.Face → Point
  q : Fin D.B → Point

variable {D} in
def State.row (s : State D) : Leg D → ℝ
  | .inl ⟨f,j⟩ => sqDist (s.w f) (s.c j.val) - 1
  | .inr (i,false) => sqDist (s.q i) (s.c (D.boundary.owner i)) - 1
  | .inr (i,true) => sqDist (s.q i) (s.c (D.boundary.owner (D.boundary.next i))) - 1

def WeakAdmissible (s : State D) : Prop :=
  1 < s.Q ∧ (∀ i, sqNorm (s.q i) = s.Q^2) ∧
    (∀ i, 0 ≤ cross (s.q i) (s.q (D.boundary.next i))) ∧
    ∃ i, 0 < cross (s.q i) (s.q (D.boundary.next i))

def Admissible (s : State D) : Prop :=
  1 < s.Q ∧ (∀ i, sqNorm (s.q i) = s.Q^2) ∧
    ∀ i, 0 < cross (s.q i) (s.q (D.boundary.next i))

/-- Row feasibility in inverse-radius coordinates implies coverage of the whole
physical unit disk. This supplies the local-sufficiency hypothesis of the multiplier
theorem for every path whose switches retain their order. -/
theorem sufficient_weak (s : State D) (h : WeakAdmissible D s) (hr : ∀ l, s.row l ≤ 0) :
    feasible D.m s.Q⁻¹ := by
  have hQ : 0 < s.Q := zero_lt_one.trans h.1
  have inv : 0 < s.Q⁻¹ := inv_pos.mpr hQ
  have inv' : s.Q⁻¹ < 1 := (inv_lt_one₀ hQ).mpr h.1
  let scale := vsmul s.Q⁻¹
  refine ⟨fun i => scale (s.c i),DiskCovering.N30.Lower.Classification.FaceRodCover.covers_of_weak_rods D _ (fun i => scale (s.q i))
    (fun f => scale (s.w f)) inv.le (by nlinarith [mul_pos (sub_pos.mpr inv') (by linarith : 0<1+s.Q⁻¹)]) ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    change sqNorm (vsmul _ (s.q i)) = 1
    rw [sqNorm_scale,h.2.1 i,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hQ.ne')]
  · intro i
    have he : ∀ a b : Point, cross (scale a) (scale b) = s.Q⁻¹^2*cross a b := by
      intro a b; dsimp [scale,cross,vsmul]; ring
    rw [he]
    exact mul_nonneg (sq_nonneg _) (h.2.2.1 i)
  · obtain ⟨i,hi⟩ := h.2.2.2
    refine ⟨i,?_⟩
    have he : ∀ a b : Point, cross (scale a) (scale b) = s.Q⁻¹^2*cross a b := by
      intro a b; dsimp [scale,cross,vsmul]; ring
    rw [he]
    exact mul_pos (sq_pos_of_pos inv) hi
  · intro i
    have hh := hr (.inr (i,false))
    change sqDist _ _ - 1 ≤ 0 at hh
    change sqDist (vsmul _ _) (vsmul _ _) ≤ _
    rw [sqDist_scale]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_nonpos.mp hh) (sq_nonneg s.Q⁻¹)
  · intro i
    have hh := hr (.inr (i,true))
    change sqDist _ _ - 1 ≤ 0 at hh
    change sqDist (vsmul _ _) (vsmul _ _) ≤ _
    rw [sqDist_scale]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_nonpos.mp hh) (sq_nonneg s.Q⁻¹)
  · intro f i hi
    have hh := hr (.inl ⟨f,⟨i,hi⟩⟩)
    change sqDist _ _ - 1 ≤ 0 at hh
    change sqDist (vsmul _ _) (vsmul _ _) ≤ _
    rw [sqDist_scale]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (sub_nonpos.mp hh) (sq_nonneg s.Q⁻¹)

theorem sufficient (s : State D) (h : Admissible D s) (hr : ∀ l, s.row l ≤ 0) :
    feasible D.m s.Q⁻¹ :=
  sufficient_weak D s ⟨h.1,h.2.1,fun i => (h.2.2 i).le,⟨⟨0,D.boundary.count_pos⟩,h.2.2 _⟩⟩ hr

/-- The only geometric requirements on a local variation are that its switches
stay on the target circle and that they begin in positive cyclic order. -/
theorem eventually_admissible (u : ℝ → State D) (ha : Admissible D (u 0))
    (hQ : ContinuousAt (fun t => (u t).Q) 0)
    (hq : ∀ j, ContinuousAt (fun t => (u t).q j) 0)
    (hcircle : ∀ t j, sqNorm ((u t).q j) = (u t).Q^2) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Admissible D (u t) := by
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), 1 < (u t).Q := hQ.eventually (lt_mem_nhds ha.1)
  have hc (j : Fin D.B) : ContinuousAt (fun t => cross ((u t).q j) ((u t).q (D.boundary.next j))) 0 := by
    unfold cross
    exact ((hq j).fst.mul (hq _).snd).sub ((hq j).snd.mul (hq _).fst)
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < cross ((u t).q j) ((u t).q (D.boundary.next j)) :=
    eventually_all.mpr fun j => (hc j).eventually (lt_mem_nhds (ha.2.2 j))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,hpos.filter_mono nhdsWithin_le_nhds] with t ht hp
  exact ⟨ht,hcircle t,hp⟩

theorem physical_multipliers {d : ℕ} (s : State D) (ha : Admissible D s)
    (hopt : optimalRadius D.m = s.Q⁻¹) (hfeas : ∀ i, s.row i ≤ 0)
    (u : StrongDual ℝ (Fin d → ℝ) → ℝ → State D) (h0 : ∀ v, u v 0 = s)
    (hq : ∀ v j, ContinuousAt (fun t => (u v t).q j) 0)
    (hcircle : ∀ v t j, sqNorm ((u v t).q j) = (u v t).Q^2)
    (objective : Fin d → ℝ) (grad : Leg D → Fin d → ℝ)
    (hobj : ∀ v, HasDerivAt (fun t => (u v t).Q) (v objective) 0)
    (hgrad : ∀ v i, HasDerivAt (fun t => (u v t).row i) (v (grad i)) 0)
    (shrink : StrongDual ℝ (Fin d → ℝ)) (hscale : shrink objective = -s.Q)
    (hd : ∀ i, s.row i = 0 → shrink (grad i) = -2) :
    ∃ w : {i : Leg D // s.row i = 0} → ℝ, (∀ i, 0 ≤ w i) ∧
      (∑ i, w i • grad i.val) = objective ∧ ∑ i, w i = s.Q/2 := by
  apply multipliers_at_minimum s.Q (zero_lt_one.trans ha.1) hopt objective grad s.row hfeas
    (fun v t => (u v t).Q) (fun v i t => (u v t).row i)
    (fun v => congrArg State.Q (h0 v)) (fun v i => congrArg (fun z : State D => z.row i) (h0 v))
    hobj hgrad _ shrink hscale hd
  intro v
  filter_upwards [eventually_admissible D (u v) ((h0 v).symm ▸ ha) (hobj v).continuousAt (hq v) (hcircle v)]
    with t ht
  exact sufficient D _ ht

end
end DiskCovering.N30.Lower.Classification.FaceStressModel
