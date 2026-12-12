module

public import DiskCovering.Geometry.Radial.BoundaryArcCapacity

@[expose] public section

/-! A finite family of actual disjoint short boundary arcs whose endpoints
lie in one small disk occupies at most that disk's sharp angular cap.
Each arc may use a different lift, but all lifts represent the same center;
the packing argument transports equality of physical circle points. -/
namespace DiskCovering.Geometry.Radial.FiniteArcCapacity
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
open Wheel.PolarChordDistance Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Radial.BoundaryDirectionCap DiskCovering.Geometry.Radial.BoundaryArcCapacity

noncomputable section

private theorem direction_eq_of_polar {p : Point} {R a b : ℝ}
    (hR : R ≠ 0) (ha : p = polarPoint R a) (hb : p = polarPoint R b) :
    unitPoint a = unitPoint b := by
  have he := ha.symm.trans hb
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  change R*Real.cos a = R*Real.cos b at hx
  change R*Real.sin a = R*Real.sin b at hy
  apply Prod.ext
  · simpa [unitPoint,polarPoint] using mul_left_cancel₀ hR hx
  · simpa [unitPoint,polarPoint] using mul_left_cancel₀ hR hy

private theorem direction_add {a b : ℝ} (h : unitPoint a = unitPoint b) (t : ℝ) :
    unitPoint (t+a) = unitPoint (t+b) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp only [unitPoint,polarPoint,one_mul] at hx hy
  apply Prod.ext <;> simp [unitPoint,polarPoint,Real.cos_add,Real.sin_add,hx,hy]

theorem sum_arc_lengths_le {ι : Type*} (s : Finset ι) (lo hi : ι → ℝ)
    {p : Point} {r : ℝ} (hr0 : 0 ≤ r) (hrhalf : r < 1/2)
    (hord : ∀ i ∈ s,lo i < hi i)
    (hshort : ∀ i ∈ s,hi i-lo i ≤ Real.pi/3)
    (hlo : ∀ i ∈ s,sqDist p (unitPoint (lo i)) ≤ 4*r^2)
    (hhi : ∀ i ∈ s,sqDist p (unitPoint (hi i)) ≤ 4*r^2)
    (hdisjoint : ∀ i ∈ s,∀ j ∈ s,i ≠ j →
      CircleInteriorsDisjoint (lo i) (hi i) (lo j) (hi j)) :
    (∑ i ∈ s,(hi i-lo i)) ≤ 2*Real.arcsin (2*r) := by
  classical
  have hb0 : 0 ≤ Real.arcsin (2*r) := by
    simpa using Real.arcsin_le_arcsin (show 0 ≤ 2*r by positivity)
  by_cases hs : s = ∅
  · simp only [hs,Finset.sum_empty]
    positivity
  obtain ⟨i0,hi0⟩ := Finset.nonempty_iff_ne_empty.mpr hs
  let phi : ι → ℝ := fun i => angleLift p (lo i)
  let l : ι → ℝ := fun i => lo i-phi i
  let h : ι → ℝ := fun i => hi i-phi i
  have hR : 0 < length p :=
    length_pos_of_projection (projection_pos_of_close hr0 hrhalf (hlo i0 hi0))
  have hrep (i : ι) (hiS : i ∈ s) : p = polarPoint (length p) (phi i) :=
    angleLift_represents (projection_pos_of_close hr0 hrhalf (hlo i hiS))
  have hcap (i : ι) (hiS : i ∈ s) :
      -Real.arcsin (2*r) ≤ l i ∧ l i < h i ∧ h i ≤ Real.arcsin (2*r) := by
    obtain ⟨hL,hH⟩ := endpoint_cap_same_lift hr0 hrhalf (hord i hiS).le
      (hshort i hiS) (hlo i hiS) (hhi i hiS)
    exact ⟨hL,by dsimp [l,h]; linarith [hord i hiS],hH⟩
  have horder (i : ι) (hiS : i ∈ s) (j : ι) (hjS : j ∈ s) (hij : i ≠ j) :
      h i ≤ l j ∨ h j ≤ l i := by
    apply FiniteComplex.FiniteIntervalPacking.interval_order_of_disjoint
      (hcap i hiS).2.1 (hcap j hjS).2.1
    intro x hxi hxj
    have he := direction_eq_of_polar (ne_of_gt hR) (hrep i hiS) (hrep j hjS)
    apply hdisjoint i hiS j hjS hij (x+phi i) ?_ (x+phi j) ?_ (direction_add he x)
    · dsimp [l,h] at hxi
      constructor <;> linarith [hxi.1,hxi.2]
    · dsimp [l,h] at hxj
      constructor <;> linarith [hxj.1,hxj.2]
  have hpacked := FiniteComplex.FiniteIntervalPacking.sum_positive_lengths_le s l h
    (show -Real.arcsin (2*r) ≤ Real.arcsin (2*r) by linarith) hcap horder
  have hterms (i : ι) : h i-l i = hi i-lo i := by dsimp [h,l]; ring
  simp only [hterms] at hpacked
  linarith

end
end DiskCovering.Geometry.Radial.FiniteArcCapacity
