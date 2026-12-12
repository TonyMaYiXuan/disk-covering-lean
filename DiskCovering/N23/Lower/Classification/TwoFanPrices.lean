module

public import DiskCovering.N23.Lower.Classification.MarkedFans
public import DiskCovering.N23.Lower.Geometry.B13ActualStars

@[expose] public section

/-! The two original faces of every marked fan supply both circumcenters
and all local orientations to the analytic price theorem. No angle sum,
exterior-turn identification, or plane embedding is an input. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (starAngle starAngle_eq)
open Root (U)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Wheel.WheelTriangleGeometry DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def twoFanOuter (hq : D.outsideCentral.card = 0) (i : D.TwoFan) (k : Fin 3) : Fin D.B :=
  D.fanOwner hq i.val ⟨k.val, by have h := D.twoFan_length i; have hk := k.isLt; omega⟩

theorem twoFanOuter_injective (hq : D.outsideCentral.card = 0) (i : D.TwoFan) :
    Function.Injective (D.twoFanOuter hq i) := by
  intro a b h
  have he := D.fanOwner_injective hq i.val h
  exact Fin.ext (congrArg (fun x : Fin (D.fanLength i.val + 1) => x.val) he)

theorem twoFanOuter_next (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0)
    (i : D.TwoFan) (k : Fin 2) :
    D.twoFanOuter hq i k.succ = D.boundary.next (D.twoFanOuter hq i k.castSucc) :=
  D.fanOwner_next hq hc i.val (Fin.cast (D.twoFan_length i).symm k)

theorem twoFanFace_vertices (hq : D.outsideCentral.card = 0) (i : D.TwoFan) (k : Fin 2) :
    (D.twoFanFace i k).val = {D.centralBoundary.vertex i.val,
      D.boundary.owner (D.twoFanOuter hq i k.castSucc),
      D.boundary.owner (D.twoFanOuter hq i k.succ)} :=
  D.fanFace_vertices hq i.val (Fin.cast (D.twoFan_length i).symm k)

theorem twoFan_shallow_ne_outer (hq : D.outsideCentral.card = 0)
    (i : D.TwoFan) (k : Fin 3) :
    D.centralBoundary.vertex i.val ≠ D.boundary.owner (D.twoFanOuter hq i k) := by
  intro he
  exact D.centralVertex_inner i.val (he.symm ▸ D.boundary.owner_boundary _)

theorem twoFanFace_left (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0)
    (i : D.TwoFan) (k : Fin 2) :
    0 < orient (D.center (D.boundary.owner (D.twoFanOuter hq i k.castSucc)))
      (D.center (D.boundary.owner (D.twoFanOuter hq i k.succ)))
      (D.center (D.centralBoundary.vertex i.val)) := by
  have he := D.twoFanOuter_next hq hc i k
  rw [he]
  apply DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_third_left
    D.boundary D.normalizedCover D.rho_half (D.twoFanOuter hq i k.castSucc)
    (D.twoFanFace i k)
  · rw [D.twoFanFace_vertices hq]; simp
  · rw [D.twoFanFace_vertices hq, ← he]; simp
  · rw [D.twoFanFace_vertices hq]; simp
  · exact D.twoFan_shallow_ne_outer hq i k.castSucc
  · rw [← he]
    exact D.twoFan_shallow_ne_outer hq i k.succ

def twoFanIndex13 (hB : D.B = 13) (i : D.TwoFan) (k : Fin 3) : Fin 13 :=
  Fin.cast hB (D.twoFanOuter (D.b13_no_outside hB) i k)

theorem twoFanIndex13_center (hB : D.B = 13) (i : D.TwoFan) (k : Fin 3) :
    (D.b13Ring hB).center (D.twoFanIndex13 hB i k) =
      D.center (D.boundary.owner (D.twoFanOuter (D.b13_no_outside hB) i k)) := by
  simp only [b13Ring, twoFanIndex13, owner13, Fin.cast_cast, Fin.cast_refl, id_eq]

theorem twoFanIndex13_middle (hB : D.B = 13) (i : D.TwoFan) :
    D.twoFanIndex13 hB i 1 = D.markedOwner hB i := rfl

theorem twoFanIndex13_next (hB : D.B = 13) (i : D.TwoFan) (k : Fin 2) :
    D.twoFanIndex13 hB i k.succ =
      (D.b13Ring hB).next (D.twoFanIndex13 hB i k.castSucc) := by
  apply Fin.ext
  have h := congrArg Fin.val
    (D.twoFanOuter_next (D.b13_no_outside hB) (D.b13_capCount_zero hB) i k)
  simpa only [twoFanIndex13, Fin.val_cast, b13Ring,
    DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hB] using h

theorem twoFanIndex13_before (hB : D.B = 13) (i : D.TwoFan) :
    D.twoFanIndex13 hB i 0 = (D.b13Ring hB).next.symm (D.markedOwner hB i) := by
  apply (D.b13Ring hB).next.injective
  have h0 := D.twoFanIndex13_next hB i 0
  change D.twoFanIndex13 hB i 1 = (D.b13Ring hB).next (D.twoFanIndex13 hB i 0) at h0
  rw [Equiv.apply_symm_apply, ← h0]
  exact D.twoFanIndex13_middle hB i

theorem twoFanIndex13_after (hB : D.B = 13) (i : D.TwoFan) :
    D.twoFanIndex13 hB i 2 = (D.b13Ring hB).next (D.markedOwner hB i) := by
  have h1 := D.twoFanIndex13_next hB i 1
  change D.twoFanIndex13 hB i 2 = (D.b13Ring hB).next (D.twoFanIndex13 hB i 1) at h1
  rw [h1, D.twoFanIndex13_middle]

def twoFanAngle (hB : D.B = 13) (i : D.TwoFan) (k : Fin 2) : ℝ :=
  DiskCovering.Geometry.Basic.VectorAngle.angle
    (vsub (D.center (D.boundary.owner (D.twoFanOuter (D.b13_no_outside hB) i k.castSucc)))
      (D.center (D.centralBoundary.vertex i.val)))
    (vsub (D.center (D.boundary.owner (D.twoFanOuter (D.b13_no_outside hB) i k.succ)))
      (D.center (D.centralBoundary.vertex i.val)))

theorem twoFan_prices (hB : D.B = 13) (i : D.TwoFan) :
    D.faceArea (D.twoFanFace i 0) + D.faceArea (D.twoFanFace i 1) <
      (D.b13Ring hB).fanBudget (D.markedOwner hB i) ∧
    D.faceArea (D.twoFanFace i 0) + D.faceArea (D.twoFanFace i 1) +
      U^2*DiskCovering.N23.Lower.Geometry.B13FanPrice.eta*(D.twoFanAngle hB i 0 + D.twoFanAngle hB i 1) <
      (D.b13Ring hB).fanBudget (D.markedOwner hB i) +
        U^2*(4036462347/10^9 - 2918765/10^6) := by
  let hq := D.b13_no_outside hB
  let hc := D.b13_capCount_zero hB
  let s := D.centralBoundary.vertex i.val
  let a := D.boundary.owner (D.twoFanOuter hq i 0)
  let o := D.boundary.owner (D.twoFanOuter hq i 1)
  let b := D.boundary.owner (D.twoFanOuter hq i 2)
  let f := D.twoFanFace i 0
  let g := D.twoFanFace i 1
  have hf : f.val = {s,a,o} := D.twoFanFace_vertices hq i 0
  have hg : g.val = {s,o,b} := D.twoFanFace_vertices hq i 1
  have hs0 : s ∈ f.val := by rw [hf]; simp
  have ho0 : o ∈ f.val := by rw [hf]; simp
  have ha0 : a ∈ f.val := by rw [hf]; simp
  have hs1 : s ∈ g.val := by rw [hg]; simp
  have ho1 : o ∈ g.val := by rw [hg]; simp
  have hb1 : b ∈ g.val := by rw [hg]; simp
  have hl : 0 < cross (vsub (D.center s) (D.center o)) (vsub (D.center a) (D.center o)) := by
    change 0 < orient (D.center o) (D.center s) (D.center a)
    rw [orient_rotate]
    exact D.twoFanFace_left hq hc i 0
  have hr : 0 < cross (vsub (D.center b) (D.center o)) (vsub (D.center s) (D.center o)) :=
    D.twoFanFace_left hq hc i 1
  have hprev : 0 < cross (D.center a) (D.center o) := by
    have h := (D.b13Ring hB).cross_pos (D.twoFanIndex13 hB i 0)
    have hn := D.twoFanIndex13_next hB i 0
    change D.twoFanIndex13 hB i 1 = (D.b13Ring hB).next (D.twoFanIndex13 hB i 0) at hn
    rw [← hn, D.twoFanIndex13_center, D.twoFanIndex13_center] at h
    exact h
  have hnext : 0 < cross (D.center o) (D.center b) := by
    have h := (D.b13Ring hB).cross_pos (D.twoFanIndex13 hB i 1)
    have hn := D.twoFanIndex13_next hB i 1
    change D.twoFanIndex13 hB i 2 = (D.b13Ring hB).next (D.twoFanIndex13 hB i 1) at hn
    rw [← hn, D.twoFanIndex13_center, D.twoFanIndex13_center] at h
    exact h
  have hprice := DiskCovering.N23.Lower.Geometry.B13PhysicalFan.nonuniform_pair
    (D.faceRadius_nonneg f) (D.faceRadius_nonneg g) (D.faceRadius_le_U f) (D.faceRadius_le_U g)
    (D.faceRadius_equidistant f hs0) (D.faceRadius_equidistant f ho0)
    (D.faceRadius_equidistant f ha0) (D.faceRadius_equidistant g hs1)
    (D.faceRadius_equidistant g ho1) (D.faceRadius_equidistant g hb1) hl hr hprev hnext
  have hpreserved := DiskCovering.N23.Lower.Geometry.B13PhysicalFan.preserved_pair
    (D.faceRadius_nonneg f) (D.faceRadius_nonneg g) (D.faceRadius_le_U f) (D.faceRadius_le_U g)
    (D.faceRadius_equidistant f hs0) (D.faceRadius_equidistant f ho0)
    (D.faceRadius_equidistant f ha0) (D.faceRadius_equidistant g hs1)
    (D.faceRadius_equidistant g ho1) (D.faceRadius_equidistant g hb1) hl hr hprev hnext
  have hso : s ≠ o := D.twoFan_shallow_ne_outer hq i 1
  have hsa : s ≠ a := D.twoFan_shallow_ne_outer hq i 0
  have hsb : s ≠ b := D.twoFan_shallow_ne_outer hq i 2
  have hoa : o ≠ a := by
    intro he
    exact (by decide : (1 : Fin 3) ≠ 0)
      (D.twoFanOuter_injective hq i (D.owner_injective he))
  have hob : o ≠ b := by
    intro he
    exact (by decide : (1 : Fin 3) ≠ 2)
      (D.twoFanOuter_injective hq i (D.owner_injective he))
  rw [show D.twoFanFace i 0 = f from rfl, show D.twoFanFace i 1 = g from rfl,
    D.faceArea_eq f hs0 ho0 ha0 hso hoa hsa,
    D.faceArea_eq g hs1 ho1 hb1 hso hob hsb]
  have hcenter : (D.b13Ring hB).center (D.markedOwner hB i) = D.center o :=
    D.twoFanIndex13_center hB i 1
  have hbefore : (D.b13Ring hB).center ((D.b13Ring hB).next.symm (D.markedOwner hB i)) =
      D.center a := by rw [← D.twoFanIndex13_before]; exact D.twoFanIndex13_center hB i 0
  have hafter : (D.b13Ring hB).center ((D.b13Ring hB).next (D.markedOwner hB i)) =
      D.center b := by rw [← D.twoFanIndex13_after]; exact D.twoFanIndex13_center hB i 2
  simp_rw [DiskCovering.N23.Lower.Geometry.B13RingPrice.Ring.fanBudget, hcenter, hbefore, hafter]
  unfold DiskCovering.N23.Lower.Geometry.B13RingPrice.charge
  have htheta : D.twoFanAngle hB i 0 + D.twoFanAngle hB i 1 =
      DiskCovering.N23.Lower.Geometry.B13FanPrice.theta (D.center s) (D.center o) (D.center a) +
        DiskCovering.N23.Lower.Geometry.B13FanPrice.theta (D.center s) (D.center o) (D.center b) := by
    change DiskCovering.Geometry.Basic.VectorAngle.angle (vsub (D.center a) (D.center s)) (vsub (D.center o) (D.center s)) +
      DiskCovering.Geometry.Basic.VectorAngle.angle (vsub (D.center o) (D.center s)) (vsub (D.center b) (D.center s)) = _
    rw [DiskCovering.Geometry.Basic.VectorAngle.angle_symm (vsub (D.center a) (D.center s))
      (vsub (D.center o) (D.center s))]
    rfl
  constructor
  · nlinarith only [hprice]
  · rw [htheta]
    nlinarith only [hpreserved]

theorem twoFan_price (hB : D.B = 13) (i : D.TwoFan) :
    D.faceArea (D.twoFanFace i 0) + D.faceArea (D.twoFanFace i 1) <
      (D.b13Ring hB).fanBudget (D.markedOwner hB i) := (D.twoFan_prices hB i).1

theorem twoFanAngle_eq_starAngle (hB : D.B = 13) (i : D.TwoFan) (k : Fin 2) :
    D.twoFanAngle hB i k = (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.starAngle D) (D.centralBoundary.vertex i.val) (D.twoFanFace i k) := by
  let hq := D.b13_no_outside hB
  have hv := D.twoFanFace_vertices hq i k
  have hs : D.centralBoundary.vertex i.val ∈ (D.twoFanFace i k).val := by rw [hv]; simp
  have ha : D.boundary.owner (D.twoFanOuter hq i k.castSucc) ∈ (D.twoFanFace i k).val := by
    rw [hv]; simp
  have hb : D.boundary.owner (D.twoFanOuter hq i k.succ) ∈ (D.twoFanFace i k).val := by
    rw [hv]; simp
  have hab : D.boundary.owner (D.twoFanOuter hq i k.castSucc) ≠
      D.boundary.owner (D.twoFanOuter hq i k.succ) := by
    intro he
    have h := congrArg Fin.val (D.twoFanOuter_injective hq i (D.owner_injective he))
    simp only [Fin.val_castSucc, Fin.val_succ] at h
    omega
  exact ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.starAngle_eq D) hs ha hb (D.twoFan_shallow_ne_outer hq i k.castSucc)
    hab (D.twoFan_shallow_ne_outer hq i k.succ)).symm

theorem twoFan_preserved_price (hB : D.B = 13) (i : D.TwoFan) :
    D.faceArea (D.twoFanFace i 0) + D.faceArea (D.twoFanFace i 1) +
      U^2*DiskCovering.N23.Lower.Geometry.B13FanPrice.eta*
        ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.starAngle D) (D.centralBoundary.vertex i.val) (D.twoFanFace i 0) +
         (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.starAngle D) (D.centralBoundary.vertex i.val) (D.twoFanFace i 1)) <
      (D.b13Ring hB).fanBudget (D.markedOwner hB i) +
        U^2*(DiskCovering.N23.Lower.Geometry.B13StarLoss.extraPair - DiskCovering.N23.Lower.Geometry.B13StarLoss.basePair) := by
  have h := (D.twoFan_prices hB i).2
  rw [D.twoFanAngle_eq_starAngle, D.twoFanAngle_eq_starAngle] at h
  exact h

theorem markedFaces_price (hB : D.B = 13) :
    (∑ f ∈ D.markedFaces, D.faceArea f) ≤
      ∑ i ∈ D.markedOwners hB, (D.b13Ring hB).fanBudget i := by
  rw [D.markedFaces_sum (D.b13_no_outside hB) (D.b13_capCount_zero hB),
    markedOwners, Finset.sum_image]
  · exact Finset.sum_le_sum (fun i _ => (D.twoFan_price hB i).le)
  · intro i _ j _ h
    exact D.markedOwner_injective hB h

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
