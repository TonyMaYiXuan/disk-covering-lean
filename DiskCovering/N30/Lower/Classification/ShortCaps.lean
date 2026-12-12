module

public import DiskCovering.N30.Lower.Classification.ShortSeparator
public import DiskCovering.N30.Lower.Classification.FewCenters
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains

import DiskCovering.N30.Lower.Geometry.RadialBoundarySwitches
public import DiskCovering.Geometry.UnitDiskVoronoi.BoundaryCycleIncidence

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqNorm sqNorm_nonneg vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.ShortSeparator
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators

noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem path_step (i : Fin D.B) (k : ℕ) :
    path D i (k+1) = D.boundary.next (path D i k) := by
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary]
  exact Function.iterate_succ_apply' _ _ _

def outerRod (i : Fin D.B) : Edge D.center :=
  edgeOfAdjacent ((DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent D.boundary)
    ((by decide : 2 ≤ 7).trans (D.boundary.seven_le_count D.normalizedCover D.rho_half)) i)

def arcChain (i : Fin D.B) (k : ℕ) : Edge D.center → ZMod 2 :=
  ∑ j ∈ Finset.range k, atom (outerRod D (path D i j))

/-- The same two incident original edges close the owner arc in the actual cycle space. -/
def capChain {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) : Edge D.center → ZMod 2 :=
  arcChain D i k + atom (edgeOfAdjacent P.right.symm) + atom (edgeOfAdjacent P.left.symm)

theorem cancel_middle (a b c : ZMod 2) : (a+b)+(b+c)=a+c := by
  rw [show (a+b)+(b+c) = (a+c)+(b+b) by ring,zmodTwo_add_self,add_zero]

private theorem outerRod_incidence (i : Fin D.B) :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (atom (outerRod D i)) =
      endpoint (D.boundary.owner i) + endpoint (D.boundary.owner (D.boundary.next i)) := by
  have adjacent : VoronoiAdjacent D.center (D.boundary.owner i)
      (D.boundary.owner (D.boundary.next i)) :=
    (DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent D.boundary)
      ((by decide : 2 ≤ 7).trans (D.boundary.seven_le_count D.normalizedCover D.rho_half)) i
  exact incidence_atom adjacent

theorem arc_incidence (i : Fin D.B) (k : ℕ) :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (arcChain D i k) =
      endpoint (D.boundary.owner i) + endpoint (D.boundary.owner (path D i k)) := by
  induction k with
  | zero =>
    simp only [arcChain,Finset.range_zero,Finset.sum_empty,map_zero]
    funext v
    exact (zmodTwo_add_self _).symm
  | succ k ih =>
    rw [show arcChain D i (k+1)=arcChain D i k+atom (outerRod D (path D i k)) from
      Finset.sum_range_succ _ _,map_add,ih,outerRod_incidence,path_step]
    funext v
    exact cancel_middle _ _ _

theorem cap_closed {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) :
    (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin (capChain D P) = 0 := by
  rw [capChain,map_add,map_add,arc_incidence,incidence_atom,incidence_atom]
  funext v
  change ((_+_)+(_+_))+(_+_) = (0 : ZMod 2)
  rw [cancel_middle,cancel_middle,zmodTwo_add_self]

/-- The short-cap chain selects its original faces uniquely, including arcs that cross index zero. -/
theorem unique_filling {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) :
    ∃! a : D.Face → ZMod 2, (∑ f, a f • faceBoundary f) = capChain D P :=
  existsUnique_actual_filling D.normalizedCover _ (cap_closed D P)

def coefficients {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) : D.Face → ZMod 2 :=
  Classical.choose (unique_filling D P).exists

def capFaces {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) : Finset D.Face :=
  Finset.univ.filter fun f => coefficients D P f ≠ 0

theorem cap_edge {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) (e : Edge D.center) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.edgeCoefficient (coefficients D P) e = capChain D P e :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients.edgeCoefficient_of_filling _ _
    (Classical.choose_spec (unique_filling D P).exists) e

/-- The signed two-edge shoelace contribution is bounded with its original endpoints still
shared. The square root uses the actual chord squared and the two actual rod bounds. -/
theorem lens_area {a p b : Point} {r : ℝ} (hap : sqDist p a ≤ (2*r)^2)
    (hbp : sqDist p b ≤ (2*r)^2) :
    cross a b - Real.sqrt (sqDist a b * ((2*r)^2 - sqDist a b/4)) ≤
      cross a p + cross p b := by
  let u := vsub b a
  let v := vsub p (edgeMidpoint a b)
  have hl := midpoint_lens_square hap hbp
  have hz : (edgeLength a b / 2)^2 = sqDist a b / 4 := by
    rw [div_pow,edgeLength,length_sq]
    norm_num [sqNorm,vsub,sqDist]
  have hv : sqNorm v ≤ (2*r)^2 - sqDist a b/4 := by
    rw [hz] at hl
    dsimp [v,sqNorm,vsub,sqDist] at hl ⊢
    linarith only [hl]
  have hu : sqNorm u = sqDist a b := by
    dsimp [u,sqNorm,vsub,sqDist]
    ring
  have hcs : (cross u v)^2 ≤ sqNorm u * sqNorm v := by
    dsimp [cross,sqNorm]
    nlinarith only [sq_nonneg (u.1*v.1 + u.2*v.2)]
  have hsq := hcs.trans (mul_le_mul_of_nonneg_left hv (sqNorm_nonneg u))
  rw [hu] at hsq
  have hroot := Real.sq_sqrt ((sq_nonneg _).trans hsq)
  have hsign : cross u v ≤ Real.sqrt (sqDist a b * ((2*r)^2-sqDist a b/4)) := by
    nlinarith only [hsq,hroot,Real.sqrt_nonneg (sqDist a b * ((2*r)^2-sqDist a b/4))]
  have he : cross a b - cross a p - cross p b = cross u v := by
    dsimp [u,v,edgeMidpoint,cross,vsub]
    ring
  linarith only [he,hsign]

theorem rod {x y : Fin D.m} (h : VoronoiAdjacent D.center x y) :
    sqDist (D.center x) (D.center y) ≤ (2*D.rho)^2 := by
  obtain ⟨_,w,hx,hy⟩ := h
  have hh := edgeLength_le_of_common_disk D.radius_nonneg (cell_distance_le D.covering hx)
    (cell_distance_le D.covering hy)
  have hs := pow_le_pow_left₀ (length_nonneg (vsub (D.center x) (D.center y))) hh 2
  simpa only [edgeLength,length_sq,sqNorm,vsub,sqDist] using hs

/-- Lower price of the two replacement edges in physical coordinates, valid for every
actual two-edge separator and either signed endpoint angle. -/
theorem bridge_area {i j : Fin D.B} (P : Bridge D i j) :
    let a := D.center (D.boundary.owner i)
    let b := D.center (D.boundary.owner j)
    let p := D.center P.middle
    length a * length b * Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value a b) -
      Real.sqrt (sqDist a b * ((2*D.rho)^2 - sqDist a b/4)) ≤ cross a p + cross p b := by
  dsimp only
  rw [←DiskCovering.Geometry.Basic.SignedAngle.cross_value]
  exact lens_area (rod D P.left.symm) (rod D P.right)

/-- Sum in radians over the indicated forward part of the actual owner polygon. -/
def arcTurn (i : Fin D.B) (first steps : ℕ) : ℝ :=
  ∑ j ∈ Finset.range steps, DiskCovering.Geometry.Basic.SignedAngle.value
    (point D i (first+j)) (point D i (first+j+1))

def arcCross (i : Fin D.B) (first steps : ℕ) : ℝ :=
  ∑ j ∈ Finset.range steps, cross (point D i (first+j)) (point D i (first+j+1))

theorem full_angle (i : Fin D.B) : arcTurn D i 0 D.B = 2*Real.pi := by
  let _ := i.neZero
  let g := fun j : Fin D.B => DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner j))
    (D.center (D.boundary.owner (D.boundary.next j)))
  have hturn := DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ j : Fin D.B, g j/(2*Real.pi)) = 1 at hturn
  rw [←Finset.sum_div] at hturn
  have hsum : ∑ j, g j = 2*Real.pi := by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi ≠ 0)).mp hturn
  have shift (j : Fin D.B) : path D i j.val = j+i := by
    apply Fin.ext
    rw [path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add,Nat.add_comm i.val]
  calc
    _ = ∑ j : Fin D.B, g (path D i j.val) := by
      simp only [arcTurn,zero_add,point,path_step,g]
      exact (Fin.sum_univ_eq_sum_range (fun j => DiskCovering.Geometry.Basic.SignedAngle.value
        (D.center (D.boundary.owner (path D i j)))
        (D.center (D.boundary.owner (D.boundary.next (path D i j))))) D.B).symm
    _ = ∑ j : Fin D.B, g j := by
      simp_rw [shift]
      exact Equiv.sum_comp (Equiv.addRight i) g
    _ = _ := hsum

/-- No mass from the opposite outer arc enters the endpoint angle, even at the cyclic seam. -/
theorem remaining_turn {i : Fin D.B} {k l : ℕ} (P : Bridge D i (path D i k))
    (ht : k+l = D.B) (hk : k ≤ 11) (hU : D.rho < upperRadius) :
    arcTurn D i k l = 2*Real.pi - DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k) := by
  have h := no_jump D hU hk P
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at h
  rw [←Finset.sum_div] at h
  have hp := (div_left_inj₀ (by positivity : 2*Real.pi ≠ 0)).mp h
  have hfull : arcTurn D i 0 (k+l) = 2*Real.pi := by
    rw [ht]
    exact full_angle D i
  simp only [arcTurn,zero_add,Finset.sum_range_add] at hfull ⊢
  linarith only [hfull,hp]

/-- Doubling the physical area, the lower price uses the ordinary remaining edges, the
two actual replacement rods and their very same signed endpoint gap. -/
theorem outside_price {i : Fin D.B} {k l : ℕ} (P : Bridge D i (path D i k))
    (ht : k+l = D.B) (hk : k ≤ 11) (hU : D.rho < upperRadius)
    {m q : ℚ} {b : ℕ} (hc : DiskCovering.N30.Lower.Classification.AngleSupport.check m q b 0 (1/2) = true)
    (hm : 1 ≤ m) (hq : 0 ≤ q) :
    let a := point D i 0
    let t := point D i k
    let p := D.center P.middle
    (m:ℝ)*(2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value a t) - (l:ℝ)*(q:ℝ) + cross a t -
      Real.sqrt (sqDist a t * ((2*D.rho)^2 - sqDist a t/4)) ≤
      arcCross D i k l + cross a p + cross p t := by
  dsimp only
  have hrow (j : ℕ) :
      (m:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D i (k+j)) (point D i (k+j+1)) ≤
        cross (point D i (k+j)) (point D i (k+j+1)) + (q:ℝ) := by
    obtain ⟨hg,hh,h₁,hgeo,hcross⟩ := switch_angle_budget D hU (path D i (k+j))
    simp only [point,path_step]
    exact (DiskCovering.N30.Lower.Classification.AngleSupport.affine_support hc hm hq hg hh h₁ hgeo).trans_eq
      (congrArg (fun x : ℝ => x+(q:ℝ)) hcross.symm)
  have hout := Finset.sum_le_sum (s:=Finset.range l) (fun j _ => hrow j)
  rw [←Finset.mul_sum, Finset.sum_add_distrib] at hout
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hout
  change (m:ℝ)*arcTurn D i k l ≤ arcCross D i k l + (l:ℝ)*(q:ℝ) at hout
  rw [remaining_turn D P ht hk hU] at hout
  have hbridge := bridge_area D P
  dsimp only at hbridge
  rw [←DiskCovering.Geometry.Basic.SignedAngle.cross_value] at hbridge
  change cross (point D i 0) (point D i k) -
    Real.sqrt (sqDist (point D i 0) (point D i k) *
      ((2*D.rho)^2-sqDist (point D i 0) (point D i k)/4)) ≤
    cross (point D i 0) (D.center P.middle) + cross (D.center P.middle) (point D i k)
    at hbridge
  linarith only [hbridge,hout]

end
end DiskCovering.N30.Lower.Classification.ShortCaps
