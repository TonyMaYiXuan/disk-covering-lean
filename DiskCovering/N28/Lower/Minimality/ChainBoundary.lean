module

public import DiskCovering.N28.Lower.Minimality.ChainCut
public import DiskCovering.N28.Lower.Minimality.FourFan16

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.Circle (sqDist_scale)
open Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.TwoSideCapacity Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.FiniteComplex.FiniteBoundaryIntegral
open Classification.OwnerCycleRotation (shifted next_shift)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {C : BoundaryCycle d} {h16 : C.count=16}

def ring (h16 : C.count=16) (a : Fin 16) (j : Fin 16) :=
  (owner h16 a j,owner h16 a (j+1))

def cut (o p s z : Fin 27) : Finset (Fin 27 × Fin 27) := {(z,s),(s,p),(p,o)}

def capBoundary (h16 : C.count=16) (a : Fin 16) (m : Fin 6) (p s : Fin 27) :=
  (sector m).image (ring h16 a) ∪ cut (owner h16 a 0) p s (owner h16 a (endIndex m))

/-- The three cut rods and every cap triangle retain their original labels.
The boundary field is an equality of finite sets of directed pairs. -/
structure Patch (h16 : C.count=16) (a : Fin 16) (m : Fin 6) where
  p : Fin 27
  s : Fin 27
  p_in : p∉unitBoundaryCells d
  s_in : s∉unitBoundaryCells d
  distinct : p≠s
  left : VoronoiAdjacent d (owner h16 a 0) p
  middle : VoronoiAdjacent d p s
  right : VoronoiAdjacent d s (owner h16 a (endIndex m))
  faces : Finset (VoronoiFace d)
  boundary : boundaryEdges faces sides=capBoundary h16 a m p s

theorem scaled_adjacent {n : ℕ} {d : Fin n → Point} {u v : Fin n} (hn : NormalizedCover d upperRadius) (h : VoronoiAdjacent d u v) :
    sqDist (point (d u)) (point (d v))≤4 := by
  obtain ⟨_,z,hx,hy⟩ := h
  have a := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (c:=z) (r:=upperRadius)
    (by rw [sqDist_swap]; exact cell_distance_le hn.covering hx)
    (by rw [sqDist_swap]; exact cell_distance_le hn.covering hy)
  have q := mul_le_mul_of_nonneg_left a (sq_nonneg upperRadius⁻¹)
  have hu : upperRadius≠0 := by norm_num [upperRadius,upperRadiusQ]
  rw [show upperRadius⁻¹^2*(4*upperRadius^2)=4 by field_simp [hu]] at q
  exact (sqDist_scale _ _ _).le.trans q

theorem Patch.small {a : Fin 16} {m : Fin 6} (P : Patch h16 a m) (hn : NormalizedCover d upperRadius) :
    P.faces.card≤count m+4 := by
  let o := owner h16 a
  let v (q : Fin 27 × Fin 27) := cross (point (d q.1)) (point (d q.2))/2
  have pno (i : Fin 16) : o i≠P.p := fun eq => P.p_in (eq ▸ C.owner_boundary (shifted h16 a i))
  have sno (i : Fin 16) : o i≠P.s := fun eq => P.s_in (eq ▸ C.owner_boundary (shifted h16 a i))
  have h1 : (o (endIndex m),P.s)≠(P.s,P.p) := fun h => sno _ (congrArg Prod.fst h)
  have h2 : (o (endIndex m),P.s)≠(P.p,o 0) := fun h => pno _ (congrArg Prod.fst h)
  have h3 : (P.s,P.p)≠(P.p,o 0) := fun h => P.distinct (congrArg Prod.fst h).symm
  have disjoint : Disjoint ((sector m).image (ring h16 a)) (cut (o 0) P.p P.s (o (endIndex m))) := by
    apply Finset.disjoint_left.mpr
    intro e he hc
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    simp only [cut,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with left|mid|right
    · exact sno _ (congrArg Prod.snd left)
    · exact sno _ (congrArg Prod.fst mid)
    · exact pno _ (congrArg Prod.fst right)
  have injective : Function.Injective (ring h16 a) := fun _ _ eq => o.injective (congrArg Prod.fst eq)
  have sum := sum_faces_eq_boundary P.faces sides v
    (fun f _ g _ e hx hy => directed_edge_unique hn f g e hx hy)
    (fun e _ => by dsimp [v,cross]; ring)
  have inner (f : VoronoiFace d) : (∑ e∈sides f,v e)=value f := by
    simp only [v,scale_cross,value,area2,←Finset.sum_div,←Finset.mul_sum]; ring
  have boundary (i : Fin 16) : v (ring h16 a i)=ownerCost C (shifted h16 a i) := by
    change cross _ (point (d (owner h16 a (i+1))))/2=_
    rw [owner_cost]; rfl
  simp_rw [inner] at sum
  rw [P.boundary,capBoundary,Finset.sum_union disjoint,Finset.sum_image injective.injOn] at sum
  simp_rw [boundary] at sum
  change (∑ f∈P.faces,value f)=(∑ i∈sector m,ownerCost C (shifted h16 a i))+
    ∑ q∈cut (o 0) P.p P.s (o (endIndex m)),v q at sum
  simp only [cut,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,h1,h2,h3,
    not_false_eq_true,or_self,Finset.sum_singleton] at sum
  let F : Filling h16 a m := {
    p := P.p
    s := P.s
    face := P.faces
    left := scaled_adjacent hn P.left
    middle := scaled_adjacent hn P.middle
    right := scaled_adjacent hn P.right
    area := by
      rw [sum]
      dsimp only [v,faceArea,pa,cross,o]
      ring }
  exact F.small hn

def BoundarySmall (h16 : C.count=16) : Prop := ∀ (a : Fin 16) (m : Fin 6) (P : Patch h16 a m),
    P.faces.card≤count m+4

theorem boundary_small (hn : NormalizedCover d upperRadius) (h16 : C.count=16) : BoundarySmall h16 :=
  fun _ _ P => P.small hn

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
