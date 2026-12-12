module

public import DiskCovering.N28.Lower.B17.Several.NineShape
public import DiskCovering.N28.Lower.B17.OneEar.Payments
meta import DiskCovering.N28.Lower.B17.Several.NineShape
meta import DiskCovering.N28.Lower.B17.OneEar.Payments

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Several.Nine
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open B16.LowDegree.UnmarkedRing Classification.AnnularReading Classification.OneDeepPatch
open B16.LowDegree.DeepPayment (outerArea)
open K10.TenOrientation (Triple corners)
open DiskCovering.N28.Lower.B17.Several.NineChart (Node sh)
open DiskCovering.N28.Lower.Energy.Area.Network
open OneEar.Core (arcs incident)
open OneEar.Core.Model (tri rim_original)
open scoped BigOperators Classical

private theorem signed_boundary : portBodies.toList.all (fun b=>B16.LowDegree.PortBalance.agrees (insideArcs b) contour)=true:=by native_decide

noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A)
def faceAt (i : Fin 11):Triple:=M.body.faces[i.val]'(by rw [(schema M).1];exact i.isLt)
theorem face_mem (i : Fin 11):faceAt M i∈M.body.faces:=List.getElem_mem (by rw [(schema M).1];exact i.isLt)
def coreWitness (i : Fin 11):VoronoiFace d:=physical M _ (face_mem M i)
def rimFace (i : Fin 9):VoronoiFace d:=A.rim.outsideFace (M.S.edge i)
def points (a : Site):Point:=
  if h:a.val<11 then pt M ⟨a.val,h⟩
  else if a.val<20 then supporter M (Fin.ofNat 9 (a.val-11))
  else if a.val<31 then reflected M.reverse (coreWitness M (Fin.ofNat 11 (a.val-20))).witness
  else if a.val<40 then reflected M.reverse (rimFace M (Fin.ofNat 9 (a.val-31))).witness
  else (0,0)

theorem at_node (a:Node):points M (nodeAt a)=pt M a:=by
  have h:(nodeAt a).val=a.val:=by revert a;native_decide
  simp [points,h,a.isLt]
theorem at_port (a:Fin 9):points M (portAt a)=supporter M a:=by
  have h:(portAt a).val=11+a.val:=by revert a;native_decide
  have bound:=a.isLt
  simp [points,h,show 11+a.val<20 by omega]
theorem at_inner (a:Fin 11):points M (innerW a)=reflected M.reverse (coreWitness M a).witness:=by
  have h:(innerW a).val=20+a.val:=by revert a;native_decide
  have b:=a.isLt
  simp [points,h,show ¬20+a.val<11 by omega,show 20+a.val<31 by omega]
theorem at_outer (a:Fin 9):points M (outerW a)=reflected M.reverse (rimFace M a).witness:=by
  have h:(outerW a).val=31+a.val:=by revert a;native_decide
  have b:=a.isLt
  simp [points,h,show ¬31+a.val<11 by omega,show ¬31+a.val<20 by omega,show 31+a.val<40 by omega]
theorem at_zero : points M ground=(0,0):=rfl

theorem at_shell (i : Fin 9):points M (nodeAt (sh i))=reflected M.reverse (d (A.rim.vertex (M.S.map i))):=by
  rw [at_node,pt,M.rim]

private theorem rim_members (j : Fin 9) :
    A.rim.support (M.S.edge j)∈(rimFace M j).val ∧ A.rim.vertex (M.S.map (j+1))∈(rimFace M j).val ∧
    A.rim.vertex (M.S.map j)∈(rimFace M j).val:=by
  simp only [rimFace,A.rim.outside_vertices]
  have step:=M.S.step j
  by_cases rev : M.reverse = true
  · have eq : finRotate _ (M.S.map (j+1)) = M.S.map j := by
      simpa only [rev, ite_true, finRotate_apply j] using step
    simp [Classification.AnnularReading.Reading.edge, rev, finRotate_apply j, eq]
  · have eq : finRotate _ (M.S.map j) = M.S.map (j+1) := by
      symm
      simpa only [rev, Bool.false_eq_true, ite_false, finRotate_apply j] using step
    simp [Classification.AnnularReading.Reading.edge, rev, eq]

theorem rods (hn : NormalizedCover d upperRadius) (u v : Site) (h:legShape M.body u v) :
    sqDist (points M u) (points M v)≤upperRadius^2:=by
  have bound (g : VoronoiFace d) (x : Fin 28) (hx:x∈g.val) :
      sqDist (reflected M.reverse (d x)) (reflected M.reverse g.witness)≤upperRadius^2:=by
    rw [reflected_distance,Geometry.Radial.sqDist_swap]
    exact cell_distance_le hn.covering (g.witness_mem hn.no_three_collinear x hx)
  rcases h with ⟨i,rfl,hit⟩|⟨i,rfl,hit⟩
  · have pick:M.body.faces[i.val]?=some (faceAt M i):=List.getElem?_eq_getElem (by rw [(schema M).1];exact i.isLt)
    rw [pick] at hit
    have ids:u=nodeAt (faceAt M i).1 ∨ u=nodeAt (faceAt M i).2.1 ∨ u=nodeAt (faceAt M i).2.2:=by simpa [incident,inner,or_assoc] using hit
    have leg (x : Node) (mem:x∈K10.TenOrientation.corners (faceAt M i)) :
        sqDist (points M (nodeAt x)) (points M (innerW i))≤upperRadius^2:=by
      rw [at_node,at_inner]
      exact bound _ _ (Finset.mem_map.mpr ⟨x,mem,rfl⟩)
    rcases ids with rfl|rfl|rfl <;> apply leg <;> simp [K10.TenOrientation.corners]
  · have ids:u=portAt i ∨ u=nodeAt (sh (i+1)) ∨ u=nodeAt (sh i):=by simpa [incident,outside,or_assoc] using hit
    have mem:=rim_members M i
    rw [at_outer]
    rcases ids with rfl|rfl|rfl
    · rw [at_port]; exact bound _ _ mem.1
    · rw [at_shell]; exact bound _ _ mem.2.1
    · rw [at_shell]; exact bound _ _ mem.2.2

private theorem signed_shell (i : Fin 9) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (arcs (outside i)) (points M)= -Geometry.UnitDiskVoronoi.VoronoiStarArea.area (rimFace M i):=by
  have turn:=M.S.step i
  have phys:=rim_original (A:=A) (M.S.edge i)
  simp only [DiskCovering.N28.Lower.Energy.Area.Network.area,arcs,outside,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.cast_neg,Int.cast_one,neg_one_mul,add_zero,at_port,at_shell,supporter,rimFace]
  by_cases rev : M.reverse = true
  · have e : finRotate _ (M.S.map (i+1)) = M.S.map i := by
      simpa only [rev, ite_true, finRotate_apply i] using turn
    have eq : M.S.edge i = M.S.map (i+1) := by simp [Classification.AnnularReading.Reading.edge, rev, finRotate_apply i]
    simp only [eq, e, tri] at phys
    simp only [eq, rev, reflected, ite_true, reflect_cross]
    simp only [cross] at phys ⊢
    linarith only [phys]
  · have e : finRotate _ (M.S.map i) = M.S.map (i+1) := by
      symm
      simpa only [rev, Bool.false_eq_true, ite_false, finRotate_apply i] using turn
    have eq : M.S.edge i = M.S.map i := by simp [Classification.AnnularReading.Reading.edge, rev]
    simp only [eq, e, tri] at phys
    simp only [eq, rev, reflected, Bool.false_eq_true, ite_false]
    linarith only [phys]

theorem chain_area :
    DiskCovering.N28.Lower.Energy.Area.Network.area (chain M.body) (points M)= -(outerArea A+∑ i,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace i)):=by
  have b:=List.all_eq_true.mp signed_boundary M.body M.inventory
  have paid:=B16.LowDegree.PortBalance.sound _ _ b (points M)
  have inside : DiskCovering.N28.Lower.Energy.Area.Network.area contour (points M)= -outerArea A:=by
    simp only [DiskCovering.N28.Lower.Energy.Area.Network.area,contour,List.map_ofFn,List.sum_ofFn,Function.comp_def,Int.cast_neg,Int.cast_one,neg_one_mul,Finset.sum_neg_distrib,at_shell]
    change -(∑ i : Fin 9,cross (reflected M.reverse (d (A.rim.vertex (M.S.map i))))
      (reflected M.reverse (d (A.rim.vertex (M.S.map (i+1))))))/2=_
    simp_rw [←finRotate_apply]
    rw [area_read M.S (fun a=>d (A.rim.vertex a))]
    unfold outerArea;ring
  have flat (l : List (Fin 9)):DiskCovering.N28.Lower.Energy.Area.Network.area ((l.map outside).flatMap arcs) (points M)=
      -(l.map (fun i=>Geometry.UnitDiskVoronoi.VoronoiStarArea.area (rimFace M i))).sum:=by
    induction l with
    | nil=>simp [DiskCovering.N28.Lower.Energy.Area.Network.area]
    | cons i l ih=>rw [List.map_cons,List.flatMap_cons,B16.LowDegree.PortBalance.area_append,signed_shell,ih,List.map_cons,List.sum_cons];ring
  have outer:=flat (List.finRange 9)
  rw [←List.ofFn_eq_map,←List.ofFn_eq_map,List.sum_ofFn] at outer
  have sum:(∑ i : Fin 9,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (rimFace M i))=∑ i,Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace i):=by
    let f:=fun i=>Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace i)
    by_cases h:M.reverse=true
    · simpa [rimFace,Classification.AnnularReading.Reading.edge,h,f] using ((finRotate 9).trans M.S.map).sum_comp f
    · simpa [rimFace,Classification.AnnularReading.Reading.edge,h,f] using M.S.map.sum_comp f
  rw [chain,B16.LowDegree.PortBalance.area_append,paid,inside,outer,sum];ring

end
end DiskCovering.N28.Lower.B17.Several.Nine
