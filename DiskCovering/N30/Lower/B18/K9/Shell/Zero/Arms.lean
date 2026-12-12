module

public import DiskCovering.N30.Lower.B18.K9.Shell.Dual.Total
public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Turns

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineDual
open Dual.B18Actual.NineDual (inside outside sharedShell)
open Root (radius upperRadius)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical Fin.NatCast
noncomputable section

structure Corner {n : ℕ} (V : RadialStrictVoronoiCover n radius) (f : V.Face) (z x y : Fin V.m) : Prop where
  vertex : z∈f.val
  left : x∈f.val
  right : y∈f.val
  zx : z≠x
  zy : z≠y
  xy : x≠y
  orientation : 0<orient (V.center z) (V.center x) (V.center y)

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {hk : P.size=9} {a b : ℕ} (T : Marking M P hk a b)
variable (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

theorem neighboring (i : Fin 9) : sharedShell T i≠sharedShell T (finRotate 9 i):=by
  intro h
  have no : ∀ j : Fin 9, j≠finRotate 9 j:=by decide +kernel
  have eq := DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_injective T h
  exact no i (Fin.ext (by have := congrArg Fin.val eq; dsimp [Classification.ThreeFan.shell] at this; omega))

theorem innerArm (i : Fin 9) :
    Corner D (inside T whole i) (T.site (paint a b i)) (sharedShell T i) (sharedShell T (finRotate 9 i)):=by
  let k:=Classification.TwoFanTours.index hk T.base i
  let x:=sharedShell T i;let y:=sharedShell T (finRotate 9 i);let d:=T.site (paint a b i)
  have separate (s : Fin 9):d≠sharedShell T s:=by
    intro e
    rw [sharedShell,shellAt,Classification.TwoFanTours.vertex] at e
    have h1 := (Finset.mem_inter.mp (P.vertex_mem (Classification.TwoFanTours.index hk T.base s))).2
    rw [← e] at h1
    exact (Finset.mem_sdiff.mp (T.site_deep _)).2 h1
  have z (u : Fin 3):=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.central_incident T whole (Fin.castLE (by decide : 9≤13) i) u
  have left : x∈(inside T whole i).val:=by
    simpa [Classification.EighteenFan.Dominant.Triangle.face,i.isLt,inside,sharedShell,x] using z 0
  have right : y∈(inside T whole i).val:=by
    simpa [Classification.EighteenFan.Dominant.Triangle.face,i.isLt,inside,sharedShell,y] using z 1
  have center : d∈(inside T whole i).val:=by
    simpa [Classification.EighteenFan.Dominant.Triangle.face,i.isLt,inside,d,deepAt] using z 2
  have model : inside T whole i=P.insideFace k:=by
    apply Subtype.ext
    rw [T.rim]
    exact face_vertices_of_three M.diagram.normalizedCover _
      (by simpa [sharedShell,shellAt] using neighboring T i)
      (by simpa [sharedShell,shellAt] using (separate i).symm)
      (by simpa [sharedShell,shellAt] using (separate _).symm)
      (by simpa [x,sharedShell,shellAt] using left)
      (by simpa [y,sharedShell,shellAt,finRotate_apply] using right) center
  have edge : (x,y)∈directedEdges (positiveTriangle (inside T whole i)):=by
    rw [model]
    have hnext : Classification.TwoFanTours.index hk T.base (finRotate 9 i) = finRotate P.size k :=
      Classification.TwoFanTours.index_next hk T.base i
    simpa only [x,y,sharedShell,shellAt,Classification.TwoFanTours.vertex,k,hnext] using P.inside_edge k
  exact ⟨center,left,right,separate i,separate _,neighboring T i,
    DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns.third D edge center (separate i) (separate _)⟩

theorem outerArm (few : ears D≤1) (i : Fin 9) :
    Corner D (outside T whole i) (Dual.B18Actual.NineDual.support T whole i) (sharedShell T (finRotate 9 i)) (sharedShell T i):=by
  let k:=Classification.TwoFanTours.index hk T.base i
  let x:=sharedShell T i;let y:=sharedShell T (finRotate 9 i);let o:=Dual.B18Actual.NineDual.support T whole i
  have row : (outside T whole i).val={x,y,o}:=by
    have hsh : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T i.val = Classification.TwoFanTours.index hk T.base i := by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell]
    rw [outside, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace, ← hsh, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.rim_face T whole few]
    have hnext : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell T (i.val + 1) = Classification.TwoFanTours.index hk T.base (finRotate 9 i) := by
      simp only [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.shell, finRotate_apply]; congr 1
    simp [x,y,o,sharedShell,Dual.B18Actual.NineDual.support,shellAt,hsh,hnext,Classification.TwoFanTours.vertex]
  have separate (s : Fin 9):o≠sharedShell T s:=by
    intro e
    have h1 := M.diagram.boundary.owner_boundary (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerAt T (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole (i.val+1)))
    change o ∈ unitBoundaryCells M.diagram.center at h1
    rw [e] at h1
    exact (mem_interiorSites.mp (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.siteAt_interior T (Classification.ThreeFan.shell s))) h1
  have center : o∈(outside T whole i).val:=by rw [row];simp
  have edge : (y,x)∈directedEdges (positiveTriangle (outside T whole i)):=by
    have hnext : Classification.TwoFanTours.index hk T.base (finRotate 9 i) = finRotate P.size k :=
      Classification.TwoFanTours.index_next hk T.base i
    simpa only [k,x,y,outside,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineCorners.originalFace,sharedShell,shellAt,Classification.TwoFanTours.vertex,hnext]
      using P.outside_edge k
  exact ⟨center,by rw [row];exact Finset.mem_insert_of_mem (Finset.mem_insert_self y {o}),
    by rw [row];exact Finset.mem_insert_self x {y, o},
    separate _,separate i,(neighboring T i).symm,
    DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns.third D edge center (separate _) (separate i)⟩

theorem end_index (hb : M.diagram.B=18) (few : ears D≤1) (i : Fin 9) :
    (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix T whole (i.val+1):Fin 18)=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.startIndex T whole (finRotate 9 i):=by
  rw [finRotate_apply,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.next_start T whole hb few i]
  simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.startIndex,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.prefix,Finset.sum_range_succ]

theorem zero_owner (hb : M.diagram.B=18) (few : ears D≤1) (i : Fin 9) (zero : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole (finRotate 9 i)=0) :
    Dual.B18Actual.NineDual.support T whole (finRotate 9 i)=Dual.B18Actual.NineDual.support T whole i:=by
  unfold Dual.B18Actual.NineDual.support
  simp only [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.owner_number T hb,end_index T whole hb few]
  have add:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.next_start T whole hb few (finRotate 9 i)
  rw [zero,Nat.cast_zero,add_zero] at add
  simpa only [finRotate_apply] using congrArg (fun k=>O D (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.ownerNumbering T hb k)) add

/-- One ordinary zero uses exactly the two consecutive original DSS faces with
the same deep vertex and both consecutive SSO faces with the same outside owner. -/
theorem original_zero {q fee : ℚ} {depth : ℕ} (Qpaid : DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns.check q fee depth 0 6.2832=true)
    (hb : M.diagram.B=18) (few : ears D≤1) (i : Fin 9)
    (zero : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole (finRotate 9 i)=0) (ordinary : paint a b (finRotate 9 i)=paint a b i) :
    let j:=finRotate 9 i
    let d:=T.site (paint a b i)
    let o:=Dual.B18Actual.NineDual.support T whole i
    area (inside T whole i) upperRadius+area (inside T whole j) upperRadius+
      (q:ℝ)*(angleAt d (inside T whole i)+angleAt d (inside T whole j))+
      (area (outside T whole j) upperRadius+area (outside T whole i) upperRadius-
        (angleAt o (outside T whole j)+angleAt o (outside T whole i))/2)≤(fee:ℝ)+1.277634:=by
  let j:=finRotate 9 i
  have l:=innerArm T whole i
  have r:=innerArm T whole j
  have same : paint a b j=paint a b i:=ordinary
  rw [same] at r
  have o1:=outerArm T whole few j
  have o2:=outerArm T whole few i
  rw [zero_owner T whole hb few i zero] at o1
  have deep:=DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns.two_faces D _ _ l.vertex l.left l.right r.vertex r.left r.right l.zx l.zy r.zy l.xy r.xy
    l.orientation r.orientation q fee Qpaid
  have outer:=DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns.two_faces D _ _ o1.vertex o1.left o1.right o2.vertex o2.left o2.right o1.zx o1.zy o2.zy o1.xy o2.xy
    o1.orientation o2.orientation (-0.5) 1.277634 DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineZeroTurns.outer
  have opposite : orient (M.diagram.center (sharedShell T (finRotate 9 j))) (M.diagram.center (sharedShell T j)) (M.diagram.center (sharedShell T i))=
      -orient (M.diagram.center (sharedShell T i)) (M.diagram.center (sharedShell T j)) (M.diagram.center (sharedShell T (finRotate 9 j))):=by
    dsimp [orient,vsub,cross];ring
  rw [opposite,neg_div] at outer
  push_cast at outer
  dsimp only
  linarith only [deep,outer]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Zero.B18Actual.NineDual
