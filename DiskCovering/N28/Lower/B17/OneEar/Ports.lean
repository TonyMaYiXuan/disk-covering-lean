module

public import DiskCovering.N28.Lower.B17.OneEar.Carrier
meta import DiskCovering.N28.Lower.B17.OneEar.Carrier

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.AnnularReading Classification.OneDeepPatch K10.TenChart K10.TenBodies K10.TenOrientation
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt)
open scoped BigOperators

abbrev Marks:=Finset (Fin 10)
def merge (p : Fin 10→Fin 10) (j i : Fin 10) := if p i=p (j+1) then p j else p i
def clusters (J : Marks):Fin 10→Fin 10:=(J.sort (·≤·)).foldl merge id
def representatives (J : Marks):=List.ofFn (clusters J) |>.eraseDups.mergeSort (fun i j=>decide (i≤j))
def port (J : Marks) (i : Fin 10) : Site:=siteAt (11+(representatives J).idxOf (clusters J i))
def refPort (J : Marks) (s : Site):=(representatives J)[s.val-11]?.getD 0
def offset (J : Marks):=11+(representatives J).length
def node (i : Node):Site:=siteAt i.val
def innerW (J : Marks) (i : Fin 10):=siteAt (offset J+i.val)
def outerW (J : Marks) (i : Fin 10):=siteAt (offset J+10+i.val)
def ground (J : Marks):=siteAt (offset J+20)
private theorem tags : ∀ (J : Marks),J.card≤4 →
    (∀ i,11≤(port J i).val ∧ (port J i).val<offset J ∧ refPort J (port J i)=clusters J i) ∧
    11≤offset J ∧ offset J≤21 :=by native_decide

noncomputable section
open scoped Classical
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A)
def Equal (J : Marks):Prop:=∀j∈J,A.supportOwner (M.S.edge j)=A.supportOwner (M.S.edge (j+1))
namespace Model
def innerTri (i : Fin 10):Triple:=M.body.faces[i.val]'(by rw [M.schema.1]; exact i.isLt)
theorem inner_mem (i : Fin 10):M.innerTri i∈M.body.faces:=List.getElem_mem (by rw [M.schema.1];exact i.isLt)
def innerFace (i : Fin 10):VoronoiFace d:=original M.S M.D (M.physical (M.inner_mem i))
def triangleSites (_J : Marks) (i : Fin 10):List Site:=
  let tr:=M.innerTri i
  [node tr.1,node tr.2.1,node tr.2.2]
end Model
export DiskCovering.N28.Lower.B17.OneEar.Core.Model (innerTri inner_mem innerFace triangleSites)
def shellSites (J : Marks) (i : Fin 10):List Site:=[port J i,node (K10.TenChart.shell (i+1)),node (K10.TenChart.shell i)]

def points (J : Marks) (s : Site) : Point:=
  if h:s.val<11 then M.pt ⟨s.val,h⟩
  else if s.val<offset J then M.supporter (refPort J s)
  else if s.val<offset J+10 then reflected M.reverse (M.innerFace (Fin.ofNat 10 (s.val-offset J))).witness
  else if s.val<offset J+20 then reflected M.reverse (M.shellFace (Fin.ofNat 10 (s.val-(offset J+10)))).witness
  else (0,0)

theorem node_at (J : Marks) (i : Node):points M J (node i)=M.pt i:=by
  simp [points,node,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show i.val<86 by have:=i.isLt; omega),i.isLt]

theorem port_at (J : Marks) (sm:J.card≤4) (join:Equal M J) (i : Fin 10):
    points M J (port J i)=M.supporter i :=by
  obtain ⟨h,le,rd⟩:=(tags J sm).1 i
  rw [points,dite_eq_right (not_lt.mpr h),ite_eq_left le,rd]
  have step (j) (hj:j∈J):M.supporter j=M.supporter (j+1):=by
    have e:=congrArg C.owner (join j hj)
    simp only [A.supportOwner_eq] at e
    exact congrArg (fun t=>reflected M.reverse (d t)) e
  have fold (xs : List (Fin 10)) (sub : ∀j∈xs,j∈J) (p : Fin 10→Fin 10)
      (ok:∀a,M.supporter (p a)=M.supporter a) : ∀a,M.supporter (xs.foldl merge p a)=M.supporter a:=by
    induction xs generalizing p with
    | nil=>exact ok
    | cons j xs ih=>
      apply ih (fun k hk=>sub k (List.mem_cons_of_mem _ hk)) (merge p j)
      intro k
      by_cases same:p k=p (j+1)
      · simp only [merge,ite_eq_left same]
        exact (ok j).trans ((step j (sub j List.mem_cons_self)).trans ((ok (j+1)).symm.trans
          ((congrArg M.supporter same.symm).trans (ok k))))
      · simp [merge,same,ok]
  exact fold (J.sort (·≤·)) (fun j h=>by simpa using h) id (fun _=>rfl) i

theorem witness_at (J : Marks) (sm:J.card≤4) (i : Fin 10) :
    points M J (innerW J i)=reflected M.reverse (M.innerFace i).witness ∧
    points M J (outerW J i)=reflected M.reverse (M.shellFace i).witness ∧ points M J (ground J)=(0,0) :=by
  obtain ⟨_,lo,hi⟩:=tags J sm
  have i0:=i.isLt
  have a:(innerW J i).val=offset J+i.val:=by simp [innerW,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show offset J+i.val<86 by omega)]
  have b:(outerW J i).val=offset J+10+i.val:=by simp [outerW,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show offset J+10+i.val<86 by omega)]
  have c:(ground J).val=offset J+20:=by simp [ground,siteAt,Fin.ofNat,Nat.mod_eq_of_lt (show offset J+20<86 by omega)]
  constructor
  · simp [points,a,show ¬offset J+i.val<11 by omega,show ¬offset J+i.val<offset J by omega,
      show offset J+i.val<offset J+10 by omega]
  constructor
  · simp [points,b,show ¬offset J+10+i.val<11 by omega,show ¬offset J+10+i.val<offset J by omega,
      show ¬offset J+10+i.val<offset J+10 by omega,show offset J+10+i.val<offset J+20 by omega]
  · simp [points,c,show ¬offset J+20<11 by omega,show ¬offset J+20<offset J by omega,
      show ¬offset J+20<offset J+10 by omega]

private theorem sqDist_comm (a b : Point):sqDist a b=sqDist b a:=by unfold sqDist; ring

private theorem rim_member {rev : Bool} (S : Reading 10 A.rim.size rev) (j : Fin 10) :
    A.rim.vertex (S.map j) ∈ (A.rim.outsideFace (S.edge j)).val ∧
    A.rim.vertex (S.map (j+1)) ∈ (A.rim.outsideFace (S.edge j)).val ∧
    A.rim.support (S.edge j) ∈ (A.rim.outsideFace (S.edge j)).val := by
  rw [A.rim.outside_vertices]
  have step := S.step j
  cases rev
  · have eq : finRotate _ (S.map j) = S.map (j+1) := by
      symm
      simpa only [Bool.false_eq_true, ite_false, finRotate_apply] using step
    simp [Classification.AnnularReading.Reading.edge, eq]
  · have eq : finRotate _ (S.map (j+1)) = S.map j := by
      simpa only [ite_true, finRotate_apply] using step
    simp [Classification.AnnularReading.Reading.edge, eq, finRotate_apply]

theorem rods (J : Marks) (sm:J.card≤4) (join:Equal M J) (hn : NormalizedCover d upperRadius) (i : Fin 10) :
    (∀s∈triangleSites M J i,sqDist (points M J s) (points M J (innerW J i))≤upperRadius^2) ∧
    (∀s∈shellSites J i,sqDist (points M J s) (points M J (outerW J i))≤upperRadius^2) :=by
  obtain ⟨w,v,_⟩:=witness_at M J sm i
  have inner (j : Node) (h:j∈corners (M.innerTri i)) :
      sqDist (points M J (node j)) (points M J (innerW J i))≤upperRadius^2 :=by
    rw [node_at,w,pt,K10.TenOrientation.point,Classification.OrientedPatch.point,reflected_distance]
    have mem:(Classification.OneDeepPatch.chart M.S M.D).node j∈(M.innerFace i).val:=Finset.mem_map.mpr ⟨j,h,rfl⟩
    rw [sqDist_comm]
    exact cell_distance_le hn.covering ((M.innerFace i).witness_mem hn.no_three_collinear _ mem)
  constructor
  · intro s hs
    simp only [triangleSites,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl <;> apply inner <;> simp [corners]
  · intro s hs
    obtain ⟨a,b,c⟩ := rim_member M.S i
    have cap (j : Fin 28) (mem:j∈(M.shellFace i).val) :
        sqDist (reflected M.reverse (d j)) (points M J (outerW J i))≤upperRadius^2:=by
      rw [v,reflected_distance,sqDist_comm]
      exact cell_distance_le hn.covering ((M.shellFace i).witness_mem hn.no_three_collinear _ mem)
    rcases (by simpa only [shellSites,List.mem_cons,List.not_mem_nil,or_false] using hs :
        s=port J i ∨ s=node (K10.TenChart.shell (i+1)) ∨ s=node (K10.TenChart.shell i)) with rfl|rfl|rfl
    · rw [port_at M J sm join]; exact cap _ c
    · rw [node_at]; change sqDist (rimPt M (i+1)) _≤_; rw [rim_points]; exact cap _ b
    · rw [node_at]; change sqDist (rimPt M i) _≤_; rw [rim_points]; exact cap _ a

end
end DiskCovering.N28.Lower.B17.OneEar.Core
