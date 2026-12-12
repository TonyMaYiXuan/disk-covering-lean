module

public import DiskCovering.N28.Lower.B17.OneEar.Core
meta import DiskCovering.N28.Lower.B17.OneEar.Core

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core
open Root (upperRadius)
open Geometry.Basic (sqNorm)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.AnnularReading Classification.OneDeepPatch
open K10.TenChart K10.TenBodies K10.TenOrientation
open B16.LowDegree.DeepPayment (patch)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A)

private theorem sort (b : Body) (h : b∈K10.TenBodies.Original.bodies.toList) :
    ∀ t∈b.faces,t.1.val<10 ∧ t.2.1.val<10 :=by
  have checked:K10.TenBodies.Original.bodies.all (fun f=>f.faces.all (fun t=>decide (t.1.val<10 ∧ t.2.1.val<10)))=true:=by native_decide
  have ok:=Array.all_eq_true_iff_forall_mem.mp checked b (by simpa using h)
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp ok t ht)

def exchange (F : K10.TenCarrier.Cell A) : K10.TenCarrier.Cell A where
  face:=F.face
  inPatch:=F.inPatch
  x:=F.y
  y:=F.x
  xShell:=F.yShell
  yShell:=F.xShell
  distinct:=F.distinct.symm
  vertices:=by rw [F.vertices]; simp [Finset.pair_comm]
  u:=F.v
  v:=F.u
  u_nonneg:=F.v_nonneg
  v_nonneg:=F.u_nonneg
  mass:=by linarith only [F.mass]
  fst:=by linarith only [F.fst]
  snd:=by linarith only [F.snd]

structure Origin (M : Model A) where
  cell : K10.TenCarrier.Cell A
  triangle : Triple
  member : triangle∈M.body.faces
  deep : triangle.2.2=10
  left : (Classification.OneDeepPatch.chart M.S M.D).node triangle.1=cell.x
  right : (Classification.OneDeepPatch.chart M.S M.D).node triangle.2.1=cell.y

theorem lift_origin (F : K10.TenCarrier.Cell A) : Nonempty (Origin M) :=by
  let T:=Classification.OneDeepPatch.chart M.S M.D
  have verts : F.face.val∈Geometry.CentralPatch.CentralPatchEuler.faceSets d (originalBlock A.root):=
    Finset.mem_filter.mpr ⟨F.face.property,(Finset.mem_filter.mp F.inPatch).2⟩
  obtain ⟨f,inside,eq⟩:=Finset.mem_image.mp (T.push_patch.symm ▸ verts)
  rw [←M.faces_eq] at inside
  obtain ⟨tr,ht,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp inside)
  have xr:=sort M.body M.inventory tr ht
  have root : T.node 10=A.root.val:=by simp [T,Classification.OneDeepPatch.chart]
  have closed : ∀ k : Node,k∈corners tr ↔ T.node k∈F.face.val:=by
    intro k
    rw [←eq]
    simp [Classification.OneDeepPatch.Chart.push]
  have contains : (10:Node)∈corners tr:=(closed 10).mpr (by rw [root,F.vertices]; simp)
  have third : tr.2.2=10 :=by
    rcases Finset.mem_insert.mp contains with eq0|h
    · have val:=congrArg Fin.val eq0; change 10=tr.1.val at val; omega
    · rcases Finset.mem_insert.mp h with eq1|h2
      · have val:=congrArg Fin.val eq1; change 10=tr.2.1.val at val; omega
      · exact (Finset.mem_singleton.mp h2).symm
  have rootOff {k:Node} (hk:k.val<10):T.node k≠A.root.val:=by
    intro eq
    have same:=T.node.injective (eq.trans root.symm)
    have h:=congrArg Fin.val same; change k.val=10 at h; omega
  have belongs {k:Node} (hk:k.val<10) (he:k∈corners tr):T.node k=F.x ∨ T.node k=F.y:=by
    have inc:=(closed k).mp he
    rw [F.vertices] at inc
    simpa only [Finset.mem_insert,Finset.mem_singleton,rootOff hk,false_or] using inc
  have neq : T.node tr.1≠T.node tr.2.1:=T.node.injective.ne (by
    have info:=M.oriented.1 _ (M.physical ht)
    rw [(M.schema.2.2 tr ht).1] at info
    exact info.2.1)
  rcases belongs xr.1 (by simp [corners]) with a|a <;> rcases belongs xr.2 (by simp [corners]) with b|b
  · exact False.elim (neq (a.trans b.symm))
  · exact ⟨⟨F,tr,ht,third,a,b⟩⟩
  · exact ⟨⟨exchange F,tr,ht,third,a,b⟩⟩
  · exact False.elim (neq (a.trans b.symm))

def mesh (path : List (Fin 4)):=path.foldl K10.TenGrid.child K10.TenGrid.root

theorem contains_child (F : Origin M) (path : List (Fin 4)) (old : K10.TenGrid.Contains (mesh path) F.cell.u F.cell.v) :
    ∃ q : Fin 4,K10.TenGrid.Contains (mesh (path++[q])) F.cell.u F.cell.v :=by
  simpa [mesh,List.foldl_append] using K10.TenGrid.descent old

def atCenter (t : Triple) (z : K10.TenGrid.Parameter) : Point :=
  let a:=M.pt 10
  let b:=M.pt t.1
  let c:=M.pt t.2.1
  ((1-(z.1:ℝ)-z.2)*a.1+(z.1:ℝ)*b.1+(z.2:ℝ)*c.1,
   (1-(z.1:ℝ)-z.2)*a.2+(z.1:ℝ)*b.2+(z.2:ℝ)*c.2)

theorem centroid (F : Origin M) (hn : NormalizedCover d upperRadius) (T : K10.TenGrid.Triangle) (cost : ℚ)
    (contains : K10.TenGrid.Contains T F.cell.u F.cell.v)
    (radius : ∀ p∈[T.a,T.b,T.c],K10.TenGrid.radiusAt (K10.TenGrid.center T) p≤cost) :
    sqNorm (atCenter M F.triangle (K10.TenGrid.center T))≤((cost:ℝ)*upperRadius)^2 :=by
  have bound:=K10.TenGrid.centroid F.cell hn contains radius
  let a:=K10.TenGrid.center T
  have flip:atCenter M F.triangle a=reflected M.reverse (K10.TenGrid.affine F.cell (K10.TenGrid.P a)):=by
    unfold atCenter pt K10.TenOrientation.point Classification.OrientedPatch.point
    rw [F.left,F.right,show (Classification.OneDeepPatch.chart M.S M.D).node 10=A.root.val by simp [Classification.OneDeepPatch.chart]]
    cases h:M.reverse <;> ext <;> simp [reflected,reflect,K10.TenGrid.affine]; ring
  change sqNorm (atCenter M F.triangle a)≤_
  rw [flip]
  cases h:M.reverse <;> simpa [reflected,reflect_norm] using bound

end
end DiskCovering.N28.Lower.B17.OneEar.Core
