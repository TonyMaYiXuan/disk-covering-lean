module

public import DiskCovering.N28.Lower.B17.K10.OriginalBodies
public import DiskCovering.N28.Lower.B17.OneEar.Supports
public import DiskCovering.N28.Lower.B17.K10.Symmetry
public import DiskCovering.N28.Lower.B17.K10.Grid
meta import DiskCovering.N28.Lower.B17.OneEar.Supports
meta import DiskCovering.N28.Lower.B17.K10.Symmetry
meta import DiskCovering.N28.Lower.B17.K10.Grid

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core
open Root (upperRadius)
open Geometry.Basic (cross length)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.AnnularReading Classification.OneDeepPatch
open K10.TenChart K10.TenBodies K10.TenOrientation
open B16.LowDegree.DeepPayment (patch outerArea patch_sum)
open Minimality.TwoSideCapacity (area2)
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open scoped Classical BigOperators

def tiles (b : Body):=(b.faces.map corners).toFinset
private def standard (b : Body):Prop:=
  b.faces.length=10 ∧ (b.faces.map corners).Nodup ∧ ∀ t∈b.faces,form (corners t)=t ∧
    (t.2.2=10 → t.1.val<10 ∧ t.2.1.val<10)
private instance (b : Body):Decidable (standard b):=by unfold standard; infer_instance
private theorem input : K10.TenBodies.Original.bodies.all (fun b=>decide (standard b))=true:=by native_decide

private theorem recover (b : Body) (r : Bool) (t : Fin 10):
    K10.TenSymmetry.relabel r t (image b r t)=tiles b:=by
  let P:=K10.TenSymmetry.ren r t
  have recover (v : Triple) : ({place r t v.1,place r t v.2.1,place r t v.2.2}:Tile).map P.symm.toEmbedding=corners v :=by
    change ({P v.1,P v.2.1,P v.2.2}:Tile).map P.symm.toEmbedding=_
    simp [corners]
  ext f
  constructor
  · intro h
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨v,hv,h⟩:=List.mem_map.mp (List.mem_toFinset.mp hg)
    rcases v with ⟨a,b',c⟩
    dsimp only at h
    rw [←h,recover (a,b',c)]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hv,rfl⟩)
  · intro h
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp h)
    rcases v with ⟨a,b',c⟩
    refine Finset.mem_image.mpr ⟨{place r t a,place r t b',place r t c},?_,recover (a,b',c)⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a,b',c),hv,rfl⟩)

noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

structure Model (A : Frame d σ C) where
  body : Body
  inventory : body∈K10.TenBodies.Original.bodies.toList
  reverse : Bool
  S : Reading 10 A.rim.size reverse
  D : deepSites d={A.root.val}
  faces_eq : tiles body=(Classification.OneDeepPatch.chart S D).patch
  oriented : Balanced (Classification.OneDeepPatch.chart S D).patch

theorem actual (h17 : C.count=17) (h10 : A.rim.size=10) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (deg : 4≤(neighbors d A.root.val).card ∧ (neighbors d A.root.val).card≤8) : Nonempty (Model A) :=by
  obtain ⟨_,D⟩:=K10.TenCarrier.saturated A h17 h10
  let S:=Classification.AnnularReading.around h10 ⟨0,by omega⟩ false
  obtain ⟨b,mem,r,t,h⟩:=K10.TenBodies.extract K10.TenBodies.Original.bodies K10.TenBodies.Original.moves (K10.TenBodies.actual K10.TenBodies.Original.bodies K10.TenBodies.Original.moves K10.TenBodies.Original.exhaustive h17 h10 hu hn deg S D).1
  let S':=K10.TenSymmetry.read S r t
  have eq : (Classification.OneDeepPatch.chart S' D).patch=tiles b:=by rw [K10.TenSymmetry.patch,←h,recover]
  have bal:=K10.TenBodies.actual K10.TenBodies.Original.bodies K10.TenBodies.Original.moves K10.TenBodies.Original.exhaustive h17 h10 hu hn deg S' D
  exact ⟨⟨b,mem,_,S',D,eq.symm,bal.2⟩⟩

namespace Model
variable (M : Model A)
theorem schema : M.body.faces.length=10 ∧ (M.body.faces.map corners).Nodup ∧
    ∀ t∈M.body.faces,form (corners t)=t ∧ (t.2.2=10 → t.1.val<10 ∧ t.2.1.val<10) :=by
  obtain ⟨h,h',rest⟩:=of_decide_eq_true ((Array.all_eq_true_iff_forall_mem.mp input) M.body (by simpa using M.inventory))
  exact ⟨h,h',rest⟩

theorem physical {t : Triple} (ht : t∈M.body.faces) : corners t∈(Classification.OneDeepPatch.chart M.S M.D).patch:=
  M.faces_eq ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)

def tri (a b c : Point):=(cross a b+cross b c+cross c a)/2
def pt (i : Node):Point:=K10.TenOrientation.point M.S M.D i
def supporter (i : Fin 10):Point:=reflected M.reverse (d (A.rim.support (M.S.edge i)))
def rimPt (i : Fin 10):Point:=M.pt (K10.TenChart.shell i)
def shellFace (i : Fin 10):VoronoiFace d:=A.rim.outsideFace (M.S.edge i)
def innerArea (t : Triple):ℝ:=tri (M.pt t.1) (M.pt t.2.1) (M.pt t.2.2)
def outerFaceArea (i : Fin 10):ℝ:=tri (supporter M i) (rimPt M (i+1)) (rimPt M i)

theorem original_area (t : Triple) (ht:t∈M.body.faces) :
    M.innerArea t=area (K10.TenOrientation.original M.S M.D (M.physical ht)) :=by
  have b:=(M.oriented.1 _ (M.physical ht))
  have shape:=(M.schema.2.2 t ht).1
  rw [shape] at b
  have s₁:(t.1,t.2.1)≠(t.2.1,t.2.2):=fun e=>b.2.1 (congrArg Prod.fst e)
  have s₂:(t.1,t.2.1)≠(t.2.2,t.1):=fun e=>b.2.2.1 (congrArg Prod.fst e)
  have s₃:(t.2.1,t.2.2)≠(t.2.2,t.1):=fun e=>b.2.2.2 (congrArg Prod.fst e)
  rw [←positive M.S M.D M.oriented (M.physical ht)]
  simp [innerArea,tri,pt,integral,Classification.OrientedPatch.integral,Classification.OrientedPatch.edges,shape,s₁,s₂,s₃,add_assoc]

theorem inside_sum : (M.body.faces.map M.innerArea).sum=outerArea A :=by
  let F:=fun f:Tile=>integral M.S M.D f
  have eq : (M.body.faces.map M.innerArea).sum=((M.body.faces.map corners).map F).sum:=by
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact (M.original_area t ht).trans (positive M.S M.D M.oriented (M.physical ht)).symm
  rw [eq,←List.sum_toFinset _ M.schema.2.1]
  change (∑ t∈tiles M.body,F t)=_
  rw [M.faces_eq,←patch_sum]
  change (∑ t∈(Classification.OneDeepPatch.chart M.S M.D).patch,integral M.S M.D t)=∑ f∈patch A,area f
  rw [←Finset.sum_coe_sort (Classification.OneDeepPatch.chart M.S M.D).patch (integral M.S M.D),
    ←Finset.sum_coe_sort (patch A) area]
  let e := correspond M.S M.D
  calc
    _ = ∑ t, area (e t).val := Finset.sum_congr rfl (fun t _ => positive M.S M.D M.oriented t.property)
    _ = _ := e.sum_comp (fun f => area f.val)

theorem rim_original (i : Fin A.rim.size) :
    tri (d (A.rim.support i)) (d (A.rim.vertex (finRotate _ i))) (d (A.rim.vertex i))=
      area (A.rim.outsideFace i) :=by
  have outside:=A.rim.outside_vertices i
  have bdy:=A.rim.support_outer i
  have off (j):A.rim.support i≠A.rim.vertex j:=fun eq=>
    mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem j)).1) (eq ▸ bdy)
  have ht:=DiskCovering.N28.Lower.B17.FanSpan.corner_known A _ (A.rim.outside_edge i) (by rw [outside]; simp) (off _) (off _)
  change _=area2 (A.rim.outsideFace i)/2
  rw [ht.area]
  unfold tri; ring

theorem rim_points (j : Fin 10):rimPt M j=reflected M.reverse (d (A.rim.vertex (M.S.map j))) :=by
  unfold rimPt pt K10.TenOrientation.point Classification.OrientedPatch.point
  rw [K10.TenChart.onShell]
  rfl

private theorem reflected_rim_area {rev : Bool} (s : Reading 10 A.rim.size rev) (j : Fin 10) :
    tri (reflected rev (d (A.rim.support (s.edge j)))) (reflected rev (d (A.rim.vertex (s.map (j+1)))))
      (reflected rev (d (A.rim.vertex (s.map j)))) = area (A.rim.outsideFace (s.edge j)) := by
  have turn := s.step j
  have physical := rim_original (A := A) (s.edge j)
  cases rev
  · have e : finRotate _ (s.map j) = s.map (j+1) := by
      symm
      simpa only [Bool.false_eq_true, ite_false, finRotate_apply] using turn
    have eq : s.edge j = s.map j := by simp [Classification.AnnularReading.Reading.edge]
    rw [eq, e] at physical
    simpa only [eq, reflected, Bool.false_eq_true, ite_false] using physical
  · have e : finRotate _ (s.map (j+1)) = s.map j := by
      simpa only [ite_true, finRotate_apply] using turn
    have eq : s.edge j = s.map (j+1) := by simp [Classification.AnnularReading.Reading.edge, finRotate_apply]
    rw [eq, e] at physical
    rw [eq, ←physical]
    simp only [reflected, ite_true, tri, reflect_cross]
    unfold cross
    ring

theorem outer_area (j : Fin 10):outerFaceArea M j=area (M.shellFace j) := by
  rw [outerFaceArea, rim_points, rim_points]
  exact reflected_rim_area M.S j

theorem outer_sum : ∑ i,outerFaceArea M i=∑ i,area (A.rim.outsideFace i) :=by
  simp_rw [outer_area]
  let f:=fun i=>area (A.rim.outsideFace i)
  change (∑i,f (M.S.edge i))=_
  by_cases h:M.reverse=true
  · simpa [Classification.AnnularReading.Reading.edge,h] using ((finRotate 10).trans M.S.map).sum_comp f
  · simpa [Classification.AnnularReading.Reading.edge,h] using M.S.map.sum_comp f

end Model
export DiskCovering.N28.Lower.B17.OneEar.Core.Model (schema physical tri pt supporter rimPt shellFace innerArea outerFaceArea original_area inside_sum rim_original rim_points outer_area outer_sum)
end
end DiskCovering.N28.Lower.B17.OneEar.Core
