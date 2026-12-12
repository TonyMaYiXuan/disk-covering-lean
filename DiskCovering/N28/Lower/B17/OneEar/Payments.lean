module

public import DiskCovering.N28.Lower.B17.OneEar.Shape
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SegmentBudget

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length_sq sqNorm)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.AnnularReading Classification.OneDeepPatch K10.TenChart K10.TenBodies K10.TenOrientation
open DiskCovering.N28.Lower.Energy.Area.Network
open B16.LowDegree.DeepPayment (outerArea)
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A)

def score (z : Site→Point) (e : Edge):ℝ:=e.2.2*sqDist (z e.1) (z e.2.1)
theorem score_eq (z : Site→Point) (xs : List WeightedEdge) :
    (xs.map (DiskCovering.N28.Lower.Energy.Area.Network.WeightedEdge.value z)).sum=((tagsOf xs).map (score z)).sum := by
    rw [tagsOf, List.map_map]
    apply congrArg List.sum
    exact List.map_congr_left (fun _ _ => rfl)
private theorem atZero (p : Point) : sqDist p (0,0)=sqNorm p:=by simp [sqDist,sqNorm]
private theorem reflNorm (b : Bool) (p : Point) : sqNorm (reflected b p)=sqNorm p:=by cases b <;> simp [reflected,reflect_norm]
private theorem site_max (hn : NormalizedCover d upperRadius) (i : Fin 28) :
    sqNorm (reflected M.reverse (d i))≤((ratio^2-1:ℚ):ℝ)*upperRadius^2:=by
  rw [reflNorm]
  have eq : ((ratio^2-1:ℚ):ℝ)*upperRadius^2=1-upperRadius^2:=by norm_num [ratio,U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]
  exact eq.symm ▸ (hn.radial_wall i).le

theorem norm_paid (J : Marks) (sm:J.card≤4) (join:Equal M J) (hn : NormalizedCover d upperRadius)
    (es : List Edge) (c : ℚ) (ok:normShape J es c):
    (es.map (score (points M J))).sum≤(c:ℝ)*upperRadius^2:=by
  let w:=points M J
  have root:w (ground J)=(0,0):=(witness_at M J sm 0).2.2
  rcases ok with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩|⟨rfl,rfl⟩|⟨v,rfl⟩
  · have min:=boundary_center_far hn.covering (A.rim.support_outer (M.S.edge i))
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,score,port_at M J sm join,show points M J (ground J)=(0,0) from root,atZero,supporter,reflNorm]
    rw [←length_sq]
    have h:=pow_le_pow_left₀ (show 0≤1-upperRadius by norm_num [upperRadius,upperRadiusQ]) min 2
    have v: ((-((ratio-1)^2):ℚ):ℝ)*upperRadius^2= -(1-upperRadius)^2:=by norm_num [ratio,U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]
    rw [v]; norm_num; linarith only [h]
  · have min:=shell_far hn.covering (Finset.mem_inter.mp (A.rim.vertex_mem (M.S.map i))).2
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,score,node_at M J,show points M J (ground J)=(0,0) from root,atZero]
    change _*sqNorm (rimPt M i)≤_
    rw [rim_points,reflNorm,←length_sq]
    have h:=pow_le_pow_left₀ (show 0≤1-3*upperRadius by norm_num [upperRadius,upperRadiusQ]) min 2
    have v: ((-((ratio-3)^2):ℚ):ℝ)*upperRadius^2= -(1-3*upperRadius)^2:=by norm_num [ratio,U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadius,upperRadiusQ]
    rw [v]; norm_num; linarith only [h]
  · have deep:=B16.LowDegree.ElevenShell.deep_norm hn.covering le_rfl M.D
    have bound : (5*upperRadius-1)^2≤upperRadius^2:=by norm_num [upperRadius,upperRadiusQ]
    have v:=deep.trans bound
    simpa [score,node_at,root,w,atZero,pt,K10.TenOrientation.point,Classification.OrientedPatch.point,Classification.OneDeepPatch.chart,reflNorm] using v
  · rcases v with ⟨i,rfl⟩|⟨i,rfl⟩
    · simpa [score,node_at,show points M J (ground J)=(0,0) from root,atZero,pt,K10.TenOrientation.point,Classification.OrientedPatch.point] using site_max M hn ((Classification.OneDeepPatch.chart M.S M.D).node i)
    · simpa [score,port_at M J sm join,show points M J (ground J)=(0,0) from root,atZero,supporter] using site_max M hn (A.rim.support (M.S.edge i))

theorem arc_area (J : Marks) (sm:J.card≤4) (join:Equal M J) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (arcList M.body J) (points M J)= -(outerArea A+∑ i,area (A.rim.outsideFace i)):=by
  let z:=points M J
  let cash:=fun a : Arc=>(a.sign:ℝ)*cross (z a.i) (z a.j)
  have a (t : Triple):((arcs (innerTag t)).map cash).sum= -2*M.innerArea t:=by
    simp [cash,z,arcs,innerTag,node_at,innerArea,tri]; ring
  have b (i : Fin 10):((arcs (outerTag J i)).map cash).sum= -2*outerFaceArea M i:=by
    simp [cash,z,arcs,outerTag,port_at M J sm join,node_at,outerFaceArea,rimPt,tri]; ring
  have flatten {X : Type} (t : X→List Arc) (l : List X):((l.flatMap t).map cash).sum=(l.map (fun v=>((t v).map cash).sum)).sum:=by
    induction l with | nil=>rfl | cons v l ih=>simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
  have sumInner (xs : List Triple):(xs.map (fun t=>-2*M.innerArea t)).sum= -2*(xs.map M.innerArea).sum:=by
    induction xs with | nil=>simp | cons t l ih=>simp only [List.map_cons,List.sum_cons,ih]; ring
  change (((arcList M.body J).map cash).sum/2)=_
  rw [arcList,List.map_append,List.sum_append,flatten,flatten]
  simp only [Function.comp_apply,a,List.map_ofFn,List.sum_ofFn,b,←Finset.mul_sum,sumInner,M.inside_sum,outer_sum]
  ring

theorem simple_paid (s : Spec) (F : Origin M) (hn : NormalizedCover d upperRadius) (same : s.body.faces=M.body.faces)
    (sm:s.J.card≤4) (join:Equal M s.J)
    (loc:s.located=true → s.face=F.triangle ∧ K10.TenGrid.Contains (mesh s.path) F.cell.u F.cell.v)
    (rad:s.located=true → ∀t∈[(mesh s.path).a,(mesh s.path).b,(mesh s.path).c],K10.TenGrid.radiusAt (K10.TenGrid.center (mesh s.path)) t≤sqRadius s.path)
    (q : Charge) (ok:simple s q=true):q.Realized (points M s.J):=by
  have radius : (U : ℝ) = upperRadius := rfl
  cases q with
  | rod a b w l=>
    obtain ⟨rfl,i,inner|outer⟩:=of_decide_eq_true ok
    · obtain ⟨rfl,hit⟩:=inner
      have idx:M.body.faces[i.val]?=some (M.innerTri i):=List.getElem?_eq_getElem (by rw [M.schema.1];exact i.isLt)
      rw [same,idx] at hit
      have mem : a∈triangleSites M s.J i:=by simpa [triangleSites,incident,innerTag,or_assoc] using hit
      simpa [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,radius] using (rods M s.J sm join hn i).1 a mem
    · obtain ⟨rfl,hit⟩:=outer
      have mem : a∈shellSites s.J i:=by simpa [shellSites,incident,outerTag,or_assoc] using hit
      simpa [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,radius] using (rods M s.J sm join hn i).2 a mem
  | weightedArea as w cap es=>
    obtain ⟨rfl,norm|aff⟩:=of_decide_eq_true ok
    · simpa only [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,DiskCovering.N28.Lower.Energy.Area.Network.area,List.map_nil,List.sum_nil,zero_div,zero_add,score_eq,radius] using norm_paid M s.J sm join hn (tagsOf es) cap norm
    · obtain ⟨here,eq,rfl⟩:=aff
      obtain ⟨label,inside⟩:=loc here
      have h:=centroid M F hn (mesh s.path) (sqRadius s.path) inside (rad here)
      have origin:points M s.J (ground s.J)=(0,0):=(witness_at M s.J sm 0).2.2
      rw [label] at eq
      change 0/2+(es.map (DiskCovering.N28.Lower.Energy.Area.Network.WeightedEdge.value _)).sum≤_
      rw [zero_div,zero_add,score_eq,eq]
      let c:=K10.TenGrid.center (mesh s.path)
      have equality : ((affEdges s.J F.triangle s.path).map (score (points M s.J))).sum=sqNorm (atCenter M F.triangle c):=by
        simp only [affEdges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,score,node_at,origin,atCenter,c,sqDist,sqNorm]
        push_cast; ring
      rw [equality]; simpa only [Rat.cast_pow,mul_pow,radius] using h
  | _=>simp [simple] at ok

end
end DiskCovering.N28.Lower.B17.OneEar.Core
