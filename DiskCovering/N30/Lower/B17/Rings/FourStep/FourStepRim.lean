module

public import DiskCovering.N30.Lower.B18.Planar.Run
public import DiskCovering.N30.Lower.B17.Mothers.FourStepPlanes
public import DiskCovering.N30.Lower.Classification.ShortCapsLeafEar
public import DiskCovering.N30.Lower.B17.Mothers.DoubleEarPrice
meta import DiskCovering.N30.Lower.B18.Planar.Run
meta import DiskCovering.N30.Lower.B17.Mothers.FourStepPlanes
meta import DiskCovering.N30.Lower.Classification.ShortCapsLeafEar
meta import DiskCovering.N30.Lower.B17.Mothers.DoubleEarPrice

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Rings.FourStep
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices B15.PositiveCells.ShellFan
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

def four_bridge (span : MixedSpan M.diagram) (i : Fin P.size)
    (four : B18.Planar.B18Actual.RunGeometry.steps M P full i=4) :
    Bridge M.diagram (B18.Planar.B18Actual.RunGeometry.first M P i) (path M.diagram (B18.Planar.B18Actual.RunGeometry.first M P i) 4) := by
  let w:=width M P full i
  have left:=B18.Planar.B18Actual.RunGeometry.serial_edge M P full i ⟨0,by have :=length_three M P full i;omega⟩
  have right:=B18.Planar.B18Actual.RunGeometry.serial_edge M P full i ⟨w,by have :=length_three M P full i;dsimp only [w,width];omega⟩
  have atEnd:=B18.Planar.B18Actual.RunGeometry.serial_at_of_span M P full span i w le_rfl
  change site M P full i ⟨w,_⟩=path M.diagram (B18.Planar.B18Actual.RunGeometry.first M P i) (B18.Planar.B18Actual.RunGeometry.steps M P full i) at atEnd
  rw [four] at atEnd
  rw [atEnd] at right
  dsimp only [site,O] at left
  have fs : B18.Planar.B18Actual.RunGeometry.first M P i=serial M P full i ⟨0,by have :=length_three M P full i;omega⟩:=
    (first_serial M P full i).symm
  refine ⟨P.vertex i,full ▸ (Finset.mem_inter.mp (P.vertex_mem i)).1,?_,right⟩
  rw [fs]
  exact left.symm
end
end DiskCovering.N30.Lower.B17.Rings.FourStep

namespace DiskCovering.N30.Lower.B17.Rings.FourStep
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices B15.PositiveCells.ShellFan
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators
noncomputable section

def earTariff : Classification.ShortCaps.Price :=
  ⟨1.69,0.36974,1,11+(1.69-Classification.OwnerTriangle.chordRate)*Classification.OwnerTriangle.width/0.36974,36⟩

private theorem tariff_valid : earTariff.accepted=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ear_outside {i j : Fin D.B} (P : Bridge D i (path D i 4))
    {f : D.Face} (ear : Ear D f j) (he : face D j∈outsideFaces D P)
    (hb : D.B=17) (hn : D.m≤30) (hU : D.rho<upperRadius) : False:=by
  let E:=outsidePair D i j 4 2
  let U:=outsideFaces D P
  let e:=face D j
  let F:=U.erase e
  let a:=point D j 0
  let b:=point D j 2
  let turn:=edgeTurn D j+edgeTurn D (N D j)
  have step₂ : path D j 2=N D (N D j):=by rw [path_step D j 1,path_step D j 0]; rfl
  have dis:=Classification.ShortCaps.LeafEar.no_overlap D P (by omega) ear he
  have ec : E.card=11:=by
    dsimp only [E,outsidePair]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint dis,steps_card D i (by omega),steps_card D j (by omega),hb]
  have fc : F.card≤36:=by
    have ct:=span_le_cap_faces D (by decide) (by omega) P
    have total:=(diagram_faces D).2
    have outside : U.card+(capFaces D P).card=D.faces.card:=by
      dsimp only [U]
      rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
      exact show Fintype.card D.Face=D.faces.card from Fintype.card_coe _
    change (U.erase e).card≤36
    dsimp only [U] at outside ⊢
    rw [Finset.card_erase_of_mem he]
    omega
  have limits:=Finset.sum_le_sum (s:=F) (fun t _=>Classification.ShortCaps.face_le D hU t)
  rw [Finset.sum_const,nsmul_eq_mul] at limits
  have cap := mul_le_mul_of_nonneg_right (show (F.card:ℝ)≤36 by exact_mod_cast fc)
    (show 0≤(Classification.AngleSupport.charge:ℝ) by norm_num [Classification.AngleSupport.charge,upperRadiusQ])
  have remaining:=Finset.sum_erase_add U (Classification.ShortCaps.faceFlux D) he
  change (∑ g∈F,Classification.ShortCaps.faceFlux D g)+Classification.ShortCaps.faceFlux D e=_ at remaining
  have all:=Finset.sum_sdiff (Finset.subset_univ (capFaces D P)) (f:=Classification.ShortCaps.faceFlux D)
  have owner:=cap_area D (by decide) (by omega) P
  change (∑g∈capFaces D P,Classification.ShortCaps.faceFlux D g)=_ at owner
  rw [owner,full_flux D] at all
  change (∑g∈U,Classification.ShortCaps.faceFlux D g)+_= _ at all
  have area:=ear_identity D ear
  have fixed : Classification.ShortCaps.faceFlux D e=2*upperRadius^2*B16.StarFaceGeometry.area (face D j) upperRadius:=by
    rw [show Classification.ShortCaps.faceFlux D e=_ from Classification.OwnerAreaBudget.face_flux_eq D e]
    change 2*D.rho^2*B16.StarFaceGeometry.area (face D j) D.rho=_
    unfold B16.StarFaceGeometry.area
    field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',show upperRadius≠0 by norm_num [upperRadius,upperRadiusQ]]
  have debit : Classification.ShortCaps.faceFlux D e=arcCross D j 0 2-cross a b:=by
    have p0 : path D j 0=j:=rfl
    rw [fixed,area]
    simp only [arcCross,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    simp only [a,b,point,path_step,p0,O,N]
  have crossTotal:=Finset.sum_sdiff (Finset.subset_univ (steps D i 4∪steps D j 2)) (f:=edgeCross D)
  rw [Finset.sum_union dis,arc_cross_sum D (by omega : 4≤D.B),arc_cross_sum D (by omega : 2≤D.B)] at crossTotal
  change (∑v∈E,edgeCross D v)+_=_ at crossTotal
  have turnTotal:=Finset.sum_sdiff (Finset.subset_univ (steps D i 4∪steps D j 2)) (f:=edgeTurn D)
  have two : (∑ t∈steps D j 2,edgeTurn D t)=turn:=by
    have p0 : path D j 0=j:=rfl
    rw [steps,Finset.sum_image (path_injOn D j (by omega : 2≤D.B))]
    simp [turn,Finset.sum_range_succ,path_step,p0,N]
  rw [Finset.sum_union dis,steps_turn D P (by omega) (by decide) hU,two,full_turns D] at turnTotal
  change (∑v∈E,edgeTurn D v)+_=2*Real.pi at turnTotal
  obtain ⟨_,ordinary,_⟩:=Classification.ShortCaps.Price.accepted_data tariff_valid
  have single (v : Fin D.B) : (1.69:ℝ)*edgeTurn D v≤edgeCross D v+0.36974:=by
    obtain ⟨h,hz,hu,H,eq⟩:=switch_angle_budget D hU v
    rw [show edgeCross D v=_ from eq]
    exact Classification.AngleSupport.affine_support ordinary (by norm_num [earTariff]) (by norm_num [earTariff]) h hz hu H
  have ss:=Finset.sum_le_sum (s:=E) (fun v _=>single v)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,ec,Nat.cast_ofNat] at ss
  have tariff:=Classification.ShortCaps.Price.endpoint_floor D P hU tariff_valid
  have paid:=Classification.OwnerTriangle.chord D j hU f ear.endpoints.1 ear.endpoints.2
  change 0≤turn ∧ turn≤(Classification.OwnerTriangle.width:ℝ) ∧ (Classification.OwnerTriangle.chordRate:ℝ)*turn≤
    cross (D.center (O D j)) (D.center (O D (N D (N D j)))) at paid
  have chord : (Classification.OwnerTriangle.chordRate:ℝ)*turn≤cross a b:=by
    change (Classification.OwnerTriangle.chordRate:ℝ)*turn≤cross (D.center (O D j)) (D.center (O D (path D j 2)))
    rw [step₂];exact paid.2.2
  have extrusion:=mul_le_mul_of_nonneg_left paid.2.1
    (show 0≤1.69-(Classification.OwnerTriangle.chordRate:ℝ) by norm_num [Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width,upperRadiusQ])
  change (earTariff.faces:ℝ)*(Classification.AngleSupport.charge:ℝ) <
    (earTariff.slope:ℝ)*(2*Real.pi*(earTariff.turnShare:ℝ)-DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i 4))-
    (earTariff.edges:ℝ)*(earTariff.intercept:ℝ)+cross (point D i 0) (D.center P.middle)+
    cross (D.center P.middle) (point D i 4) at tariff
  norm_num [earTariff,Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width,upperRadiusQ] at tariff extrusion chord
  linarith only [tariff,extrusion,chord,turnTotal,crossTotal,all,remaining,limits,cap,debit,ss]

end
end DiskCovering.N30.Lower.B17.Rings.FourStep

namespace DiskCovering.N30.Lower.B17.Rings.FourStep
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B17.Mothers Mothers.FourStep
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open B18.OriginalEars B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
noncomputable section

def side (a b : Point) := sqDist a b/upperRadius^2
def wedge (a b s : Point) := (cross a b-cross a s-cross s b)/(2*upperRadius^2)

/-- A support for the oriented area gained by replacing the two shell rods
with their common chord. The determinant and the two rod squares use the
same three points, with either sign of the determinant allowed. -/
theorem triangle (a b s : Point) {t : ℝ} (hp : 0<t) :
    wedge a b s≤(t-1/t)/8*side a b+(side a s+side s b)/(4*t):=by
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have h : 4*t*(cross a b-cross a s-cross s b)≤
      (t^2-1)*sqDist a b+2*(sqDist a s+sqDist s b):=by
    unfold cross sqDist
    nlinarith only [sq_nonneg (t*(b.1-a.1)-(2*s.2-a.2-b.2)),
      sq_nonneg (t*(b.2-a.2)+(2*s.1-a.1-b.1))]
  have scaled:=div_le_div_of_nonneg_right h (show 0≤8*t*upperRadius^2 by positivity)
  convert scaled using 1 <;> simp only [wedge,side] <;> field_simp [hp.ne',u.ne'] <;> ring

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem face_on_chord (D : RadialStrictVoronoiCover n Root.radius) (f : D.Face) {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val) :
    area f upperRadius≤chordCapacity 0 (length (vsub (D.center a) (D.center b))/(2*upperRadius)):=by
  let K:=f.val\{a,b}
  have pair : ({a,b} : Finset (Fin D.m))⊆f.val:=
    Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)
  have hc : (f.val∩K).card=1:=by
    rw [Finset.inter_eq_right.mpr (show K⊆f.val from Finset.sdiff_subset)]
    change (f.val\{a,b}).card=1
    rw [Finset.card_sdiff_of_subset pair,f.card,Finset.card_pair ne]
  have aa : a∉K:=by simp [K]
  have bb : b∉K:=by simp [K]
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have h:=one_face D 0 u (D.rho_lt.trans radius_lt_upperRadius).le
    (f:=f) (Q:=K) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩)
  rw [chord_of_pair D hc ne.symm hb ha bb aa upperRadius,zero_mul,add_zero] at h
  exact h

/-- For either actual SSO, pay its area and the square of its edge shared
with the four-step cap at the same tariff. -/
theorem port (D : RadialStrictVoronoiCover n Root.radius) (j : Fin 96) (f : D.Face) {a b : Fin D.m} (ne : a≠b) (ha : a∈f.val) (hb : b∈f.val) :
    area f upperRadius+side (D.center a) (D.center b)/(4*(parameter j:ℝ))≤(charge j:ℝ):=by
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have h:=face_on_chord D f ne ha hb
  let d:=length (vsub (D.center a) (D.center b))/(2*upperRadius)
  have rod:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f ha) (D.witness_rods f hb)
  have h0 : 0≤d:=div_nonneg (length_nonneg _) (by positivity)
  have h1 : d≤1:=by
    apply (div_le_one (show 0<2*upperRadius by positivity)).mpr
    change length (vsub (D.center a) (D.center b))≤2*D.rho at rod
    linarith only [rod,D.rho_lt.trans radius_lt_upperRadius]
  have pos : 0<(parameter j:ℝ):=Rat.cast_pos.mpr (planes_checked j).1
  have bill:=chord_support (row j) ⟨le_rfl,by change 0≤1/parameter j;exact div_nonneg zero_le_one (planes_checked j).1.le⟩
    (planes_checked j).2 h0 h1
  simp only [row,Rat.cast_zero,Rat.cast_div,Rat.cast_one,zero_mul,zero_add] at bill
  have eq : side (D.center a) (D.center b)/(4*(parameter j:ℝ))=(1/(parameter j:ℝ))*d^2:=by
    unfold side d
    rw [div_pow,length_sq]
    change sqDist (D.center a) (D.center b)/upperRadius^2/(4*(parameter j:ℝ))=
      1/(parameter j:ℝ)*(sqDist (D.center a) (D.center b)/(2*upperRadius)^2)
    field_simp [u.ne',pos.ne'];ring
  change area f upperRadius≤chordCapacity 0 d at h
  rw [eq]
  linarith only [h,bill]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=M.diagram.interiorSites)

def Paid (i : Fin P.size) : Prop :=
  let a:=point M.diagram (B18.Planar.B18Actual.RunGeometry.first M P i) 0
  let b:=point M.diagram (B18.Planar.B18Actual.RunGeometry.first M P i) 4
  let s:=M.diagram.center (P.vertex i)
  ∀j : Fin 96,wedge a b s+area (P.outsideFace (previous P i)) upperRadius+area (P.outsideFace i) upperRadius≤
    ((parameter j:ℝ)-1/(parameter j:ℝ))/8*side a b+2*(charge j:ℝ)

theorem paid (hm : M.diagram.m=30) (hb : M.diagram.B=17) (i : Fin P.size)
    (four : B18.Planar.B18Actual.RunGeometry.steps M P whole i=4) : Paid M P i:=by
  let D:=M.diagram
  have span:=mixed_span_seventeen D hb hm.le (D.rho_lt.trans radius_lt_upperRadius)
  have endAt:=B18.Planar.B18Actual.RunGeometry.serial_at_of_span M P whole span i (width M P whole i) le_rfl
  have endEq : index M P i=path D (B18.Planar.B18Actual.RunGeometry.first M P i) 4:=by
    rw [←four];exact (last_serial M P whole i).symm.trans endAt
  let a:=P.support (previous P i);let b:=P.support i;let s:=P.vertex i
  have left : point D (B18.Planar.B18Actual.RunGeometry.first M P i) 0=D.center a:=
    congrArg D.center (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq D.boundary P (previous P i))
  have right : point D (B18.Planar.B18Actual.RunGeometry.first M P i) 4=D.center b:=by
    unfold point;rw [←endEq,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq]
  have ne (k : Fin P.size) : s≠P.support k:=fun eq=>
    (mem_interiorSites.mp (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1)) (by dsimp only [s] at eq;exact eq.symm ▸ P.support_outer k)
  have av : a∈(P.outsideFace (previous P i)).val:=by rw [P.outside_vertices];simp [a]
  have sv : s∈(P.outsideFace (previous P i)).val:=by rw [P.outside_vertices,next_previous];simp [s]
  have bv : b∈(P.outsideFace i).val:=by rw [P.outside_vertices];simp [b]
  have si : s∈(P.outsideFace i).val:=by rw [P.outside_vertices];simp [s]
  intro j
  have A:=port D j (P.outsideFace (previous P i)) (ne _).symm av sv
  have B:=port D j (P.outsideFace i) (ne _) si bv
  have tri:=triangle (D.center a) (D.center b) (D.center s) (Rat.cast_pos.mpr (planes_checked j).1)
  rw [left,right]
  dsimp only [a,b,s,D] at A B tri ⊢
  rw [add_div] at tri
  linarith only [A,B,tri]

end
end DiskCovering.N30.Lower.B17.Rings.FourStep
