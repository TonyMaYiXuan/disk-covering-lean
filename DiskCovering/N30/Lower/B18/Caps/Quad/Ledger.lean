module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Collar
public import DiskCovering.N30.Lower.Classification.B17Profile.Outer.Budget

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.ShortSeparator Classification.ShortCaps
open B16.StarFaceGeometry B16.TwoFiveStars B16.Individual.PhysicalFloor DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def norm (a b : Fin D.m) := cross (D.center a) (D.center b)/(2*upperRadius^2)
def wedge (i : Fin D.B) := norm D (O D i) (O D (N D i))
def ownerCharge (i : Fin D.B) := 41/5*edgeTurn D i-wedge D i

theorem face_norm (f : D.Face) :
    (∑ e∈directedEdges (positiveTriangle f),norm D e.1 e.2)=area f upperRadius := by
  change (∑ e∈directedEdges (positiveTriangle f),cross (D.center e.1) (D.center e.2)/(2*upperRadius^2))=_
  rw [←Finset.sum_div,Classification.OwnerAreaBudget.face_flux_eq D f]
  have hr:=Classification.OwnerAreaBudget.positive_radius D
  have hp : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  unfold area
  field_simp [hr.ne',hp.ne']

theorem flux : (∑ i,wedge D i)=∑ f : D.Face,area f upperRadius := by
  simp_rw [←face_norm D]
  calc (∑ i,wedge D i) = (∑ i,edgeCross D i)/(2*upperRadius^2) := by
        simp only [wedge,norm,edgeCross,←Finset.sum_div]
    _ = (∑ f : D.Face,faceFlux D f)/(2*upperRadius^2) := by rw [full_flux]
    _ = _ := by simp only [faceFlux,norm,edgeFlux,←Finset.sum_div]

theorem total : (∑ i,ownerCharge D i)+(∑ f : D.Face,area f upperRadius)=41/5*(2*Real.pi) := by
  simp only [ownerCharge,Finset.sum_sub_distrib,←Finset.mul_sum,full_turns,flux D]
  ring

theorem unused (hU : D.rho<upperRadius) (f : D.Face) : area f upperRadius≤maximumArea := by
  have pr:=Classification.OwnerAreaBudget.positive_radius D
  have scale : area f upperRadius≤area f D.rho:=div_le_div_of_nonneg_left (abs_nonneg _)
    (by positivity) (by have hh:=pow_le_pow_left₀ D.radius_nonneg hU.le 2;linarith only [hh])
  have mx:=tax_nonneg D.normalizedCover pr f
  unfold tax at mx
  linarith only [scale,mx]

/-- The indicators of the selected real rows fill the physical three-rod cap
precisely when their unoriented boundary is the cap boundary. -/
theorem identify {i : Fin D.B} {k : Nat} (P : Classification.ThreeEdge.Cut D i (path D i k)) (s : Finset D.Face)
    (bd : (∑ f∈s,faceBoundary f)=Classification.ThreeEdge.capChain D P) : Classification.ThreeEdge.capFaces D P=s := by
  let a : D.Face→ZMod 2:=fun f=>if f∈s then 1 else 0
  have filling : (∑ f,a f • faceBoundary f)=Classification.ThreeEdge.capChain D P := by
    rw [←bd]
    have cost (f : D.Face) : a f • faceBoundary f = if f∈s then faceBoundary f else 0 := by
      by_cases hf : f∈s <;> simp [a,hf]
    simp_rw [cost]
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have unique := (Classification.ThreeEdge.unique_filling D P).unique
    (Classical.choose_spec (Classification.ThreeEdge.unique_filling D P).exists) filling
  change Classification.ThreeEdge.coefficients D P=a at unique
  ext f
  simp [Classification.ThreeEdge.capFaces,unique,a]

structure Lot where
  steps : Finset (Fin D.B)
  faces : Finset D.Face
  fee : ℝ

def Paid (L : Lot D) :=
  (∑ i∈L.steps,ownerCharge D i)+(∑ f∈L.faces,area f upperRadius)≤L.fee

def capLot {i : Fin D.B} {k : Nat} (P : Classification.ThreeEdge.Cut D i (path D i k)) (root : D.Face) : Lot D :=
  ⟨Classification.ShortCaps.steps D i k,insert root (Classification.ThreeEdge.capFaces D P),maximumArea-(DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.offset k:ℝ)⟩

theorem cap_paid {i : Fin D.B} {k : Nat} (P : Classification.ThreeEdge.Cut D i (path D i k)) (root : D.Face)
    (pf : P.p∈root.val) (sf : P.s∈root.val) (outside : root∉Classification.ThreeEdge.capFaces D P)
    (hU : D.rho<upperRadius) (h1 : 1≤k) (h8 : k≤8) (hk : k<D.B) : Paid D (capLot D P root) := by
  let w:=fun e : Fin D.m × Fin D.m=>norm D e.1 e.2
  have flow:=Classification.ThreeEdge.cap_integral D h1 hk P w (by intro a b;dsimp [w,norm,cross];ring)
  change (∑ f∈Classification.ThreeEdge.capFaces D P,∑ e∈directedEdges (positiveTriangle f),norm D e.1 e.2)=
    (∑ j∈Classification.ShortCaps.steps D i k,wedge D j)-norm D (O D i) P.p-norm D P.p P.s-norm D P.s (O D (path D i k)) at flow
  simp_rw [face_norm D] at flow
  have turns : (∑ t∈Classification.ShortCaps.steps D i k,edgeTurn D t)=DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k) := by
    rw [Classification.ShortCaps.steps,Finset.sum_image (Classification.ShortCaps.path_injOn D i hk.le)]
    simpa only [edgeTurn,point,Classification.ShortCaps.path_step] using Classification.ThreeEdge.turn_sum D P.toChain hU (by omega)
  have src:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.physical D P.toChain root pf sf hU h1 h8
  have telescope : (cross (point D i 0) (point D i k)+2*Classification.ThreeEdge.cutArea (point D i 0)
      (D.center P.p) (D.center P.s) (point D i k))/(2*upperRadius^2)=
      norm D (O D i) P.p+norm D P.p P.s+norm D P.s (O D (path D i k)) := by
    dsimp [norm,Classification.ThreeEdge.cutArea,point]
    rw [show O D i=D.boundary.owner (path D i 0) from rfl,show O D (path D i k)=D.boundary.owner (path D i k) from rfl]
    ring
  dsimp only at src
  rw [telescope] at src
  change (∑ t∈Classification.ShortCaps.steps D i k,ownerCharge D t)+(∑ f∈insert root (Classification.ThreeEdge.capFaces D P),area f upperRadius)≤_
  rw [Finset.sum_insert outside]
  simp only [ownerCharge,Finset.sum_sub_distrib,←Finset.mul_sum,turns]
  dsimp only [capLot]
  linarith only [src,flow]

def singleLot (i : Fin D.B) (f : D.Face) : Lot D:=⟨{i},{f},maximumArea+3/20⟩
theorem single_paid (i : Fin D.B) (f : D.Face) (hU : D.rho<upperRadius) (hf : f∈layer D (Q D) 1)
    (a : O D i∈f.val) (b : O D (N D i)∈f.val) : Paid D (singleLot D i f) := by
  have pay:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCollar.ordinary D i hU f hf a b
  change (∑ t∈({i}:Finset _),ownerCharge D t)+(∑ t∈({f}:Finset _),area t upperRadius)≤_
  simp only [Finset.sum_singleton]
  change 41/5*Classification.OwnerTriangle.g D i-wedge D i+area f upperRadius≤maximumArea+3/20
  change 41/5*Classification.OwnerTriangle.g D i-3/20≤wedge D i+maximumArea-area f upperRadius at pay
  linarith only [pay]

def earLot (i : Fin D.B) : Lot D:=⟨{i,N D i},{face D i},597/500⟩
theorem ear_paid {i : Fin D.B} {f : D.Face} (hU : D.rho<upperRadius) (h : Ear D f i) : Paid D (earLot D i) := by
  have e:=ear_identity D h
  have scale : 0<2*upperRadius^2:=by norm_num [upperRadius,upperRadiusQ]
  have eq : area (face D i) upperRadius=wedge D i+wedge D (N D i)-norm D (O D i) (O D (N D (N D i))) := by
    apply mul_right_cancel₀ scale.ne'
    dsimp [wedge,norm]
    rw [mul_comm (area _ _) _,sub_mul,add_mul,
      div_mul_cancel₀ _ scale.ne',div_mul_cancel₀ _ scale.ne',div_mul_cancel₀ _ scale.ne']
    exact e
  have pay:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCollar.ear D i hU f h.endpoints.1 h.endpoints.2
  change 41/5*(edgeTurn D i+edgeTurn D (N D i))-597/500≤norm D (O D i) (O D (N D (N D i))) at pay
  have ne : i≠N D i:=fun h=>(boundary_labels D i).2.2 (congrArg (O D) h)
  change (∑ t∈({i,N D i}:Finset _),ownerCharge D t)+(∑ f∈({face D i}:Finset _),area f upperRadius)≤597/500
  rw [Finset.sum_pair ne,Finset.sum_singleton,eq]
  unfold ownerCharge
  linarith only [pay]

/-- Every selected physical face and each owner step is summed once. -/
theorem partition {ι : Type*} [Fintype ι] (S : ι→Lot D) (hU : D.rho<upperRadius)
    (each : ∀ j,Paid D (S j))
    (stepsDisjoint : ∀ i j, i≠j → Disjoint (S i).steps (S j).steps)
    (cover : Finset.univ.biUnion (fun j=>(S j).steps)=Finset.univ)
    (facesDisjoint : ∀ i j,i≠j → Disjoint (S i).faces (S j).faces) :
    let rem := Finset.univ\Finset.univ.biUnion (fun j=>(S j).faces)
    41/5*(2*Real.pi) ≤ (∑ j,(S j).fee)+rem.card*maximumArea := by
  let use:=Finset.univ.biUnion (fun j=>(S j).faces)
  let rem:=Finset.univ\use
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>each j)
  change (∑ j,((∑ v∈(S j).steps,ownerCharge D v)+(∑ f∈(S j).faces,area f upperRadius)))≤_ at paid
  rw [Finset.sum_add_distrib,←Finset.sum_biUnion (fun i _ j _ ne=>stepsDisjoint i j ne),cover,
    ←Finset.sum_biUnion (fun i _ j _ ne=>facesDisjoint i j ne)] at paid
  have rest:=Finset.sum_le_sum (s:=rem) (fun f _=>unused D hU f)
  simp only [Finset.sum_const,nsmul_eq_mul] at rest
  have sum:=Finset.sum_sdiff (Finset.subset_univ use) (f:=fun f=>area f upperRadius)
  change (∑ f∈rem,area f upperRadius)+(∑ f∈use,area f upperRadius)=(∑ f : D.Face,area f upperRadius) at sum
  change (∑ i,ownerCharge D i)+(∑ f∈use,area f upperRadius)≤_ at paid
  change _≤_+(rem.card:ℝ)*maximumArea
  linarith only [total D,paid,sum,rest]

end
end DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger
