module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.ShellCut

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.Classification.ShortSeparator (path point)
open DiskCovering.N30.Lower.Classification.ShortCaps hiding capChain capFaces coefficients cap_edge outsideFaces outside_flux remaining_turn
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- The boundary-edge face is selected on exactly the chosen arc of the physical
owner polygon, for either orientation of the same three cut rods. -/
theorem boundary_face_side {a : Fin D.B} {k : ℕ} (P : Cut D a (path D a k)) (hk : k≤D.B)
    (j : Fin D.B) : face D j∈capFaces D P ↔ j∈steps D a k := by
  let e:=outerRod D j
  let f:=face D j
  have lab:=boundary_labels D j
  have unique : (Finset.univ.filter (fun g : D.Face=>touch g e))={f}:=by
    ext g
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hg
      apply DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique D.normalizedCover lab.2.2
        (D.boundary.switch_unit j) (D.boundary.switch_cells j).1 (D.boundary.switch_cells j).2
      · exact hg (by simp [e,outerRod,edgeOfAdjacent])
      · exact hg (by simp [e,outerRod,edgeOfAdjacent])
      · exact lab.1
      · exact lab.2.1
    · rintro rfl
      exact Finset.insert_subset_iff.mpr ⟨lab.1,Finset.singleton_subset_iff.mpr lab.2.1⟩
  have coef:=cap_edge D P e
  rw [edgeCoefficient_eq_filter,unique,Finset.sum_singleton,cap_outer_value D hk P j] at coef
  change f∈capFaces D P ↔ j∈steps D a k
  simp only [capFaces,Finset.mem_filter,Finset.mem_univ,true_and,coef]
  split_ifs <;> simp_all

theorem outside_edge_face {a : Fin D.B} {k : ℕ} (P : Cut D a (path D a k)) (hk : k≤D.B)
    {j : Fin D.B} (notIn : j∉steps D a k) : face D j∈outsideFaces D P :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h=>notIn ((boundary_face_side D P hk j).mp h)⟩

/-- Retain the common endpoints of every remaining outer edge when pricing its
own original incident face. The third label may itself be an owner. -/
theorem switch_payment (t : B17Profile.Switch.SeventeenProfile.Tariff) (half : t.angle=0) (pos : 0<t.m) {h : ℕ}
    (ok : B17Profile.Switch.SeventeenProfile.check (t:=t) h true ⟨0,2048,0,2048⟩=true) (hU : D.rho<upperRadius) (j : Fin D.B) :
    (2*upperRadius^2*(t.m:ℝ))*edgeTurn D j ≤ edgeCross D j-faceFlux D (face D j)+2*upperRadius^2*(t.b:ℝ) := by
  let f:=face D j
  obtain ⟨z,hz,ha,hb,ab,bz,az,_⟩:=directed_edge_owners D.normalizedCover f (directed D j)
  have one : (f.val∩{z}).card=1:=by rw [Finset.inter_singleton_of_mem hz,Finset.card_singleton]
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have cf:=one_face D 0 U hU.le (Q:={z}) (f:=f) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,one⟩)
  rw [zero_mul,add_zero,chord_of_pair D one ab ha hb (by simpa using az) (by simpa using bz) upperRadius] at cf
  have price:=B17Profile.Switch.SeventeenProfile.affine_of_check t (by rw [half]) pos ok (B17Profile.Switch.SeventeenProfile.physical D j hU).some
  rw [half,Rat.cast_zero] at price
  change area f upperRadius≤chordCapacity 0 (B17Profile.Switch.SeventeenProfile.chord D j) at cf
  change (t.m:ℝ)*edgeTurn D j-(t.b:ℝ)≤edgeCross D j/(2*upperRadius^2)-chordCapacity 0 (B17Profile.Switch.SeventeenProfile.chord D j) at price
  have sum : (t.m:ℝ)*edgeTurn D j-(t.b:ℝ)+area f upperRadius≤edgeCross D j/(2*upperRadius^2):=by linarith only [price,cf]
  have paid:=(le_div_iff₀ (by positivity : 0<2*upperRadius^2)).mp sum
  have physical : faceFlux D f=(2*upperRadius^2)*area f upperRadius:=by
    rw [show faceFlux D f=_ from DiskCovering.N30.Lower.Classification.OwnerAreaBudget.face_flux_eq D f]
    unfold area
    field_simp [(DiskCovering.N30.Lower.Classification.OwnerAreaBudget.positive_radius D).ne',U.ne']
  change _≤edgeCross D j-faceFlux D f+_
  rw [physical]
  linarith only [paid]

/-- Subtract every distinct actual boundary face on the residual arc once. The
remaining original triangles are the only ones assigned the full area cap. -/
theorem outside_boundary_budget {a : Fin D.B} {k l : ℕ} (P : Cut D a (path D a k))
    (ht : k+l=D.B) (hpos : 0<k) (hk : k<D.B) (hshort : k≤9) (inj : Function.Injective (face D))
    (hU : D.rho<upperRadius) (m q : ℝ)
    (pay : ∀ j,m*edgeTurn D j≤edgeCross D j-faceFlux D (face D j)+q) :
    m*(2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D a 0) (point D a k))+
      cross (point D a 0) (D.center P.p)+cross (D.center P.p) (D.center P.s)+cross (D.center P.s) (point D a k) ≤
      (l:ℝ)*q+(((outsideFaces D P).card-l:ℕ):ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) := by
  let ix:=fun j : Fin l=>path D a (k+j.val)
  let F:=fun j : Fin l=>face D (ix j)
  let A:=Finset.univ.image F
  let V:=outsideFaces D P
  have off (j : Fin l) : ix j∉steps D a k:=by
    intro mem; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp mem
    have v0:=Finset.mem_range.mp hv
    have j0:=j.isLt
    have same:=path_injOn D a (k:=D.B) le_rfl (Finset.mem_range.mpr (by omega : v<D.B))
      (Finset.mem_range.mpr (by omega : k+j.val<D.B)) eq
    omega
  have injection : Function.Injective F:=by
    intro i j eq
    have iv:=i.isLt
    have jv:=j.isLt
    have same:=path_injOn D a (k:=D.B) le_rfl (Finset.mem_range.mpr (by omega : k+i.val<D.B))
      (Finset.mem_range.mpr (by omega : k+j.val<D.B)) (inj eq)
    exact Fin.ext (by omega)
  have sub : A⊆V:=by
    intro f hf; obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf
    exact outside_edge_face D P hk.le (off j)
  have count : (V\A).card=V.card-l:=by
    rw [Finset.card_sdiff_of_subset sub,show A.card=l from by
      dsimp only [A]; rw [Finset.card_image_of_injective _ injection,Finset.card_univ,Fintype.card_fin]]
  have turn : (∑ j,edgeTurn D (ix j))=arcTurn D a k l:=by
    dsimp only [ix]; rw [Fin.sum_univ_eq_sum_range (fun j=>edgeTurn D (path D a (k+j))) l]
    simp only [arcTurn,edgeTurn,point,path_step]
  have area : (∑ j,edgeCross D (ix j))=arcCross D a k l:=by
    dsimp only [ix]; rw [Fin.sum_univ_eq_sum_range (fun j=>edgeCross D (path D a (k+j))) l]
    simp only [arcCross,edgeCross,point,path_step]
  have outer:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>pay (ix j))
  rw [←Finset.mul_sum,turn,remaining_turn D ht hshort P.toChain hU,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,area] at outer
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at outer
  have flow:=outside_flux D ht hpos hk P
  have partition:=Finset.sum_sdiff sub (f:=faceFlux D)
  change (∑f∈V\A,faceFlux D f)+(∑f∈Finset.univ.image F,faceFlux D f)=∑f∈V,faceFlux D f at partition
  rw [Finset.sum_image injection.injOn] at partition
  have bound:=Finset.sum_le_sum (s:=V\A) (fun f _=>DiskCovering.N30.Lower.Classification.ShortCaps.face_charge_le D hU f)
  change (∑ f∈V\A,faceFlux D f)≤_ at bound
  simp only [Finset.sum_const,nsmul_eq_mul,count] at bound
  linarith only [outer,flow,partition,bound]

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
