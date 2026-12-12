module

public import DiskCovering.N30.Lower.B18.K10.Separator.Scan

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOrientation
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.ShortCaps
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorSides DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
open scoped BigOperators

def coherent (F : Finset Tri) :=
  F.checkAll (fun t=>F.checkAll (fun u=>(boundary t).checkAll (fun e=>decide (e∈boundary u → t=u))))
def whole (S : Finset (Finset Site)) (F : Finset Tri):=
  decide (F.image labels=S ∧ boundaryEdges F boundary=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.arc 0 18) &&
  F.checkAll (fun t=>proper t && F.checkAll (fun u=>decide (labels t=labels u → t=u))) && coherent F

/-- A proposed global orientation is also generated solely from the current original rows. -/
def mesh (S : Finset (Finset Site)) :=
  let v:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood.joins S
  match DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood.neighbors v (own 0) (own 1) with
  | z::_=>DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood.grow v ∅ 160 [DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorFlood.around (own 0) (own 1) z] ∅
  | []=>∅

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "J" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt M T.P
variable (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
local notation "S" => region C W
local notation "A" => faceAt M T hb hm C actual
local notation "v" => value M T hb

private theorem perimeter : (∑e∈DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.arc 0 18,v e)=∑f:M.diagram.Face,M.diagram.rho^2*area f M.diagram.rho:=by
  have trace:=DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.sum M T hb 0 0 18 le_rfl
  have cap:steps D (J 0) M.diagram.B=Finset.univ:=Finset.eq_univ_of_card _
    (by rw [steps_card D _ le_rfl,Fintype.card_fin])
  have close:=arc_cross_sum D (i:=J 0) (k:=M.diagram.B) le_rfl
  rw [cap] at close
  change (∑e∈DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorArcs.arc 0 18,v e)=arcCross D (J 0) 0 18/2 at trace
  rw [trace,←hb,←close,←Classification.ShortCaps.full_flux,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro f _
  change (∑e∈DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.positiveTriangle f),
    cross (M.diagram.center e.1) (M.diagram.center e.2))/2=_
  rw [Classification.OwnerAreaBudget.face_flux_eq];ring

/-- Global equality fixes the orientation of every original triangle. The
source contains all true faces exactly once. Each signed area is bounded by its
unsigned area, and their matching boundary integrals leave zero total slack. -/
theorem face (F : Finset Tri) (valid : whole S F=true) (t : Tri) (on : t∈F) :
    (∑e∈boundary t,v e)=M.diagram.rho^2*area (A t) M.diagram.rho:=by
  simp only [whole,coherent,Bool.and_eq_true,decide_eq_true_eq,Finset.checkAll_eq_true] at valid
  obtain ⟨⟨⟨full,bd⟩,genuine⟩,unique⟩:=valid
  have present {u:Tri} (hu:u∈F):labels u∈S:=full ▸ Finset.mem_image_of_mem labels hu
  have named {u:Tri} (hu:u∈F):(A u).val=(labels u).image I:=faceAt_eq M T hb hm C actual u (present hu)
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have separate:Set.InjOn A F:=by
    intro u hu w hw eq
    apply (genuine u hu).2 w hw
    apply Finset.image_injective inj
    rw [←named hu,←named hw,eq]
  have image:F.image A=Finset.univ:=by
    apply Finset.eq_univ_of_forall
    intro f
    have src: f.val∈(region C (originalWord M T.P T.ten T.whole)).image (Finset.image I):=by
      rw [all_rows M T hb hm C actual];exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
    obtain ⟨row,member,id⟩:=Finset.mem_image.mp src
    rw [←full] at member
    obtain ⟨u,used,matched⟩:=Finset.mem_image.mp member
    exact Finset.mem_image.mpr ⟨u,used,Subtype.ext ((named used).trans ((congrArg (Finset.image I) matched).trans id))⟩
  have expenses:(∑u∈F,M.diagram.rho^2*area (A u) M.diagram.rho)=∑f:M.diagram.Face,M.diagram.rho^2*area f M.diagram.rho:=by
    rw [←image,Finset.sum_image separate]
  have flow:=sum_faces_eq_boundary F boundary v unique (fun e _=>by dsimp only [value,cross,Prod.swap];ring)
  rw [bd,perimeter M T hb] at flow
  let slack:=fun u:Tri=>M.diagram.rho^2*area (A u) M.diagram.rho-∑e∈boundary u,v e
  have free (u:Tri) (hu:u∈F):0≤slack u:=sub_nonneg.mpr (face_area M T hb hm C actual u (genuine u hu).1 (present hu))
  have count:(∑u∈F,slack u)=0:=by simp only [slack,Finset.sum_sub_distrib,expenses,flow,sub_self]
  have one:=Finset.single_le_sum free on
  rw [count] at one
  exact (sub_eq_zero.mp (le_antisymm one (free t on))).symm

theorem patch (F E : Finset Tri) (valid : whole S F=true) (sub:E⊆F) :
    (∑e∈boundaryEdges E boundary,v e)=upperRadius^2*∑t∈E,area (A t) upperRadius:=by
  have cert:=valid
  simp only [whole,coherent,Bool.and_eq_true,decide_eq_true_eq,Finset.checkAll_eq_true] at cert
  have localUnique:=fun f (hf:f∈E) g (hg:g∈E) e he=>cert.2 f (sub hf) g (sub hg) e he
  have flow:=sum_faces_eq_boundary E boundary v localUnique (fun e _=>by dsimp only [value,cross,Prod.swap];ring)
  rw [←flow,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [face M T hb hm C actual F valid t (sub ht)]
  unfold area
  have a:=Classification.OwnerAreaBudget.positive_radius D
  have b:0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  field_simp [a.ne',b.ne']

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorOrientation
