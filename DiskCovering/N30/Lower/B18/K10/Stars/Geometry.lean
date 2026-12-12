module

public import DiskCovering.N30.Lower.B18.K10.Stars.Owners

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open Classification.ShortCaps DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Quad.B18Actual.QuadLedger DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open B17.FullStars.FullStarRates
open scoped BigOperators

abbrev Tile := Finset Site
def inside : Site→Bool | .inl _=>false | .inr _=>true
def deep : Site→Bool | .inr (.inr _)=>true | _=>false
def rank (t : Tile) := (t.filter (fun v => inside v = true)).card
def kind (t : Tile) := if rank t=3 then (t.filter (fun v => deep v = true)).card else 4
def retained (S : Finset Tile) := S.filter (fun t=>2≤rank t)
def sideFee (r : Rate) (a b : Nat) : Int :=
  let key:=match min a b,max a b with
    | 0,1=>0 | 0,4=>1 | 1,4=>2 | 1,2=>3 | 2,3=>4 | _,_=>5
  let u:=r.transfer.getD key 0
  if a<b then u else if b<a then -u else 0
theorem sideFee_swap (r : Rate) (a b : Nat) : sideFee r a b = -sideFee r b a:=by
  unfold sideFee
  rw [min_comm b a,max_comm b a]
  rcases lt_trichotomy a b with h|h|h
  · simp [h,not_lt_of_gt h]
  · subst b;simp
  · simp [h,not_lt_of_gt h]
def pairFee (r : Rate) (t : Tile) (v : Site) (s : Tile) (u : Site) : Int :=
  if t.erase v=s.erase u then sideFee r (kind t) (kind s) else 0
def transfer (r : Rate) (F : Finset Tile) (t : Tile) (v : Site) :=
  ∑s∈F,∑u∈s,pairFee r t v s u
def named (v : Site) (r : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) : DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price :=
  match v with | .inl _=>default | .inr i=>r i
def angle (v : Site) (r : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (flux : Int) :=
  match v with | .inl _=> -flux | .inr i=>(r i).angle
def mass (r : Interior→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price) (t : Tile) : Int :=
  100000-∑v∈t,((named v r).polygon:Int)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => originalWord M T.P T.ten T.whole

structure Chart (S : Finset Tile) where
  face : ↥S≃M.diagram.Face
  source : ∀t,(face t).val=t.val.image I

theorem original (hm : M.diagram.m=30) (C : Finset Tile) (idC : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    Nonempty (Chart M T hb (region C W)):=by
  let S:=region C W
  let g:=fun t : ↥S=>t.val.image I
  let h:=all_rows M T hb hm C idC
  have eq : Finset.univ.image g=(Finset.univ : Finset M.diagram.Face).image Subtype.val:=by
    rw [←h]
    ext f
    constructor
    · rintro hf
      obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hf
      exact Finset.mem_image_of_mem _ t.property
    · rintro hf
      obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hf
      exact Finset.mem_image_of_mem g (Finset.mem_univ ⟨t,ht⟩)
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  obtain ⟨e,real⟩:=Joined.B18Actual.TenJoined.transport Finset.univ g Subtype.val ((Finset.image_injective inj).comp Subtype.val_injective)
    Subtype.val_injective eq
  let clear : ↥(Finset.univ : Finset M.diagram.Face)≃M.diagram.Face:=⟨Subtype.val,fun f=>⟨f,Finset.mem_univ _⟩,fun _=>rfl,fun _=>rfl⟩
  exact ⟨⟨e.trans clear,real⟩⟩

theorem membership {S : Finset Tile} (A : Chart M T hb S) (t : ↥S) (v : Site) :
    I v∈(A.face t).val ↔ v∈t.val:=by
  rw [A.source,Finset.mem_image]
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  exact ⟨fun ⟨u,mem,eq⟩=>inj eq ▸ mem,fun h=>⟨v,h,rfl⟩⟩

theorem interior (v : Site) : I v∈Q D ↔ inside v=true:=by
  rcases v with a|j
  · have outside : I (.inl a)∉Q D:=fun h=>(mem_interiorSites.mp h) (M.diagram.boundary.owner_boundary _)
    simp [inside,outside]
  · simp [inside,center_inside M T hb j]

theorem actual_rank {S : Finset Tile} (A : Chart M T hb S) (t : ↥S) :
    ((A.face t).val∩Q D).card=rank t.val:=by
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have e : (A.face t).val∩Q D=(t.val.filter (fun v => inside v = true)).image I:=by
    rw [A.source]
    ext p
    constructor
    · intro h
      obtain ⟨mem,owned⟩:=Finset.mem_inter.mp h
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp mem
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv,(interior M T hb v).mp owned⟩)
    · intro h
      obtain ⟨v,m,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp m).1,
        (interior M T hb v).mpr (Finset.mem_filter.mp m).2⟩
  rw [e,Finset.card_image_of_injective _ inj]
  rfl
end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarGeometry
