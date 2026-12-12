module

public import DiskCovering.N30.Lower.B18.K10.Joined.Frame
public import DiskCovering.N30.Lower.B17.FullStars.FullStarAccount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring Caps.Quad.B18Actual.QuadLedger
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B17.FullStars B17.FullStars.FullStarLedger
open scoped BigOperators

abbrev Interior := Fin 10 ⊕ Bool
def region (C : Finset (Finset Site)) (W : Word) := C ∪ Caps.B18Actual.CapAnnulus.annulus W
def degree (S : Finset (Finset Site)) (i : Interior) := (S.filter fun t=>Sum.inr i∈t).card
structure Price where
  angle : Int
  polygon : Nat
  square : Nat
  deriving DecidableEq, Inhabited
def active (d : Nat) (p : Price) :=
  decide (p.angle=0 ∧ p.polygon=0 ∧ p.square=0 ∨
    4≤d ∧ d≤13 ∧ p.polygon*B17.FullStars.FullStarPolygon.coefficient (Fin.ofNat 10 (d-4))≤100000*p.square)
def valid (S : Finset (Finset Site)) (fee : Interior→Price) :=
  decide (∀i,active (degree S i) (fee i)=true)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => originalWord M T.P T.ten T.whole

theorem center_inside (i : Interior) : I (.inr i)∈Q D:=by
  rcases i with s|b
  · exact (Finset.mem_filter.mp (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site_mem M T.P T.ten s)).1
  · cases b
    · have h : T.x∈deepSites M.diagram.center:=by rw [T.pair];simp
      exact (Finset.mem_sdiff.mp h).1
    · have h : T.y∈deepSites M.diagram.center:=by rw [T.pair];simp
      exact (Finset.mem_sdiff.mp h).1

theorem all_rows (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    (region C W).image (Finset.image I)=(Finset.univ : Finset M.diagram.Face).image Subtype.val:=by
  rw [actual]
  have pair:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenRaw.original_rows M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge
  change ((Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y ∪ _) ∪ _).image _=_ at pair
  simpa only [region,Caps.B18Actual.CapAnnulus.annulus,Finset.union_assoc] using pair

theorem actual_degree (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (i : Interior) : degree (region C W) i=(neighbors M.diagram.center (I (.inr i))).card:=by
  let S:=region C W
  let n:=I (Sum.inr i)
  have same:=all_rows M T hb hm C actual
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have identity : (S.filter (fun f=>Sum.inr i∈f)).image (Finset.image I)=(B16.StarFaceGeometry.star M.diagram.center n).image Subtype.val:=by
    ext t
    constructor
    · rintro h
      obtain ⟨f,mem,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨inside,atI⟩:=Finset.mem_filter.mp mem
      have q:=Finset.mem_image_of_mem (Finset.image I) inside
      rw [same] at q
      obtain ⟨f',_,eq⟩:=Finset.mem_image.mp q
      exact Finset.mem_image.mpr ⟨f',(mem_star _ _).mpr (eq.symm ▸ Finset.mem_image_of_mem I atI),eq⟩
    · rintro h
      obtain ⟨f,atI,rfl⟩:=Finset.mem_image.mp h
      have q:=Finset.mem_image_of_mem Subtype.val (Finset.mem_univ f)
      rw [←same] at q
      obtain ⟨u,used,eq⟩:=Finset.mem_image.mp q
      have interior:=(mem_star _ _).mp atI
      rw [←eq] at interior
      obtain ⟨j,jMem,jEq⟩:=Finset.mem_image.mp interior
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨used,inj jEq ▸ jMem⟩,eq⟩
  have card:=congrArg Finset.card identity
  rw [Finset.card_image_of_injective _ (Finset.image_injective inj),Finset.card_image_of_injective _ Subtype.val_injective,
    star_card M.diagram.normalizedCover (mem_interiorSites.mp (center_inside M T hb i))] at card
  exact card

def faceCost (rates : Interior→Price) (flux : ℝ) (f : M.diagram.Face) :=
  area f upperRadius+B17.FullStars.FullStarAccount.turn M flux f+
    ∑i,B17.FullStars.FullStarLedger.line D (I (.inr i)) ((rates i).angle/100000) ((rates i).polygon/100000) ((rates i).square/100000) f

def lineCost (rates : Interior→Price) (f : M.diagram.Face) := ∑i,B17.FullStars.FullStarLedger.line D (I (.inr i))
  ((rates i).angle/100000) ((rates i).polygon/100000) ((rates i).square/100000) f

theorem star_floor (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (rates : Interior→Price) (verified : valid (region C W) rates=true) :
    (∑i : Interior,((rates i).angle:ℝ)/100000)*(2*Real.pi)≤∑f:M.diagram.Face,lineCost M T hb rates f:=by
  let line:=fun i f=>B17.FullStars.FullStarLedger.line D (I (.inr i)) ((rates i).angle/100000) ((rates i).polygon/100000)
    ((rates i).square/100000) f
  have star (i : Interior) : ((rates i).angle:ℝ)/100000*(2*Real.pi)≤∑f : M.diagram.Face,line i f:=by
    let d:=degree (region C W) i
    let key:=Fin.ofNat 10 (d-4)
    have condition:=of_decide_eq_true ((of_decide_eq_true verified) i)
    rcases condition with ⟨a,u,b⟩|⟨lo,hi,fee⟩
    · simp [line,B17.FullStars.FullStarLedger.line,a,u,b]
    · have k : B17.FullStars.FullStarPolygon.degree key=d:=by
        dsimp [B17.FullStars.FullStarPolygon.degree,key,Fin.ofNat]
        rw [Nat.mod_eq_of_lt (by omega : d-4<10)];omega
      have trueDegree:=(actual_degree M T hb hm C actual i).symm.trans k.symm
      apply B17.FullStars.FullStarLedger.whole D (I (.inr i)) (center_inside M T hb i) key trueDegree _ _ _ (by positivity)
      have side : ((rates i).polygon:ℝ)* (B17.FullStars.FullStarPolygon.coefficient key:ℝ)≤100000*((rates i).square:ℝ):=by exact_mod_cast fee
      nlinarith only [side]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>star i)
  rw [←Finset.sum_mul,Finset.sum_comm] at all
  exact all

theorem budget (hm : M.diagram.m=30) (C : Finset (Finset Site)) (actual : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (rates : Interior→Price) (verified : valid (region C W) rates=true) (flux τ : ℝ) :
    (flux+τ+(∑i,((rates i).angle:ℝ)/100000))*(2*Real.pi) ≤
      (∑f : M.diagram.Face,faceCost M T hb rates flux f)+∑i,B17.FullStars.FullStarAccount.edgeCost M τ i:=by
  have all:=star_floor M T hb hm C actual rates verified
  unfold lineCost at all
  simp only [faceCost,B17.FullStars.FullStarAccount.edgeCost,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    B17.FullStars.FullStarAccount.turns M T.P T.whole,full_turns,Caps.Quad.B18Actual.QuadLedger.flux]
  linarith only [all,add_mul (flux+τ) (∑i:Interior,((rates i).angle:ℝ)/100000) (2*Real.pi),add_mul flux τ (2*Real.pi)]

end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
