module

public import DiskCovering.N30.Lower.B18.K10.Triangle
public import DiskCovering.N30.Lower.B18.K10.Stars.One

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open Stars.B18Actual.TenStarBudget Stars.B18Actual.TenStarGeometry Stars.B18Actual.TenStarCorners B17.FullStars.FullStarRates
open scoped BigOperators

structure Field where
  grade : Site→Nat
  quote : Tile→Nat→Nat→Int

def signed (p : Field) (e : Tile) (x y : Site) :=
  let a:=p.grade x
  let b:=p.grade y
  let q:=p.quote e (min a b) (max a b)
  if a<b then q else if b<a then -q else 0
theorem reverse (p : Field) (e : Tile) (x y : Site) : signed p e x y= -signed p e y x:=by
  dsimp only [signed]
  rw [min_comm (p.grade y) (p.grade x),max_comm (p.grade y) (p.grade x)]
  rcases lt_trichotomy (p.grade x) (p.grade y) with h|h|h
  · simp [h,not_lt_of_gt h]
  · simp [h]
  · simp [h,not_lt_of_gt h]

def pair (p : Field) (t : Tile) (x : Site) (s : Tile) (y : Site) :=
  if t.erase x=s.erase y then signed p (t.erase x) x y else 0
def mark (p : Field) (F : Finset Tile) (t : Tile) (x : Site) := ∑s∈F,∑y∈s,pair p t x s y
def order (t : Tile) (i : Fin 3) :=
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.decode Planar.Mesh.B18Actual.RawMesh.zero ((Planar.Mesh.B18Actual.RawMesh.label t).getD i.val 0)
def shaped (t : Tile) := let x:=order t 0;let y:=order t 1;let z:=order t 2
  decide (x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z})
def recipe (r : Rate) (q : Interior→Stars.B18Actual.TenStarBudget.Price) (p : Field) (F : Finset Tile) (t : Tile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights:=
  ⟨mass q t,fun i=>angle (order t i) q r.flux,fun i=>Stars.B18Actual.TenStarLocal.squareFee r F q t (order t i)+mark p F t (order t i)⟩
def cap (r : Rate) (q : Interior→Stars.B18Actual.TenStarBudget.Price) (p : Field) (F : Finset Tile) :=
  ∑t∈F,DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (recipe r q p F t)

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole

def tax (p : Field) (F : Finset Tile) (t : Tile) :=
  ∑x∈t,((mark p F t x:ℝ)/100000)*bond M T hb (t.erase x)

theorem canceled (p : Field) (F : Finset Tile) : (∑t∈F,tax M T hb p F t)=0:=by
  let part:=fun t x s y=>((pair p t x s y:ℝ)/100000)*bond M T hb (t.erase x)
  let changeSide:=fun (t s : Tile)=>∑x∈t,∑y∈s,part t x s y
  have anti (t s : Tile) (x y : Site) : part t x s y = -part s y t x:=by
    by_cases h:t.erase x=s.erase y
    · simp only [part,pair,h,↓reduceIte]
      rw [reverse p (s.erase y) x y,Int.cast_neg];ring
    · simp [part,pair,h,Ne.symm h]
  have reindex (t : Tile) : tax M T hb p F t=∑s∈F,changeSide t s:=by
    simp only [tax,mark,Int.cast_sum,Finset.sum_div,Finset.sum_mul,changeSide,part]
    rw [Finset.sum_comm]
  simp_rw [reindex]
  apply B17.DeepGeometry.Flux.DeepFluxScalar.exchange
  intro t _ s _
  calc
    changeSide t s=∑y∈s,∑x∈t,part t x s y:=Finset.sum_comm
    _=∑y∈s,∑x∈t,-part s y t x:=Finset.sum_congr rfl (fun y _=>Finset.sum_congr rfl (fun x _=>anti t s x y))
    _= -changeSide s t:=by simp only [changeSide,Finset.sum_neg_distrib]

theorem at_face {S : Finset Tile} (A : Chart M T hb S) (r : Rate) (q : Interior→Stars.B18Actual.TenStarBudget.Price) (p : Field)
    (F : Finset Tile) (t : ↥S) (shape : shaped t.val=true) :
    Stars.B18Actual.TenStarLocal.bill M T hb A r q F t+tax M T hb p F t.val≤(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (recipe r q p F t.val):ℝ):=by
  let x:=order t.val 0;let y:=order t.val 1;let z:=order t.val 2
  have raw : x≠y ∧ x≠z ∧ y≠z ∧ t.val={x,y,z}:=of_decide_eq_true shape
  obtain ⟨xy,xz,yz,src⟩:=raw
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have mem (v : Site) (h : v∈({x,y,z}:Tile)) : I v∈(A.face t).val:=(membership M T hb A t v).mpr (src.symm ▸ h)
  have out:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (recipe r q p F t.val) (A.face t)
    (mem x (by simp)) (mem y (by simp)) (mem z (by simp)) (fun h=>xy (inj h)) (fun h=>xz (inj h)) (fun h=>yz (inj h))
  have ex : t.val.erase x={y,z}:=by rw [src,Finset.erase_insert (by simp [xy,xz])]
  have ey : t.val.erase y={x,z}:=by rw [src,Finset.insert_comm x y,Finset.erase_insert (by simp [xy.symm,yz])]
  have ez : t.val.erase z={x,y}:=by
    rw [src]; ext i; simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨xz, Or.inl rfl⟩
      · exact ⟨yz, Or.inr (Or.inl rfl)⟩
  have add3 (f : Site→ℝ) : (∑v∈t.val,f v)=f x+(f y+f z):=by
    rw [src,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz]
  rw [Stars.B18Actual.TenStarLocal.bill,tax,add3,add3,ex,ey,ez,bond_pair M T hb _ _ yz,bond_pair M T hb _ _ xz,bond_pair M T hb _ _ xy,
    squared_symm M (I y) (I z),squared_symm M (I x) (I y)]
  dsimp only [recipe] at out ⊢
  push_cast at out
  dsimp only [x,y,z] at *
  linarith only [out]

theorem inside (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : Rate) (q : Interior→Stars.B18Actual.TenStarBudget.Price) (p : Field)
    (shape : (retained (region C W)).checkAll shaped=true) :
    (∑f∈layer D (Q D) 3,faceCost M T hb q (r.flux/100000) f)+(∑f∈layer D (Q D) 2,faceCost M T hb q (r.flux/100000) f)≤
      (cap r q p (retained (region C W)):ℝ):=by
  let S:=region C W
  let F:=retained S
  apply Stars.B18Actual.TenStarZero.inside_using M T hb hm C src r q
  intro A
  let lift:=fun t : ↥F=>(⟨t.val,(Finset.mem_filter.mp t.property).1⟩:↥S)
  have each (t : ↥F) : faceCost M T hb q (r.flux/100000) (A.face (lift t))+
      Stars.B18Actual.TenStarInner.tax M T hb r F t.val+tax M T hb p F t.val≤(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (recipe r q p F t.val):ℝ):=by
    rw [←Stars.B18Actual.TenStarInner.face_identity M T hb A r q F (lift t) (Finset.mem_filter.mp t.property).2]
    exact at_face M T hb A r q p F (lift t) ((Finset.checkAll_eq_true _ _).mp shape _ t.property)
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>each t)
  have first : (∑ t : ↥F, Stars.B18Actual.TenStarInner.tax M T hb r F t.val) = 0 :=
    (Finset.sum_coe_sort F (Stars.B18Actual.TenStarInner.tax M T hb r F)).trans (Stars.B18Actual.TenStarInner.neutral M T hb r F)
  have second : (∑ t : ↥F, tax M T hb p F t.val) = 0 :=
    (Finset.sum_coe_sort F (tax M T hb p F)).trans (canceled M T hb p F)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,first,second,add_zero,add_zero,
    Finset.sum_coe_sort F (fun t => (DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (recipe r q p F t) : ℝ))] at sum
  simpa only [cap,Rat.cast_sum,lift] using sum
end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade
