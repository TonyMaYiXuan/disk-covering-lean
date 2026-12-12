module

public import DiskCovering.N30.Lower.B18.K10.Ears.Center

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDeep
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Stars.B18Actual.TenStarBudget Stars.B18Actual.TenStarCorners DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade B17.FullStars.FullStarRates
open scoped BigOperators

def diagonal : Tile := {.inr (.inr false),.inr (.inr true)}
def incidence (t : Tile) := (t.filter fun x=>t.erase x=diagonal).card
def extra (k : Int) (t : Tile) (x : Site) := if t.erase x=diagonal then k else 0
def withEdge (k : Int) (r : Rate) (q : Interior→Price) (p : Field) (F : Finset Tile) (t : Tile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights:=
  let base:=recipe r q p F t
  ⟨base.area,base.angle,fun i=>base.edge i+extra k t (order t i)⟩

def ceiling (k : Int) (r : Rate) (q : Interior→Price) (p : Field) (F : Finset Tile) :=
  ∑t∈F,DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (withEdge k r q p F t)

def quoteWith (C : Finset Tile) (w : Word) (r : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.Tariff) (zs : Finset (Fin 10)) (p : Field) (k : Int) (maxSq : ℚ) :=
  let S:=region C w
  let F:=retained S
  let q:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.fee r zs
  if decide (k≤0 ∧ (∑t∈F,incidence t)=2) && valid S q && S.checkAll (Empty.B18Actual.TenEmptyPay.absent q) && F.checkAll shaped
  then some (ceiling k (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.price r.owner) q p F-(2*k:ℚ)/100000*maxSq-DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.credit q)
  else none

def quote (C : Finset Tile) (w : Word) (r : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.Tariff) (zs : Finset (Fin 10)) (k : Int) (maxSq : ℚ) :=
  quoteWith C w r zs (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.field r zs) k maxSq

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "dSq" => TwoEars.Fan.Zero.sideSq D T.x T.y

def supplement (k : Int) (t : Tile) := ∑x∈t,((extra k t x:ℝ)/100000)*bond M T hb (t.erase x)

theorem supplement_eq (k : Int) (t : Tile) :
    supplement M T hb k t=(incidence t:ℝ)*((k:ℝ)/100000*dSq):=by
  have full : bond M T hb diagonal=dSq:=bond_pair M T hb _ _ (by decide)
  have atVertex (x : Site) : ((extra k t x:ℝ)/100000)*bond M T hb (t.erase x)=
        if t.erase x=diagonal then (k:ℝ)/100000*dSq else 0:=by
    by_cases eq:t.erase x=diagonal <;> simp [extra,eq,full]
  simp only [supplement,atVertex,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,incidence]

theorem at_face {S : Finset Tile} (A : Chart M T hb S) (k : Int) (r : Rate)
    (q : Interior→Price) (p : Field) (F : Finset Tile) (t : ↥S) (shape : shaped t.val=true) :
    Stars.B18Actual.TenStarLocal.bill M T hb A r q F t+DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.tax M T hb p F t.val+supplement M T hb k t.val≤
      (DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (withEdge k r q p F t.val):ℝ):=by
  let x:=order t.val 0;let y:=order t.val 1;let z:=order t.val 2
  obtain ⟨xy,xz,yz,src⟩:(x≠y ∧ x≠z ∧ y≠z ∧ t.val={x,y,z}):=of_decide_eq_true shape
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have mem (v : Site) (on : v∈({x,y,z}:Tile)) : I v∈(A.face t).val:=(membership M T hb A t v).mpr (src.symm ▸ on)
  have price:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (withEdge k r q p F t.val) (A.face t)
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
  rw [Stars.B18Actual.TenStarLocal.bill,DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.tax,supplement,add3,add3,add3,ex,ey,ez,bond_pair M T hb _ _ yz,
    bond_pair M T hb _ _ xz,bond_pair M T hb _ _ xy,squared_symm M (I y) (I z),squared_symm M (I x) (I y)]
  dsimp only [withEdge,recipe] at price ⊢
  push_cast at price
  dsimp only [x,y,z] at *
  linarith only [price]

include hb in
theorem boundWith (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.Tariff) (zs : Finset (Fin 10)) (p : Field) (k : Int) (sq v : ℚ)
    (short : dSq≤(sq:ℝ)) (accepted : quoteWith C W r zs p k sq=some v) :
    DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (r.owner/100000:ℝ)≤(v:ℝ):=by
  let S:=region C W
  let F:=retained S
  let q:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.fee r zs
  let rate:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.price r.owner
  dsimp only [quoteWith] at accepted
  split at accepted
  next approved=>
    obtain ⟨h,hf⟩:=Bool.and_eq_true_iff.mp approved
    obtain ⟨h,ha⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨base,vs⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨sign,twice⟩:=of_decide_eq_true base
    rw [←Option.some.inj accepted]
    apply DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.upper_of_sum M T hb hm C src r zs _ vs ha
    apply Stars.B18Actual.TenStarZero.inside_using M T hb hm C src rate q
    intro A
    let lift:=fun t : ↥F=>(⟨t.val,(Finset.mem_filter.mp t.property).1⟩:↥S)
    have each (t : ↥F) : faceCost M T hb q (rate.flux/100000) (A.face (lift t))+
        Stars.B18Actual.TenStarInner.tax M T hb rate F t.val+DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.tax M T hb p F t.val+supplement M T hb k t.val≤
        (DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (withEdge k rate q p F t.val):ℝ):=by
      rw [←Stars.B18Actual.TenStarInner.face_identity M T hb A rate q F (lift t) (Finset.mem_filter.mp t.property).2]
      exact at_face M T hb A k rate q p F (lift t) ((Finset.checkAll_eq_true _ _).mp hf _ t.property)
    have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>each t)
    have first : (∑t : ↥F,Stars.B18Actual.TenStarInner.tax M T hb rate F t.val)=0:=
      (Finset.sum_coe_sort F (Stars.B18Actual.TenStarInner.tax M T hb rate F)).trans (Stars.B18Actual.TenStarInner.neutral M T hb rate F)
    have second : (∑t : ↥F,DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.tax M T hb p F t.val)=0:=
      (Finset.sum_coe_sort F (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.tax M T hb p F)).trans (DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.canceled M T hb p F)
    have n : (∑i : ↥F,incidence i.val)=2:=
      (Finset.sum_coe_sort F incidence).trans twice
    have changeSides : (∑i : ↥F,supplement M T hb k i.val)=2*((k:ℝ)/100000*dSq):=by
      simp only [supplement_eq,←Finset.sum_mul,←Nat.cast_sum,n,Nat.cast_ofNat]
    simp only [Finset.sum_add_distrib,first,second,changeSides,add_zero] at sum
    have all : (∑i : ↥F,(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (withEdge k rate q p F i.val):ℝ))=(ceiling k rate q p F:ℝ):=by
      rw [Finset.sum_coe_sort F (fun t=>(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (withEdge k rate q p F t):ℝ))]
      simp only [ceiling,Rat.cast_sum]
    rw [all] at sum
    have neg:(k:ℝ)/100000≤0:=div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast sign) (by norm_num)
    have minFee:=mul_le_mul_of_nonpos_left short neg
    push_cast
    linarith only [sum,minFee]
  next=>contradiction

include hb in
theorem bound (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (r : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.Tariff) (zs : Finset (Fin 10)) (k : Int) (sq v : ℚ)
    (short : dSq≤(sq:ℝ)) (accepted : quote C W r zs k sq=some v) :
    DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (r.owner/100000:ℝ)≤(v:ℝ):=
  boundWith M T hb hm C src r zs (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.field r zs) k sq v short accepted

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDeep
