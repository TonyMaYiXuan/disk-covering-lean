module

public import DiskCovering.N30.Lower.B18.K10.Bare.Fees
public import DiskCovering.N30.Lower.B18.K10.Four.Geometry
meta import DiskCovering.N30.Lower.B18.K10.Bare.Fees
meta import DiskCovering.N30.Lower.B18.K10.Four.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareBill
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Four.B18Actual.TenFourPlan
open scoped BigOperators

def code (s : Fin 10) : Site→Nat
  | .inl _=>12
  | .inr (.inl i)=>(i-s).val
  | .inr (.inr false)=>10
  | .inr (.inr true)=>11
def phi (a : Nat) : Fin 2→Int:=if a=3 then DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.phi3 else DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.phi4
def angle (a : Nat) : Site→Int
  | .inl _=> -50000
  | .inr (.inl _)=>0
  | .inr (.inr false)=>phi a 0
  | .inr (.inr true)=>phi a 1
def give (a : Nat) (s : Fin 10) (F : Finset Tile) (t : Tile) (x : Site) : Int:=
  let e:=t.erase x
  let c:=code s
  if !((F.erase t).checkAny (fun u=>u.checkAny (fun y=>decide (u.erase y=e ∧ c x<c y)))) then 0 else
    match (e.image c).sort (·≤·) with
    | [v,w]=>((if a=3 then DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.transfer3 else DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.transfer4).lookup (min v w,max v w)).getD 0
    | _=>0
def recipe (a : Nat) (s : Fin 10) (F : Finset Tile) (t : Tile) : DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.Weights:=
  let v:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t
  ⟨100000,fun i=>angle a (v i),fun i=>edgeTotal F (give a s F) t (v i)⟩
def maxCost (a : Nat) (s : Fin 10) (F : Finset Tile) :=∑t∈F,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.price (recipe a s F t)
def credit (a : Nat) : ℚ:=if a=3 then 0.591 else 1.080
def test (a : Nat) (s : Fin 10) :=
  let F:=Pairs.B18Actual.TenPairPlan.whole (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare s (a+1)))
  decide (F.card=22) && F.checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped &&
    decide (maxCost a s F < Stars.B18Actual.TenStarZero.floor 809000+Stars.B18Actual.TenStarZero.floor (phi a 0)+Stars.B18Actual.TenStarZero.floor (phi a 1)-18*1.5968+credit a)
set_option maxRecDepth 200000 in
theorem tests (s : Fin 10) : test 3 s=true ∧ test 4 s=true:=by revert s; native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
def fee (a : Nat) :=Pairs.B18Actual.TenPairExit.feeAt M T ((phi a 0:ℝ)/100000) ((phi a 1:ℝ)/100000)

theorem named (a : Nat) (v : Site) : fee M T a (J v)=(angle a v:ℝ)/100000:=by
  have xl:=Four.B18Actual.TenFourGeometry.deep_label M T hb v
  have hi: J v=T.y ↔ v=high:=by
    let I:=interpret M T.P T.ten hb T.x T.y
    have e:I high=T.y:=rfl
    have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
    change I (Pairs.B18Actual.TenPairChart.rename _ v)=T.y ↔ v=high
    rw [←e,inj.eq_iff]
    rcases v with j|i
    · simp [Pairs.B18Actual.TenPairChart.rename,high,own]
    · rfl
  have hout : J v ∈ Finset.univ \ Q M.diagram ↔ owner v = true := Four.B18Actual.TenFourGeometry.outside M T hb v
  dsimp only [fee, Pairs.B18Actual.TenPairExit.feeAt]
  by_cases ho : owner v = true
  · have hm : J v ∈ Finset.univ \ Q M.diagram := hout.mpr ho
    by_cases hx : v = low <;> by_cases hy : v = high
    · rw [hx] at hy; cases hy
    · simp [hx, low, owner, inside] at ho
    · simp [hy, high, owner, inside] at ho
    · rw [ite_eq_right (xl.not.mpr hx), ite_eq_right (hi.not.mpr hy), ite_eq_left hm]
      rcases v with j|i
      · norm_num [angle]
      · rcases i with s|d
        · simp [owner, inside] at ho
        · cases d <;> simp [owner, inside] at ho
  · have hm : J v ∉ Finset.univ \ Q M.diagram := fun p => ho (hout.mp p)
    rw [ite_eq_right hm]
    by_cases hx : v = low <;> by_cases hy : v = high
    · rw [hx] at hy; cases hy
    · rw [ite_eq_left (xl.mpr hx), ite_eq_right (hi.not.mpr hy), hx]; norm_num [angle, low]
    · rw [ite_eq_right (xl.not.mpr hx), ite_eq_left (hi.mpr hy), hy]; norm_num [angle, high]
    · rw [ite_eq_right (xl.not.mpr hx), ite_eq_right (hi.not.mpr hy)]
      rcases v with j|i
      · simp [owner, inside] at ho
      · rcases i with s|d
        · norm_num [angle]
        · cases d <;> simp [low, high] at hx hy ⊢

theorem face (a : Nat) (s : Fin 10) (F : Finset Tile) (t : Tile) (f : M.diagram.Face)
    (matchFace : f.val=t.image J) (shape : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped t=true) :
    Pairs.B18Actual.TenPairGeometry.cost D (fee M T a) f+Four.B18Actual.TenFourGeometry.taxes M T hb F (give a s F) t≤
      (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.price (recipe a s F t):ℝ):=by
  let x:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 0;let y:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 1;let z:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 2
  obtain ⟨xy,xz,yz,src⟩:(x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z}):=of_decide_eq_true shape
  have phys:f.val={J x,J y,J z}:=by simpa only [src,Finset.image_insert,Finset.image_singleton] using matchFace
  obtain ⟨XY,XZ,YZ⟩:=Pairs.B18Actual.TenPairSum.distinct3 D f phys
  have ex : t.erase x={y,z}:=by rw [src,Finset.erase_insert (by simp [xy,xz])]
  have ey : t.erase y={x,z}:=by rw [src,Finset.insert_comm x y,Finset.erase_insert (by simp [xy.symm,yz])]
  have ez : t.erase z={x,y}:=by
    rw [src]; ext i; simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨xz, Or.inl rfl⟩
      · exact ⟨yz, Or.inr (Or.inl rfl)⟩
  have bound:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (recipe a s F t) f
    (x:=J x) (y:=J y) (z:=J z) (by simp [phys]) (by simp [phys]) (by simp [phys]) XY XZ YZ
  have hi:(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare (recipe a s F t):ℝ)≤(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.price (recipe a s F t):ℝ):=
    by exact_mod_cast DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.sound (recipe a s F t)
  have add3 (g : Site→ℝ) : (∑u∈t,g u)=g x+g y+g z:=by
    rw [src,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz];ring
  rw [Pairs.B18Actual.TenPairGeometry.cost,phys,Finset.sum_insert (by simp [XY,XZ]),Finset.sum_pair YZ,
    named M T hb,named M T hb,named M T hb,Four.B18Actual.TenFourGeometry.taxes,add3,ex,ey,ez,
    Four.B18Actual.TenFourGeometry.bond_pair M T hb yz,Four.B18Actual.TenFourGeometry.bond_pair M T hb xz,Four.B18Actual.TenFourGeometry.bond_pair M T hb xy,
    Stars.B18Actual.TenStarCorners.squared_symm M (J y) (J z),Stars.B18Actual.TenStarCorners.squared_symm M (J x) (J y)]
  have bound' := bound.trans hi
  conv_lhs at bound' => dsimp only [recipe]
  push_cast at bound'
  dsimp only [x,y,z] at *
  linarith only [bound']

include hb in
theorem necessary (hm : M.diagram.m=30) (tag : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4)) :
    (∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,
      (area f upperRadius-0.5*sector D (Finset.univ\Q D) f)) <
        8.09*(2*Real.pi)-18*1.5968+(credit T.a:ℝ):=by
  obtain ⟨c,mem,src⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.original M hm hb T
  have orig:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare_center T.a T.b tag c mem
  let s:=c.left
  let F:=Pairs.B18Actual.TenPairPlan.whole (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center (DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBare.bare s (T.a+1)))
  have yes:test T.a s=true:=by
    rcases tag with h|h
    · rw [h.1];exact (tests s).1
    · rw [h.1];exact (tests s).2
  dsimp only [test] at yes
  obtain ⟨shape,num⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨size,faces⟩:=Bool.and_eq_true_iff.mp shape
  obtain ⟨e,rows⟩:=Pairs.B18Actual.TenPairChart.chart M T hb hm _ ((congrArg DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center orig).symm.trans src) (of_decide_eq_true size)
  have each (t : ↥F):=face M T hb T.a s F t.val (e t).val (rows t)
    ((Finset.checkAll_eq_true _ _).mp faces _ t.property)
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>each i)
  rw [Finset.sum_add_distrib,e.sum_comp (fun f=>Pairs.B18Actual.TenPairGeometry.cost D (fee M T T.a) f.val)] at sum
  have balanced:(∑t:↥F,Four.B18Actual.TenFourGeometry.taxes M T hb F (give T.a s F) t.val)=0:=
    (Finset.sum_coe_sort F (Four.B18Actual.TenFourGeometry.taxes M T hb F (give T.a s F))).trans (Four.B18Actual.TenFourGeometry.canceled_for M T hb F _)
  rw [balanced,add_zero,Finset.sum_coe_sort (Pairs.B18Actual.TenPairChart.layers M) (fun f=>Pairs.B18Actual.TenPairGeometry.cost D (fee M T T.a) f),fee,Pairs.B18Actual.TenPairExit.account_at] at sum
  have cap:(∑i:↥F,(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.price (recipe T.a s F i.val):ℝ))=(maxCost T.a s F:ℝ):=by
    rw [Finset.sum_coe_sort F (fun t=>(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFees.price (recipe T.a s F t):ℝ))]
    simp only [maxCost,Rat.cast_sum]
  rw [cap] at sum
  have hnum:=(Rat.cast_lt (K:=ℝ)).mpr (of_decide_eq_true num)
  have h18 : (((18:ℚ)*(1.5968:ℚ):ℚ):ℝ)=18*1.5968:=by norm_num
  have strict:(maxCost T.a s F:ℝ)<(Stars.B18Actual.TenStarZero.floor 809000:ℝ)+(Stars.B18Actual.TenStarZero.floor (phi T.a 0):ℝ)+
    (Stars.B18Actual.TenStarZero.floor (phi T.a 1):ℝ)-18*1.5968+(credit T.a:ℝ):=by
    simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_intCast,h18] using hnum
  have first:=Stars.B18Actual.TenStarZero.lower_price 809000
  norm_num at first
  linarith only [strict,sum,first,Stars.B18Actual.TenStarZero.lower_price (phi T.a 0),Stars.B18Actual.TenStarZero.lower_price (phi T.a 1)]

include hb in
theorem score_lt (hm : M.diagram.m=30) (tag : (T.a=3 ∧ T.b=5) ∨ (T.a=4 ∧ T.b=4)) :
    ((Degrees.B18Actual.TenDegreeScore.score (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole):ℝ)/10000)<(credit T.a:ℝ):=by
  have h:=necessary M T hb hm tag
  have gain:=Fans.Four.B18Actual.FourFanGain.inner M T.P T.whole hb T.ears_max
  have low:=Degrees.B18Actual.TenDegreeScore.lower M T.P T.ten T.whole hb T.ears_max
  linarith only [gain,low,h]
end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareBill
