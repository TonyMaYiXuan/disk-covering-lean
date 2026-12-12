module

public import DiskCovering.N30.Lower.B18.K10.Bare.Fixed.Plan
public import DiskCovering.N30.Lower.B18.K10.Marked.Bill
public import DiskCovering.N30.Lower.B18.K10.Bare.Supply

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Four.B18Actual.TenFourPlan Deep.B18Actual.TenBareDeepData Fixed.B18Actual.TenBareFixedPlan
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb
local notation "B" => Four.B18Actual.TenFourGeometry.bond M T hb
local notation "sq" => TwoEars.Fan.Zero.sideSq D

def legMin (s : Fin 10) := max 0 (1/upperRadius-1-DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply.shell M T s)
def portCost (k : Int) (s : Fin 10) (t : Tile) :=
  ∑v∈t,if portEdge s (t.erase v) then ((k:ℝ)/100000)*B (t.erase v) else 0

theorem leg (s : Fin 10) (b : Fin 18) :
    (legMin M T s)^2≤B {shell s,.inl b}:=by
  rw [Four.B18Actual.TenFourGeometry.bond_pair M T hb (by intro h;cases h)]
  have U:=B17.OneDeep.Eleven.u_pos
  have far:=boundary_center_far M.diagram.covering (M.diagram.boundary.owner_boundary
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb (Fin.ofNat 18 («prefix» W (b.val+1)))))
  change 1-M.diagram.rho≤length (M.diagram.center (J (.inl b))) at far
  have near:=length_vsub_triangle (M.diagram.center (J (.inl b))) (M.diagram.center (J (shell s))) (0,0)
  rw [length_vsub_zero,length_vsub_zero] at near
  have radius:(DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply.shell M T s)*upperRadius=length (M.diagram.center (J (shell s))):=by
    unfold DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareSupply.shell
    rw [B17.OneDeep.Eleven.scaled_length,div_mul_cancel₀ _ U.ne'];rfl
  have bound:legMin M T s≤length (vsub (M.diagram.center (J (.inl b))) (M.diagram.center (J (shell s))))/upperRadius:=by
    unfold legMin
    refine max_le (div_nonneg (length_nonneg _) U.le) ((le_div_iff₀ U).mpr ?_)
    rw [sub_mul,sub_mul,div_mul_cancel₀ _ U.ne',one_mul,radius]
    linarith only [far,near,M.diagram.rho_lt.trans radius_lt_upperRadius]
  rw [Stars.B18Actual.TenStarCorners.squared_symm M (J (shell s)) (J (.inl b))]
  exact pow_le_pow_left₀ (le_max_left _ _) bound 2

theorem radial (k : Int) (positive : 0≤k) (s : Fin 10) (t : Tile) :
    (portIncidence s t:ℝ)*((k:ℝ)/100000*(legMin M T s)^2)≤portCost M T hb k s t:=by
  have each (v : Site) : (if portEdge s (t.erase v) then (k:ℝ)/100000*(legMin M T s)^2 else 0)≤
     (if portEdge s (t.erase v) then (k:ℝ)/100000*B (t.erase v) else 0):=by
    by_cases e:portEdge s (t.erase v)=true
    · obtain ⟨b,eq⟩:=of_decide_eq_true e
      rw [ite_eq_left e,ite_eq_left e,eq]
      exact mul_le_mul_of_nonneg_left (leg M T hb s b) (div_nonneg (show (0:ℝ)≤(k:ℝ) from by exact_mod_cast positive) (by norm_num : (0:ℝ)≤100000))
    · simp [e]
  have collect:=Finset.sum_le_sum (s:=t) (fun v _=>each v)
  simpa only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,portIncidence,portCost] using collect

theorem named (r : Row) (s : Fin 10) (v : Site) :
    Marked.B18Actual.TenMarkedQuote.coeff M T hb (Deep.B18Actual.TenBareDeepPrice.tariff r) (Deep.B18Actual.TenBareDeepPrice.ports r s) (J v)=
      (Fixed.B18Actual.TenBareFixedPlan.fee r s v:ℝ)/100000:=by
  rw [Marked.B18Actual.TenMarkedQuote.named]
  rcases v with b|i
  · rfl
  · rcases i with z|d
    · by_cases active:r.port=0 <;> by_cases same:z=s <;>
        simp [Marked.B18Actual.TenMarkedQuote.axis,Ears.B18Actual.TenEarCenter.fee,Deep.B18Actual.TenBareDeepPrice.ports,Deep.B18Actual.TenBareDeepPrice.tariff,Fixed.B18Actual.TenBareFixedPlan.fee,active,same]
    · cases d <;> rfl

theorem face (r : Row) (s : Fin 10) (back : Bool) (F : Finset Tile) (t : Tile) (f : M.diagram.Face)
    (row : f.val=t.image J) (shape : DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped t=true) :
    Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb (Deep.B18Actual.TenBareDeepPrice.tariff r) (Deep.B18Actual.TenBareDeepPrice.ports r s)) f+
    Four.B18Actual.TenFourGeometry.taxes M T hb F (give r s back F) t+Marked.B18Actual.TenMarkedQuote.diagonalCost M T hb r.diagonal t+
    portCost M T hb r.rebate s t≤(Fixed.B18Actual.TenBareFixedFares.price (Fixed.B18Actual.TenBareFixedPlan.recipe r s back F t):ℝ):=by
  let x:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 0;let y:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 1;let z:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.order t 2
  obtain ⟨xy,xz,yz,eq⟩:(x≠y ∧ x≠z ∧ y≠z ∧ t={x,y,z}):=of_decide_eq_true shape
  have phys:f.val={J x,J y,J z}:=by simpa [eq] using row
  obtain ⟨XY,XZ,YZ⟩:=Pairs.B18Actual.TenPairSum.distinct3 D f phys
  have ex:t.erase x={y,z}:=by rw [eq,Finset.erase_insert (by simp [xy,xz])]
  have ey:t.erase y={x,z}:=by rw [eq,Finset.insert_comm x y,Finset.erase_insert (by simp [xy.symm,yz])]
  have ez:t.erase z={x,y}:=by
    rw [eq]; ext u; simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨h, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨xz, Or.inl rfl⟩
      · exact ⟨yz, Or.inr (Or.inl rfl)⟩
  have add3 (g : Site→ℝ) : (∑u∈t,g u)=g x+(g y+g z):=by
    rw [eq,Finset.sum_insert (by simp [xy,xz]),Finset.sum_pair yz]
  let rate:=Fixed.B18Actual.TenBareFixedPlan.recipe r s back F t
  have paid:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) rate f
    (x:=J x) (y:=J y) (z:=J z) (by simp [phys]) (by simp [phys]) (by simp [phys]) XY XZ YZ
  have cap:(DiskCovering.N30.Lower.B18.K10.B18Actual.TenTriangle.fare rate:ℝ)≤(Fixed.B18Actual.TenBareFixedFares.price rate:ℝ):=by exact_mod_cast Fixed.B18Actual.TenBareFixedFares.sound rate
  have extra (v : Site) : ((surcharge r s (t.erase v):ℝ)/100000)*B (t.erase v)=
    ((Ears.B18Actual.TenEarDeep.extra r.diagonal t v:ℝ)/100000)*B (t.erase v)+
    (if portEdge s (t.erase v) then ((r.rebate:ℝ)/100000)*B (t.erase v) else 0):=by
    by_cases port:portEdge s (t.erase v)=true <;> simp [surcharge,Ears.B18Actual.TenEarDeep.extra,port,add_div,add_mul]
  rw [Pairs.B18Actual.TenPairGeometry.cost,phys,Finset.sum_insert (by simp [XY,XZ]),Finset.sum_pair YZ,named M T hb,named M T hb,named M T hb,
    Four.B18Actual.TenFourGeometry.taxes,add3,Marked.B18Actual.TenMarkedQuote.diagonalCost,portCost,add3,add3]
  have extraX:=extra x;have extraY:=extra y;have extraZ:=extra z
  conv_lhs at paid => dsimp only [rate,Fixed.B18Actual.TenBareFixedPlan.recipe]
  rw [ex] at extraX paid ⊢
  rw [Four.B18Actual.TenFourGeometry.bond_pair M T hb yz] at extraX ⊢
  rw [ey] at extraY paid ⊢
  rw [Four.B18Actual.TenFourGeometry.bond_pair M T hb xz] at extraY ⊢
  rw [ez] at extraZ paid ⊢
  rw [Four.B18Actual.TenFourGeometry.bond_pair M T hb xy] at extraZ ⊢
  push_cast at paid
  rw [Stars.B18Actual.TenStarCorners.squared_symm M (J z) (J y),Stars.B18Actual.TenStarCorners.squared_symm M (J y) (J x)] at paid
  dsimp only [x,y,z] at *
  linarith only [paid,cap,extraX,extraY,extraZ]

include hb in
theorem physical (hm : M.diagram.m=30) (j : Fin 8) (start : Fin 10) (back : Bool)
    (src : base (rows j).span start=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (empty : (rows j).port=0 ∨ ((originalWord M T.P T.ten T.whole).width) (frame start (rows j).span back)=0) :
    Ears.B18Actual.TenEarCenter.inside M 0.45+(2*(rows j).diagonal/100000:ℝ)*sq T.x T.y+
    (2*(rows j).rebate/100000:ℝ)*(legMin M T (frame start (rows j).span back))^2≤((rows j).cap:ℝ):=by
  let r:=rows j
  let s:=frame start r.span back
  let F:=Pairs.B18Actual.TenPairPlan.whole (base r.span start)
  let Z:=Deep.B18Actual.TenBareDeepPrice.ports r s
  let rate:=Deep.B18Actual.TenBareDeepPrice.tariff r
  have hc:=checked j start back
  dsimp only [check] at hc
  obtain ⟨data,shapes⟩:=Bool.and_eq_true_iff.mp hc
  obtain ⟨size,dd,rad,sign,neg,maxFee⟩:=of_decide_eq_true data
  obtain ⟨e,eq⟩:=Pairs.B18Actual.TenPairChart.chart M T hb hm _ src size
  have each (t : ↥F):=face M T hb r s back F t.val (e t).val (eq t)
    ((Finset.checkAll_eq_true _ _).mp shapes _ t.property)
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun t _=>each t)
  have cancel:(∑t:↥F,Four.B18Actual.TenFourGeometry.taxes M T hb F (give r s back F) t.val)=0:=
    (Finset.sum_coe_sort F (Four.B18Actual.TenFourGeometry.taxes M T hb F (give r s back F))).trans (Four.B18Actual.TenFourGeometry.canceled_for M T hb F _)
  have n:(∑i:↥F,Ears.B18Actual.TenEarDeep.incidence i.val)=2:=(Finset.sum_coe_sort F Ears.B18Actual.TenEarDeep.incidence).trans dd
  have m:(∑i:↥F,portIncidence s i.val)=2:=(Finset.sum_coe_sort F (portIncidence s)).trans rad
  have ds:(∑i:↥F,Marked.B18Actual.TenMarkedQuote.diagonalCost M T hb r.diagonal i.val)=2*((r.diagonal:ℝ)/100000*sq T.x T.y):=by
    simp only [Marked.B18Actual.TenMarkedQuote.diagonal_eq,←Finset.sum_mul,←Nat.cast_sum,n,Nat.cast_ofNat]
  have legs:=Finset.sum_le_sum (s:=Finset.univ) (fun (t:↥F) _=>radial M T hb r.rebate sign s t.val)
  rw [←Finset.sum_mul,←Nat.cast_sum,m,Nat.cast_ofNat] at legs
  have value:(∑i:↥F,(Fixed.B18Actual.TenBareFixedFares.price (Fixed.B18Actual.TenBareFixedPlan.recipe r s back F i.val):ℝ))=(total r s back F:ℝ):=by
    rw [Finset.sum_coe_sort F (fun t=>(Fixed.B18Actual.TenBareFixedFares.price (Fixed.B18Actual.TenBareFixedPlan.recipe r s back F t):ℝ))]
    simp only [Fixed.B18Actual.TenBareFixedPlan.total,Rat.cast_sum]
  have hold (u : Fin 10) (on:u∈Z) : ((originalWord M T.P T.ten T.whole).width) u=0:=by
    rcases empty with z|h
    · simp [Z,Deep.B18Actual.TenBareDeepPrice.ports,r,z] at on
    · by_cases z:r.port=0
      · simp [Z,Deep.B18Actual.TenBareDeepPrice.ports,z] at on
      · have same:u=s:=by simpa [Z,Deep.B18Actual.TenBareDeepPrice.ports,z] using on
        simpa [same] using h
  have floor:=Marked.B18Actual.TenMarkedQuote.total M T hb rate Z hold
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    e.sum_comp (fun f=>Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb rate Z) f.val),
    Finset.sum_coe_sort (Pairs.B18Actual.TenPairChart.layers M) (fun f=>Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb rate Z) f),cancel,add_zero,ds,value] at sum
  have upper:(total r s back F:ℝ)-(Ears.B18Actual.TenEarCenter.credit (Ears.B18Actual.TenEarCenter.fee rate Z):ℝ)≤(r.cap:ℝ):=by exact_mod_cast maxFee
  rw [show (↑rate.owner:ℝ)/100000=0.45 by norm_num [rate,Deep.B18Actual.TenBareDeepPrice.tariff]] at floor
  change Ears.B18Actual.TenEarCenter.inside M 0.45+_≤_ at floor
  change Ears.B18Actual.TenEarCenter.inside M 0.45+(2*r.diagonal/100000:ℝ)*sq T.x T.y+(2*r.rebate/100000:ℝ)*(legMin M T s)^2≤(r.cap:ℝ)
  change (∑f∈Pairs.B18Actual.TenPairChart.layers M,Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb rate Z) f)+_+_≤_ at sum
  linarith only [sum,floor,legs,upper]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFixed
