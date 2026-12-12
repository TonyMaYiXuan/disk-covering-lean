module

public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Bill
public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Fares
public import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Corner
public import DiskCovering.N30.Lower.B18.K10.Bare.FullSupply
meta import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Fares
meta import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Corner
meta import DiskCovering.N30.Lower.B18.K10.Bare.Ports.Bill
meta import DiskCovering.N30.Lower.B18.K10.Bare.FullSupply

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortThree
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Fixed.B18Actual.TenBareFixedPlan DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortBill Zero.B18Actual.TenZeroMount
open scoped BigOperators

def rows (o : Option Corner) : Finset Tile:=o.elim ∅ DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortCorner.tiles
def group (o : Option Corner) : ℚ:=o.elim 0 (fun _=>2.621818)
def checked (F : Finset Tile) (q : Int) (P : Finset (Fin 10)) (o : Option Corner) (amount : Nat) :=
  (o.elim true (DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortCorner.eligible F (rate q) P)) &&
  (F\rows o).checkAll DiskCovering.N30.Lower.B18.K10.B18Actual.TenGrade.shaped &&
  decide (0≤(8.09:ℚ)+2*(q:ℚ)/100000-(P.card:ℚ)/2 ∧
    (∑t∈F\rows o,DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortFares.price (recipe q P t))+group o<budget q P.card amount)

abbrev ports (s p : Fin 10) := p=s ∨ p=s+5
abbrev remote (s p z : Fin 10) := ¬ports s z ∧ z≠p-1 ∧ z≠p+1
def bothSet (s : Fin 10) : Finset (Fin 10):={s,s+5}
def mesh (s : Fin 10) (Z : Finset (Fin 10)):=Marked.B18Actual.TenMarkedMesh.mesh (base 5 s) Z
def pick (p z : Fin 10) (s : Fin 10) := [false,true].any fun b=>
  checked (mesh s {z}) (-45000) {p} (some (DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortCorner.witness {z} z b)) 10050

theorem atlas (s : Fin 10) :
    (Pairs.B18Actual.TenPairPlan.whole (base 5 s)).card=22 ∧ (mesh s ∅).card=22 ∧
    checked (mesh s ∅) (-50000) (bothSet s) none 25808=true ∧
    (∀p,ports s p → checked (mesh s ∅) (-50000) {p} none 17652=true) ∧
    (∀p z,ports s p → remote s p z → (mesh s {z}).card=22 ∧ pick p z s=true):=by
  revert s; native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18) (hm : M.diagram.m=30)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "C" => Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y
local notation "count" => DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount W

include hb hm in
theorem physical (zero : ears D=0) (s : Fin 10) (src : base 5 s=C)
    (q : Int) (S Z : Finset (Fin 10)) (empty : ∀i∈Z,((originalWord M T.P T.ten T.whole).width) i=0) (o : Option Corner)
    (amount : Nat) (income : amount≤earned W S) (size : (mesh s Z).card=22)
    (paid : checked (mesh s Z) q S o amount=true) : False:=by
  let F:=mesh s Z
  let G:=rows o
  let J:=Pairs.B18Actual.TenPairChart.actual M T hb
  obtain ⟨gates,limit⟩:=Bool.and_eq_true_iff.mp paid
  obtain ⟨corner,forms⟩:=Bool.and_eq_true_iff.mp gates
  obtain ⟨positive,strict⟩:=of_decide_eq_true limit
  obtain ⟨e,same⟩:=Marked.B18Actual.TenMarkedMesh.chart_few M T hb hm T.ears_max (base 5 s) src Z empty (atlas s).1 size
  let node (t : Tile) : M.diagram.Face:=if h:t∈F then (e ⟨t,h⟩).val else Classification.BoundaryFacePrices.face D (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb 0)
  have image (t : Tile) (h:t∈F) : (node t).val=t.image J:=by simpa only [node,dite_eq_left h] using same ⟨t,h⟩
  let cost:=fun t=>Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb (rate q) S) (node t)
  have sum (t : Tile) (mem:t∈F\G) : cost t≤(DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortFares.price (recipe q S t):ℝ):=by
    have cash:=cell M T hb q S t (node t) (image t (Finset.mem_sdiff.mp mem).1)
      ((Finset.checkAll_eq_true _ _).mp forms _ mem)
    exact cash.trans (by exact_mod_cast DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortFares.sound (recipe q S t))
  have tail:=Finset.sum_le_sum sum
  have cover : G⊆F ∧ ∑t∈G,cost t≤(group o:ℝ):=by
    cases o with
    | none=>simp [G,rows,group]
    | some z=>
      have ok:DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortCorner.eligible F (rate q) S z=true:=corner
      exact ⟨(DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortCorner.four ok).2,DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortCorner.sum M T hb F node image (rate q) S z ok⟩
  have table : (∑t∈F,cost t)=∑f∈Pairs.B18Actual.TenPairChart.layers M,Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb (rate q) S) f:=by
    rw [←Finset.sum_coe_sort F cost,←Finset.sum_coe_sort (Pairs.B18Actual.TenPairChart.layers M) (fun f=>Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb (rate q) S) f)]
    trans ∑t:↥F,Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb (rate q) S) (e t).val
    · exact Finset.sum_congr rfl (fun t _=>by dsimp only [cost,node];rw [dite_eq_left t.property];rfl)
    · exact e.sum_comp (fun f=>Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb (rate q) S) f.val)
  have lower:=floor M T hb zero q S positive
  have dif:=Finset.sum_sdiff cover.1 (f:=cost)
  have after : budget q S.card amount≤budget q S.card (earned W S):=by unfold budget;gcongr
  have sharp:(∑t∈F\G,(DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortFares.price (recipe q S t):ℝ))+(group o:ℝ)<(budget q S.card amount:ℝ):=by
    exact_mod_cast strict
  have budgetOrder:(budget q S.card amount:ℝ)≤(budget q S.card (earned W S):ℝ):=by exact_mod_cast after
  linarith only [tail,cover.2,dif,table,lower,sharp,budgetOrder]

/-- Count the ordinary three-step award at every shell first. A selected
two-step or three-step port replaces its ordinary charge by its full-angle charge. -/
theorem income (w : Word) (S : Finset (Fin 10)) :
    earned w S=2374*DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount w+
    ∑i∈S,(if w.width i=3 then 10530 else if w.width i=2 then 7676 else 0):=by
  have each (i : Fin 10) : DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortOuter.gain (decide (i∈S)) (w.width i)=
      (if w.width i=3 then 2374 else 0)+(if i∈S then (if w.width i=3 then 10530 else if w.width i=2 then 7676 else 0) else 0):=by
    by_cases a:i∈S <;> by_cases b:w.width i=3 <;> by_cases c:w.width i=2 <;> simp [DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortOuter.gain,a,b,c]
  unfold earned DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount
  simp only [each,Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.univ_inter]
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

include hb hm in
theorem both (zero : ears D=0) (s : Fin 10) (src : base 5 s=C)
    (first : ((originalWord M T.P T.ten T.whole).width) s=3) (second : ((originalWord M T.P T.ten T.whole).width) (s+5)=3) : False:=by
  have ne:s≠s+5:=by fin_cases s <;> decide
  have sub : bothSet s⊆Finset.univ.filter (fun i=>((originalWord M T.P T.ten T.whole).width) i=3):=by
    intro i mem
    rcases Finset.mem_insert.mp mem with rfl|h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,first⟩
    · rw [Finset.mem_singleton.mp h];exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,second⟩
  have atLeast : 2≤count:=by simpa [bothSet,Finset.card_pair ne,DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareFullSupply.tripleCount] using Finset.card_le_card sub
  apply physical M T hb hm zero s src (-50000) (bothSet s) ∅ (by simp) none 25808 _ (atlas s).2.1 (atlas s).2.2.1
  rw [income,bothSet,Finset.sum_pair ne,ite_eq_left first,ite_eq_left second]
  omega

include hb hm in
theorem single (zero : ears D=0) (s : Fin 10) (src : base 5 s=C)
    (p : Fin 10) (atPort : ports s p) (marked : ((originalWord M T.P T.ten T.whole).width) p=3) (many : 3≤count) : False:=by
  apply physical M T hb hm zero s src (-50000) {p} ∅ (by simp) none 17652 _ (atlas s).2.1 ((atlas s).2.2.2.1 p atPort)
  rw [income,Finset.sum_singleton,ite_eq_left marked]
  omega

include hb hm in
theorem apart (zero : ears D=0) (s : Fin 10) (src : base 5 s=C) (p z : Fin 10)
    (atPort : ports s p) (far : remote s p z) (empty : ((originalWord M T.P T.ten T.whole).width) z=0)
    (positive : 1≤count) (width : ((originalWord M T.P T.ten T.whole).width) p=2 ∨ ((originalWord M T.P T.ten T.whole).width) p=3) : False:=by
  obtain ⟨size,picked⟩:=(atlas s).2.2.2.2 p z atPort far
  obtain ⟨b,_,hit⟩:=List.any_eq_true.mp picked
  apply physical M T hb hm zero s src (-45000) {p} {z} (by simpa using empty)
    (some (DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortCorner.witness {z} z b)) 10050 _ size hit
  rw [income,Finset.sum_singleton]
  rcases width with two|three
  · rw [ite_eq_right (by omega : ¬((originalWord M T.P T.ten T.whole).width) p=3),ite_eq_left two];omega
  · rw [ite_eq_left three];omega

end
end DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortThree
