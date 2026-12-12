module

public import DiskCovering.N30.Lower.B18.K10.Marked.Words
public import DiskCovering.N30.Lower.B18.K10.Degrees.Prefix

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedWords Ears.B18Actual.TenEarCenter Ears.B18Actual.TenEarCenterGate Ears.B18Actual.TenEarCenterRates
open scoped BigOperators

structure Line (C : Finset Tile) where
  marks : Finset (Fin 10)
  rate : Tariff
  edge : Int
  sq : ℚ
  value : ℚ
  accepted : DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedQuote.quote C marks rate edge sq=some value

def make (C : Finset Tile) (Z : Finset (Fin 10)) (r : Tariff) (k : Int) (sq : ℚ) :
    StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book (List (Line C)):=do
  let v←DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedQuote.evaluated C Z r k sq
  match h:v.val with
  | none=>return []
  | some x=>return [⟨Z,r,k,sq,x,v.property.symm.trans h⟩]

def singles (C : Finset Tile) (b : Nat) (s : Fin 10) : StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book (List (Line C)):=do
  if Degrees.B18Actual.TenPrefixDegree.inner C s<3 then return []
  let base←(if b=3 then three1 else two1).mapM (fun r=>make C {s} r 0 0)
  let short←(Ears.B18Actual.TenEarDeepGate.books b).mapM (fun (r,k)=>make C {s} r k (Ears.B18Actual.TenEarDeepGate.maxSq b))
  return base.flatten++short.flatten

def offers (C : Finset Tile) (b : Nat) : StateM DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book (List (Line C)):=do
  let individual←(List.finRange 10).mapM (singles C b)
  let groups:=(List.finRange 10).flatMap (fun i=>(List.finRange 10).filterMap (fun j=>
    if i<j ∧ Degrees.B18Actual.TenPrefixDegree.inner C i=4 ∧ Degrees.B18Actual.TenPrefixDegree.inner C j=4 then some ({i,j}:Finset (Fin 10)) else none))
  let pairs←groups.mapM (fun Z=>make C Z (if b=3 then three_two66 else two_two_triples) 0 0)
  return individual.flatten++pairs.flatten

def pays {C : Finset Tile} (rows : List (Line C)) (p : Profile) (owner edge : Int) (sq need : ℚ) :=
  rows.any (fun x=>decide (x.marks⊆p.zeros.toFinset ∧ x.rate.owner=owner ∧ x.edge=edge ∧ x.sq=sq ∧ x.value<need))
def short {C : Finset Tile} (b : Nat) (rows : List (Line C)) (p : Profile) :=
  rows.any (fun x=>decide (x.marks⊆p.zeros.toFinset ∧ x.rate.owner=45000 ∧ x.sq=Ears.B18Actual.TenEarDeepGate.maxSq b ∧ x.value<plainBase))
def half (n : Nat) : ℚ:=Stars.B18Actual.TenStarZero.floor 809000-18*1.5968+(n:ℚ)/10000
def scalar {C : Finset Tile} (b : Nat) (rows : List (Line C)) (p : Profile) :=
  pays rows p 45000 0 0 (benefit p.gain) || pays rows p 50000 0 0 (half p.score) ||
    (decide (p.zeros.length=1) && short b rows p && pays rows p 45000 0 0 DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund.lower)

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag
local notation "P" => describe R
local notation "dSq" => TwoEars.Fan.Zero.sideSq D T.x T.y

theorem empty_of_mem (i : Fin 10) (h : i∈((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).zeros.toFinset)) : ((originalWord M T.P T.ten T.whole).width) i=0:=by
  have h':i∈zeroList (Fans.B18Actual.FanChart.word R):=List.mem_toFinset.mp h
  rw [←T.read] at h'
  exact (zero_iff W i).mp h'

include hb in
theorem no_price (hm : M.diagram.m=30) (one : ears D=1) (C : Finset Tile)
    (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (rows : List (Line C)) (owner : Int)
    (need : ℚ) (lower : (need:ℝ)≤ inside M ((owner:ℝ)/100000)) : pays rows P owner 0 0 need=false:=by
  apply Bool.eq_false_iff.mpr
  intro used
  obtain ⟨row,_,ok⟩:=List.any_eq_true.mp used
  obtain ⟨incl,rate,k,_,strict⟩:=of_decide_eq_true ok
  have high:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedQuote.bound M T hb hm one C src row.marks (fun i on=>empty_of_mem M T i (incl on))
    row.rate row.edge row.sq row.value (Or.inl k) row.accepted
  rw [rate] at high
  exact (not_lt_of_ge (lower.trans high)) (by exact_mod_cast strict)

include hb in
theorem far_of_short (hm : M.diagram.m=30) (one : ears D=1) (C : Finset Tile)
    (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (rows : List (Line C)) (yes : short T.b rows P=true) : (Ears.B18Actual.TenEarDeepGate.maxSq T.b:ℝ)<dSq:=by
  by_contra! near
  obtain ⟨row,_,ok⟩:=List.any_eq_true.mp yes
  obtain ⟨incl,owner,dist,lt⟩:=of_decide_eq_true ok
  have high:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedQuote.bound M T hb hm one C src row.marks (fun i on=>empty_of_mem M T i (incl on))
    row.rate row.edge row.sq row.value (Or.inr (by simpa only [dist] using near)) row.accepted
  have out:=Ears.B18Actual.TenEarOuter.physical M T.P T.whole hb one
  have budget:=Stars.B18Actual.TenStarZero.lower_price 830000
  have strict:(row.value:ℝ)<(plainBase:ℝ):=by exact_mod_cast lt
  rw [owner] at high
  norm_num at high budget
  unfold plainBase at strict
  push_cast at strict
  unfold Ears.B18Actual.TenEarCenter.inside at high
  linarith only [high,budget,out,strict]

include hb in
theorem funded (hm : M.diagram.m=30) (one : ears D=1) (s : Fin 10)
    (only : ∀i : Fin 10,((originalWord M T.P T.ten T.whole).width) i=0 → i=s) (deep : (1.24:ℝ)^2≤dSq) :
    (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund.lower:ℝ)≤ inside M (9/20):=by
  have active (i : Fin 10) (on:i∈Bare.B18Actual.TenBareSupply.active (some s)) : 0<((originalWord M T.P T.ten T.whole).width) i:=by
    by_contra! no
    exact (Finset.mem_erase.mp on).1 (only i (by omega))
  have mass:=ShellGeometry.B18Actual.TenShellMass.original M T hb one Ears.B18Actual.TenEarBooks.plain Ears.B18Actual.TenEarBooks.marked ShellGeometry.B18Actual.TenShellBook.all (Bare.B18Actual.TenBareSupply.active (some s)) active
  have low:=B17.OneDeep.Eleven.shell_lower M T.P (shellIdx M T.P T.ten s)
  have wall:=M.diagram.radial_wall (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten s)
  have upper : length (M.diagram.center (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCuts.site M T.P T.ten s))≤1:=by
    apply (sq_le_sq₀ (length_nonneg _) zero_le_one).mp
    rw [length_sq,one_pow]
    linarith only [wall,sq_nonneg M.diagram.rho]
  have circle:=Ears.B18Actual.TenEarCircleSupply.original M T hb hm s deep (le_trans (by norm_num [B17.OneDeep.Eleven.A,upperRadius,upperRadiusQ]) low) (by
    unfold Bare.B18Actual.TenBareSupply.shell
    rw [B17.OneDeep.Eleven.scaled_length]
    apply (div_le_iff₀ B17.OneDeep.Eleven.u_pos).mpr
    apply upper.trans
    norm_num [upperRadius,upperRadiusQ])
  change (Ears.B18Actual.TenEarCircleSupply.target:ℝ)<ShellGeometry.B18Actual.TenShellMass.supply M T _ at circle
  have size:(Bare.B18Actual.TenBareSupply.active (some s)).card=9:=by simp [Bare.B18Actual.TenBareSupply.active]
  rw [size] at mass
  have turn:=Stars.B18Actual.TenStarZero.lower_price 830000
  unfold DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund.lower plainBase;push_cast
  norm_num [Ears.B18Actual.TenEarCircleSupply.target] at turn circle
  linarith only [circle,mass,turn]

include hb in
theorem physical (hm : M.diagram.m=30) (one : ears D=1) (C : Finset Tile)
    (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (rows : List (Line C)) :
    scalar T.b rows P=false:=by
  have g:=Ears.Mixed.B18Actual.TenEarMixedBook.physical M T.P T.ten T.whole hb one
  have bound:benefit ((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).gain)≤Ears.Mixed.B18Actual.TenEarMixedWord.lower W:=by
    change benefit (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedAngle.read R)≤_
    simpa only [←T.read] using DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedAngle.lower R
  have hi : (benefit ((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).gain):ℝ)≤ inside M (9/20):=le_trans (by exact_mod_cast bound) g
  have first:=no_price M T hb hm one C src rows 45000 (benefit ((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).gain)) (by convert hi using 1; norm_num)
  have dual : half ((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).score)=doubleBound W:=by change half (Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word R))=_;rw [←T.read];rfl
  have second:=no_price M T hb hm one C src rows 50000 (half ((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).score)) (by rw [dual];convert double_lower M T hb using 1; norm_num)
  apply Bool.eq_false_iff.mpr
  intro passed
  simp only [scalar,first,second,Bool.false_or,Bool.and_eq_true] at passed
  obtain ⟨⟨unit,far⟩,strong⟩:=passed
  have nn:((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).zeros.length)=1:=of_decide_eq_true unit
  obtain ⟨s,alone⟩ : ∃s,((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).zeros)=[s]:=by
    cases h:((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).zeros) with
    | nil=>simp [h] at nn
    | cons s rest=>
      cases rest with
      | nil=>exact ⟨s,rfl⟩
      | cons x xs=>simp [h] at nn
  have unique (i : Fin 10) (z:((originalWord M T.P T.ten T.whole).width) i=0) : i=s:=by
    have mem:i∈((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).zeros):=by change i∈zeroList (Fans.B18Actual.FanChart.word R);rw [←T.read];exact (zero_iff W i).mpr z
    simpa only [alone,List.mem_singleton] using mem
  have dist:=far_of_short M T hb hm one C src rows far
  have close : (1.24:ℝ)^2≤dSq:=by
    by_cases b:T.b=3
    · simpa [Ears.B18Actual.TenEarDeepGate.maxSq,b] using dist.le
    · apply le_trans (by norm_num : (1.24:ℝ)^2≤(1.30:ℝ)^2)
      simpa [Ears.B18Actual.TenEarDeepGate.maxSq,b] using dist.le
  have mass:=funded M T hb hm one s unique close
  have stop:=no_price M T hb hm one C src rows 45000 DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFund.lower (by convert mass using 1; norm_num)
  rw [stop] at strong
  contradiction

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers
