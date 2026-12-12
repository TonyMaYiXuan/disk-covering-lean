module

public import DiskCovering.N30.Lower.B18.K10.Chords.Support
public import DiskCovering.N30.Lower.B18.K10.OrderedPrices
public import DiskCovering.N30.Lower.B18.K10.Flow

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Energy Energy.Graph Energy.Graph.RoundedSchurAngles Planar.Phases.B18Actual.PhaseBounds Four.B18Actual.FourPrice Four.B18Actual.FourCircle Planar.Phases.B18Actual.PhaseLines Directed.B18Actual.TenDirectedRoles Chords.B18Actual.TenChordSupport
open scoped BigOperators

def matrix (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) :=
  let o:=Fans.B18Actual.FanChart.origin r
  Fans.Window.B18Actual.FanClosure.out (Caps.Force.B18Actual.CapForce.closed fs (Fans.B18Actual.FanChart.hintsAt fs r o) (Caps.Force.B18Actual.CapForce.hints fs r o))
def center (M : Matrix) : Array Int:=
  let c:=Array.ofFn (fun j : Fin 18=>(∑i : Fin 18,(val M i j-val M j i))/36)
  c.map (fun v=>v-c.getD 0 0)
def windowAt (M : Matrix) (a : Chord) : Window:=⟨a,lower M a,upper M a⟩
def guesses (M : Matrix) (x : Array Int) : Array Offer:=
  Array.ofFn (fun a : Chord=>propose ((lower M a/1000).toNat) ((-(-(upper M a)/1000)).toNat)
    (x.getD (dst a.val).val 0-x.getD (src a.val).val 0+wrapTick a))
def asLine (o : Array Offer) (a : Chord) :=line (o.getD a.val default)
def imbalance (g : Chord→Nat) (o : Array Offer) : Array Int:=
  Array.ofFn (fun i : Fin 18=>∑a : Chord,
    let p: Int:=(g a:Int)*(asLine o a).slope
    (if i=dst a.val then p else 0)-(if i=src a.val then p else 0))
def moves (M : Matrix) (x : Array Int) :=
  let nodes:=List.finRange 18
  (nodes.flatMap (fun i=>nodes.filterMap fun j=>if i=j then none else some (i,j))).mergeSort
    (fun (i,j) (k,l)=>decide (val M i j+x.getD i.val 0-x.getD j.val 0≤val M k l+x.getD k.val 0-x.getD l.val 0))
def send (S : Array Int×Array Int) (edge : Fin 18×Fin 18) : Array Int×Array Int :=
  let (i,j):=edge
  let s:=S.1.getD i.val 0
  let d:=S.1.getD j.val 0
  let u:=min s (-d)
  if u≤0 then S else
    let a:=Planar.Phases.B18Actual.PhaseRods.arcOf i j
    let p:=S.2.getD a.val 0
    let signed:=if src a.val=i then u else -u
    ((S.1.set! i.val (s-u)).set! j.val (d+u),S.2.set! a.val (p+signed))
def transport (M : Matrix) (x : Array Int) (g : Chord→Nat) (o : Array Offer) :=
  ((moves M x).foldl send (imbalance g o,Array.replicate 153 0)).2
def multiplier (moves : Array Int) (a : Chord) : ℚ:=(moves.getD a.val 0:ℚ)/10^12
def price (M : Matrix) (g : Chord→Nat) (o : Array Offer) (moves : Array Int) : ℚ:=
  let q:=asLine o
  let c:=coefficients g q (windowAt M) (multiplier moves)
  let level:=(((List.finRange 18).map c).mergeSort (fun a b=>decide (a≤b))).getD 14 0
  Planar.Phases.B18Actual.PhaseLines.floor g q (windowAt M) (multiplier moves) level
def paid (M : Matrix) (g : Chord→Nat) (o : Array Offer) (flow : Array Int) :=
  decide (o.size=153 ∧ flow.size=153) &&
    (List.finRange 153).all (fun a=>g a==0 || (Chords.B18Actual.TenChordSupport.valid (o.getD a.val default) &&
      decide ((asLine o a).lo≤lower M a ∧ upper M a≤(asLine o a).hi))) &&
    decide ((Planar.Phases.B18Actual.PhaseRods.unit:ℚ)*upperRadiusQ^2<price M g o flow)

noncomputable section
theorem lower_of_paid (M : Matrix) (g : Chord→Nat) (o : Array Offer) (flow : Array Int) (ok : paid M g o flow=true)
    (x : Fin 18→ℝ) (boxes : Planar.Phases.B18Actual.PhaseBounds.valid x M) (nonneg : ∀i,0≤gaps x i)
    (cap : ∀i,gaps x i≤(Four.B18Actual.FourAngle.gapCap:ℝ)) :
    (Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2<∑a,(g a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a):=by
  obtain ⟨rest,money⟩:=Bool.and_eq_true_iff.mp ok
  have active:=(Bool.and_eq_true_iff.mp rest).2
  let q:=asLine o
  let c:=coefficients g q (windowAt M) (multiplier flow)
  let t:=(((List.finRange 18).map c).mergeSort (fun a b=>decide (a≤b))).getD 14 0
  have aff (a : Chord) (pos : 0<g a) : (m (q a):ℝ)*time x a+(b (q a):ℝ)≤Energy.Graph.RoundedSchurAngles.energy 1 (time x a):=by
    have h:=List.all_eq_true.mp active a (List.mem_finRange a)
    simp only [show (g a==0)=false by simp [Nat.ne_of_gt pos],Bool.false_or] at h
    obtain ⟨verified,bounds⟩:=Bool.and_eq_true_iff.mp h
    obtain ⟨low,high⟩:=of_decide_eq_true bounds
    obtain ⟨l,u⟩:=Planar.Phases.B18Actual.PhaseBounds.window x M boxes a
    have lR : ((q a).lo:ℝ)≤(lower M a:ℝ):=by exact_mod_cast low
    have hR : (upper M a:ℝ)≤((q a).hi:ℝ):=by exact_mod_cast high
    apply Chords.B18Actual.TenChordSupport.supported _ verified
    · dsimp only [tick,q,asLine] at l lR ⊢;push_cast;linarith only [l,lR]
    · dsimp only [tick,q,asLine] at u hR ⊢;push_cast;linarith only [u,hR]
  have bound:=Planar.Phases.B18Actual.PhaseLines.lower g q (windowAt M) (multiplier flow) t x (fun i=>Planar.Phases.B18Actual.PhaseBounds.window x M boxes i) nonneg cap aff
  have strict : (Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2<(price M g o flow:ℝ):=by unfold upperRadius; exact_mod_cast of_decide_eq_true money
  exact strict.trans_le bound
end

def midpoint (step : Nat) (x potential : Array Int) : Array Int :=
  Array.ofFn fun j : Fin 18 =>
    (x.getD j.val 0 * (step + 1 : Int) + 2 * potential.getD j.val 0) / (step + 3 : Int)

def improve (M : Matrix) (g : Chord → Nat) : Nat → Nat → Array Int → Bool
  | _, 0, _ => false
  | step, n + 1, x =>
    let offers := guesses M x
    let solution := DiskCovering.N30.Lower.B18.K10.B18Actual.TenFlow.solve M (imbalance g offers)
    if paid M g offers solution.1 then true
    else improve M g (step + 1) n (midpoint step x solution.2)

theorem improve_has (M : Matrix) (g : Chord→Nat) (n step : Nat) (x : Array Int)
    (ok : improve M g step n x=true) : ∃o flow,paid M g o flow=true:=by
  induction n generalizing step x with
  | zero=>simp [improve] at ok
  | succ n ih=>
    dsimp only [improve] at ok
    split at ok
    · rename_i paidFlow
      exact ⟨_, _, paidFlow⟩
    · exact ih _ _ ok

def attempt (M : Matrix) (g : Chord→Nat) :=
  let x:=center M
  let o:=guesses M x
  paid M g o (transport M x g o) || improve M g 0 10 x
abbrev Gate:=Matrix→(Chord→Nat)→Bool
def testWith (gate : Gate) (fs : List (List Nat)) (r : Fans.B18Actual.FanChart.Ring) (ws : List Nat) :=
  let es:=Planar.Phases.B18Actual.PhaseRods.original fs ws
  let tbl:=Planar.Phases.B18Actual.PhaseRods.conductTable es
  let g : Chord → Nat := fun a => tbl.getD a.val 0
  decide (ws.length=156 ∧ K9.Shell.Unequal.B18Actual.NineUnequal.coeff es≤Planar.Phases.B18Actual.PhaseRods.unit) &&
    (gate (Lenses.B18Actual.LensWindows.closed fs) g || gate (matrix fs r) g)

def test:=testWith attempt
def blocksWith (gate : Gate) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) (bank : Fin 4) :=
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let fs:=Directed.B18Actual.TenDirectedRoles.rows C r
  let bk:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank bank
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits (Directed.B18Actual.TenDirectedRoles.frame r) fs (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word r)) &&
    (testWith gate fs r (Directed.B18Actual.TenDirectedRoles.weights bk C r) ||
     testWith gate fs r (Directed.B18Actual.TenDirectedRoles.weightsMirror bk C r) ||
     testWith gate fs r (Directed.B18Actual.TenDirectedRoles.weightsSwap bk C r) ||
     testWith gate fs r (Directed.B18Actual.TenDirectedRoles.weightsMirrorSwap bk C r))

def blocks:=blocksWith attempt

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {fs : List (List Nat)} {hb : V.B=18}

def ValidGate (gate : Gate) := ∀A g,gate A g=true → ∀x,Planar.Phases.B18Actual.PhaseBounds.valid x A →
  (∀j,0≤gaps x j) → (∀j,gaps x j≤(Four.B18Actual.FourAngle.gapCap:ℝ)) →
  (Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2<∑a,(g a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time x a)

private theorem valid_attempt_gen (A : Matrix) (g : Chord→Nat) (x : Array Int) (o : Array Offer) (k : Nat)
    (yes : (paid A g o (transport A x g o) || improve A g 0 k x)=true)
    (p : Fin 18→ℝ) (within : Planar.Phases.B18Actual.PhaseBounds.valid p A)
    (positive : ∀j,0≤gaps p j) (cap : ∀j,gaps p j≤(Four.B18Actual.FourAngle.gapCap:ℝ)) :
    (Planar.Phases.B18Actual.PhaseRods.unit:ℝ)*upperRadius^2<∑a,(g a:ℝ)*Energy.Graph.RoundedSchurAngles.energy 1 (time p a):=by
  rcases Bool.or_eq_true_iff.mp yes with fast|slow
  · exact lower_of_paid A g o (transport A x g o) fast p within positive cap
  · obtain ⟨o',u,charged⟩:=improve_has A g k 0 x slow
    exact lower_of_paid A g o' u charged p within positive cap

theorem valid_attempt : ValidGate attempt:=
  fun A g yes=>valid_attempt_gen A g (center A) (guesses A (center A)) 10 yes

theorem at_table_using (gate : Gate) (sound : ValidGate gate) (T : K9.Shell.B18Actual.NineSource.Table V hb fs)
    (r : Fans.B18Actual.FanChart.Ring) (ws : List Nat) : testWith gate fs r ws=false:=by
  apply Bool.eq_false_iff.mpr
  intro blocked
  obtain ⟨size,priced⟩:=Bool.and_eq_true_iff.mp blocked
  let es:=Planar.Phases.B18Actual.PhaseRods.original fs ws
  let M:=matrix fs r
  let g:=Planar.Phases.B18Actual.PhaseRods.conduct es
  obtain ⟨F,N,_,_,same⟩:=Fans.Window.B18Actual.FanMount.network_original T
  have physical:=Caps.Force.B18Actual.CapForce.valid F N same (Fans.B18Actual.FanChart.hintsAt fs r (Fans.B18Actual.FanChart.origin r)) (Caps.Force.B18Actual.CapForce.hints fs r (Fans.B18Actual.FanChart.origin r))
  have good : Planar.Phases.B18Actual.PhaseBounds.valid F.phase M:=by
    intro j i
    let d:=Caps.Force.B18Actual.CapForce.closed fs (Fans.B18Actual.FanChart.hintsAt fs r (Fans.B18Actual.FanChart.origin r)) (Caps.Force.B18Actual.CapForce.hints fs r (Fans.B18Actual.FanChart.origin r))
    have scaled:(Fans.Window.B18Actual.FanClosure.get d j i:ℝ)/1000≤(⌈(Fans.Window.B18Actual.FanClosure.get d j i:ℚ)/1000⌉:ℝ):=by exact_mod_cast Int.le_ceil ((Fans.Window.B18Actual.FanClosure.get d j i:ℚ)/1000)
    dsimp only [M,matrix]
    rw [val,Fans.Window.B18Actual.FanClosure.out,Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
    linarith only [scaled,physical j i]
  have hi:=Planar.Phases.B18Actual.PhaseRods.energy F ws (of_decide_eq_true size).2 V.radius_nonneg (V.rho_lt.trans radius_lt_upperRadius).le
  have cap (i : Fin 18) : gaps F.phase i≤(Four.B18Actual.FourAngle.gapCap:ℝ):=(F.maximum i).trans (by
    norm_num [Four.B18Actual.FourAngle.gapCap,Classification.OwnerWindows.maxTurn])
  have no (A : Matrix) (ok : Planar.Phases.B18Actual.PhaseBounds.valid F.phase A) (yes : gate A g=true) : False:=
    (not_lt_of_ge hi) (sound A g yes F.phase ok F.positive cap)
  rcases Bool.or_eq_true_iff.mp priced with weak|strong
  · exact no _ (Lenses.B18Actual.LensWindows.frame_bounds F) weak
  · exact no M good strong

theorem at_table (T : K9.Shell.B18Actual.NineSource.Table V hb fs) (r : Fans.B18Actual.FanChart.Ring) (ws : List Nat) : test fs r ws=false:=
  at_table_using attempt valid_attempt T r ws

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hB : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hB in
theorem original_using (gate : Gate) (sound : ValidGate gate) (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (id : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (bank : Fin 4) : blocksWith gate c R bank=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨matched,charged⟩:=Bool.and_eq_true_iff.mp yes
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let fs:=Directed.B18Actual.TenDirectedRoles.rows C R
  have whole : Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R)=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y:=by
    rw [←T.read]
    unfold Stars.B18Actual.TenStarBudget.region Caps.B18Actual.CapAnnulus.annulus DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.raw
    change C ∪ _=((Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y ∪ _) ∪ _)
    simp only [C,id,Finset.union_assoc]
  change DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits (Directed.B18Actual.TenDirectedRoles.frame R) fs (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R))=true at matched
  rw [whole] at matched
  obtain ⟨net,_⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.physical_mapped M T.P T.ten T.whole hB T.x T.y hm T.pair T.edge (Directed.B18Actual.TenDirectedRoles.frame R) fs matched
  rcases Bool.or_eq_true_iff.mp charged with h123 | h4
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · exact (Bool.eq_false_iff.mp (at_table_using gate sound net R (Directed.B18Actual.TenDirectedRoles.weights (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank bank) C R))) h1
      · exact (Bool.eq_false_iff.mp (at_table_using gate sound net R (Directed.B18Actual.TenDirectedRoles.weightsMirror (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank bank) C R))) h2
    · exact (Bool.eq_false_iff.mp (at_table_using gate sound net R (Directed.B18Actual.TenDirectedRoles.weightsSwap (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank bank) C R))) h3
  · exact (Bool.eq_false_iff.mp (at_table_using gate sound net R (Directed.B18Actual.TenDirectedRoles.weightsMirrorSwap (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOrderedPrices.bank bank) C R))) h4
include hB in
theorem original (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (id : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (bank : Fin 4) : blocks c R bank=false:=
  original_using M T hB attempt valid_attempt hm c id bank
end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected
