module

public import DiskCovering.N29.Lower.B17.K10.ShellWindow
public import DiskCovering.N29.Lower.B17.K10.Zero.JointPoints
public import DiskCovering.N29.Lower.B17.SectorTariff
public import DiskCovering.N29.Lower.B17.RadialChord

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (outer sector)
open Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.ChordWalk B17Unit22.Sector
open Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointRows Geometry.Basic.OrthogonalPhase
open DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped Fin.NatCast
variable {g : Shell → Nat} {r : ℝ}

inductive Rod where
  | outer (j : Slot) (next : Bool)
  | face (j : Face) (k : Fin 3)
  deriving Inhabited

def ends (g : Shell→Nat) : Rod→Nat×Nat
  | .outer j b => (j.val,17+(if b then j+1 else j).val)
  | .face j k => ((witness j).val,(physical (tip (rows g j) k)).val)
def rods := ((List.finRange 17).flatMap fun j=>[Rod.outer j false,.outer j true]) ++
  ((List.finRange 27).flatMap fun j=>(List.finRange 3).map (Rod.face j))
def es (g : Shell→Nat) := rods.map (ends g)
def pt (z : Node→Point) (i : Nat) := z (i:Fin 72)

theorem hand_eq (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (Z : Placement g U) (j : Slot) :
    pt Z.z j.val=U.points j.val := by
  have ids : ∀ j : Slot,(j.val:Fin 72)=hand j:=by decide
  rw [pt,ids];exact Z.hands j

theorem lift (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (Z : Placement g U) : Lift (pt Z.z) U.turn := by
  refine ⟨?_,U.lift.gap,U.lift.period⟩
  intro i
  let j : Slot:=⟨i%17,Nat.mod_lt _ (by decide)⟩
  exact (hand_eq U Z j).trans (U.lift.point _)

theorem paid (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (Z : Placement g U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) :
    ∀ uv∈es g,length (vsub (pt Z.z uv.1) (pt Z.z uv.2))≤(upperBound:ℝ) := by
  intro e h
  obtain ⟨tag,_,rfl⟩:=List.mem_map.mp h
  apply le_trans _ cap
  cases tag with
  | outer j b =>
    let k:=if b then j+1 else j
    change length (vsub (pt Z.z j.val) (pt Z.z (17+k.val)))≤r
    have ids : ∀ j : Slot,((17+j.val:Nat):Fin 72)=physical (O j) := by decide
    have labs : ∀ j : Slot,label (O j)=Central.Classification.SeventeenCentral.Annular.o j:=by decide
    rw [hand_eq,pt,ids,Z.sites,labs]
    exact U.tips j _ (by cases b <;> simp [k,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.touches])
  | face j k =>
    have R:=Z.face_rods j k
    let a:=Z.z (witness j)
    let b:=Z.z (physical (tip (rows g j) k))
    have sq : length (vsub a b)^2≤r^2 := by simpa [a,b,length_sq,sqNorm,sqDist,vsub] using R
    simpa [ends,pt,a,b] using (sq_le_sq₀ (length_nonneg _) hr).mp sq

inductive Proof where
  | chord (legs code : Nat)
  | radial (w : B17Unit22.RadialChord.Witness)
  | sector (row : Nat) (rev : Bool) (t : B17Unit22.Sector.Tariff.Ticket)
  deriving Inhabited
structure Move where
  start : Slot
  steps : Fin 17
  cap : Int
  proof : Proof
  deriving Inhabited
def stop (v : Move) : Slot := v.start+v.steps
def wrapping (v : Move) : Int := if v.start.val+v.steps.val<17 then 0 else 1
def edge (v : Move) : Edge := ⟨v.start.val,(stop v).val,v.cap-Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale*wrapping v⟩
def capBound (v : Move) := (v.cap:ℚ)/Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale

def validOn (bank : Array B17Unit22.Sector.Tariff.Recipe) (rods : List (Nat×Nat)) (v : Move) := match v.proof with
  | .chord k code => decide (cost k≤capBound v) &&
      trace #[code] rods [(v.steps.val,k)] v.start.val (if k=2 then 1 else 65536)
  | .radial w=>decide (B17Unit22.RadialChord.tariff≤capBound v) && B17Unit22.RadialChord.check w rods v.start.val v.steps.val
  | .sector idx rev t=>
    match bank[idx]? with
    | none=>false
    | some s=>decide (s.span=v.steps.val ∧ B17Unit22.Sector.Tariff.final s≤capBound v) &&
      (if rev then B17Unit22.Sector.Tariff.placed s t (reverseEdges (v.start.val+v.steps.val) rods) 0
       else B17Unit22.Sector.Tariff.placed s t rods v.start.val)

def valid (bank : Array B17Unit22.Sector.Tariff.Recipe) (g : Shell→Nat) := validOn bank (es g)

theorem cap_on_graph {pp : Nat→Point} {u : Nat→ℝ} (L : Lift pp u) (graph : List (Nat×Nat))
    (R : ∀ e∈graph,length (vsub (pp e.1) (pp e.2))≤(upperBound:ℝ))
    (disk : ∀ j,sqNorm (pp j)≤1) (bank : Array B17Unit22.Sector.Tariff.Recipe)
    (bankOk : bank.toList.all B17Unit22.Sector.Tariff.checked=true) (v : Move) (ok : validOn bank graph v=true) :
    u (v.start.val+v.steps.val)-u v.start.val≤(capBound v:ℝ) := by
  have non : 0≤(upperBound:ℝ):=by norm_num [upperBound]
  cases h:v.proof with
  | chord k code=>
    simp only [validOn,h,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    have bound:=trace_sound L non le_rfl R [(v.steps.val,k)] v.start.val _ ok.2
    apply le_trans _ (by exact_mod_cast ok.1 : (cost k:ℝ)≤(capBound v:ℝ))
    simpa [spanTotal,costTotal] using bound
  | radial cert=>
    simp only [validOn,h,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
    exact (B17Unit22.RadialChord.sound L cert _ _ _ R ok.2).trans (by exact_mod_cast ok.1)
  | sector idx rev ticket=>
    cases found:bank[idx]? with
    | none=>simp [validOn,h,found] at ok
    | some s=>
      simp only [validOn,h,found,Bool.and_eq_true_iff,decide_eq_true_eq] at ok
      obtain ⟨⟨span,cash⟩,fitted⟩:=ok
      have ck:=List.all_eq_true.mp bankOk s (by simpa using Array.mem_of_getElem? found)
      apply le_trans _ (by exact_mod_cast cash : (B17Unit22.Sector.Tariff.final s:ℝ)≤(capBound v:ℝ))
      cases rev with
      | false=>simpa only [span] using B17Unit22.Sector.Tariff.bound L s ticket graph v.start.val R disk ck fitted
      | true=>
        let o:=v.start.val+v.steps.val
        have body (n : Nat) : sqNorm (reversePoints o pp n)≤1 := by rw [reversePoints,reflect_norm];exact disk _
        have val:=B17Unit22.Sector.Tariff.bound (reversed_lift L o) s ticket _ 0 (reversed_edges o _ R) body ck fitted
        simpa only [span,Nat.zero_add,o,reversed_span L] using val

theorem cap_sound (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (Z : Placement g U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (bank : Array B17Unit22.Sector.Tariff.Recipe) (bankOk : bank.toList.all B17Unit22.Sector.Tariff.checked=true)
    (v : Move) (ok : valid bank g v=true) :
    U.turn (v.start.val+v.steps.val)-U.turn v.start.val≤(capBound v:ℝ) := by
  exact cap_on_graph (lift U Z) (es g) (paid U Z hr cap) (fun i=>Z.inside _) bank bankOk v ok

theorem wrap_id (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (v : Move) :
    U.turn (v.start.val+v.steps.val)=U.turn (stop v).val+(wrapping v:ℝ) := by
  have e : (stop v).val=(v.start.val+v.steps.val)%17:=by simp [stop,Fin.val_add]
  rw [e]
  by_cases h:v.start.val+v.steps.val<17
  · simp [wrapping,h,Nat.mod_eq_of_lt h]
  · have id:v.start.val+v.steps.val=(v.start.val+v.steps.val)%17+17 := by omega
    calc
      U.turn (v.start.val+v.steps.val)=U.turn ((v.start.val+v.steps.val)%17+17) := congrArg U.turn id
      _ = _ := by simp [wrapping,h,U.lift.period]

theorem move_edge (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (Z : Placement g U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (bank : Array B17Unit22.Sector.Tariff.Recipe) (bk : bank.toList.all B17Unit22.Sector.Tariff.checked=true)
    (v : Move) (ok : valid bank g v=true) :
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.delta U (edge v).target-Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.delta U (edge v).source≤((edge v).weight:ℝ) := by
  have bound:=cap_sound U Z hr cap bank bk v ok
  rw [wrap_id] at bound
  dsimp [edge,capBound,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.delta] at bound ⊢
  push_cast at bound ⊢
  norm_num [Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den] at bound ⊢
  linarith only [bound]

def old (g : Shell→Nat) := Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short g) Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
def base (g : Shell→Nat) : List Edge :=
  (List.finRange 17).flatMap fun i=>(List.finRange 17).map fun j=>⟨i.val,j.val,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.get (old g) i j⟩
def matrix (g : Shell→Nat) (moves : List Move) := run (B:=17) (2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) (base g++moves.map edge)

attribute [local irreducible] Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.short in
theorem bounds (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) (Z : Placement g U) (hr : 0≤r) (cap : r≤(Root.cap:ℝ))
    (bank : Array B17Unit22.Sector.Tariff.Recipe) (bk : bank.toList.all B17Unit22.Sector.Tariff.checked=true)
    (moves : List Move) (ok : moves.all (valid bank g)=true) :
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Bounds U (matrix g moves) := by
  have init:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.initial_bound U cap
  have seed : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Bounds U (old g) := Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.pass_bound (g:=g) U cap Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.rounds
  have top (i j : Slot) := calc
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.delta U j.val-Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.delta U i.val ≤ (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.get Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.initial i j:ℝ) := init i j
    _ ≤ ((2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale:Int):ℝ) := by
      exact_mod_cast (by decide : ∀ i j : Slot,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.get Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.initial i j≤2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) i j
  apply DiskCovering.Exact.Root.IntegerDifferenceClosure.sound (2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) _ (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.delta U) top
  intro e mem
  rcases List.mem_append.mp mem with fromBase|fromMove
  · obtain ⟨i,_,h⟩:=List.mem_flatMap.mp fromBase
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp h
    change Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.delta U j.val-Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.delta U i.val≤(Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.get (old g) i j:ℝ)
    exact seed i j
  · obtain ⟨v,h,rfl⟩:=List.mem_map.mp fromMove
    exact move_edge U Z hr cap bank bk v (List.all_eq_true.mp ok _ h)

theorem windows (U : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.Physical g r) {m : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.T} (bound : Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.Bounds U m) (i j : Slot) :
    (Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.lower m i j:ℝ)≤U.turn j.val-U.turn i.val ∧ U.turn j.val-U.turn i.val≤(Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.upper m i j:ℝ) := by
  have lo:=bound j i;have hi:=bound i j
  dsimp only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.delta] at lo hi
  dsimp only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.lower,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.upper];push_cast
  norm_num [Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den] at lo hi ⊢
  constructor <;> linarith only [lo,hi]
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow
