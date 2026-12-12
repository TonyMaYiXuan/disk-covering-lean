module

public import DiskCovering.N29.Lower.Residual.Bridge.PriceGeometry
public import DiskCovering.N29.Lower.Residual.Bridge.RealData
public import DiskCovering.N29.Lower.Residual.Bridge.RingPricing

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank
open DiskCovering.N29.Lower.Residual.Receiver (ordered_phases)
open Geometry.Basic (length)
open DiskCovering.Energy.Graph (weightedEnergy)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph
open scoped BigOperators Classical
noncomputable section

abbrev Id := Fin 8204
abbrev Triple := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site×DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site×DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site
abbrev Table := Vector Triple 28
abbrev Weights := Vector ℕ 118

def index := (Exact.Certificate.PackedData.decode indexRaw).getD #[]
def key (i : Id) := (index.getD (2*i.val) (-1)).toNat
def wordAt (i : Id) (j : Run) := (key i/18^(10-j.val))%18
def ref (i : Id) := index.getD (2*i.val+1) (-2)
def prices (i : Id) : Weights :=
  let n := (ref i).toNat
  let a := ((blocks[n/32]?).bind Exact.Certificate.PackedData.decode).getD #[]
  Vector.ofFn (fun j => (a.getD (118*(n%32)+j.val) 0).toNat)
@[noinline] def decodedPrices : Array (Thunk (Array Int)) :=
  blocks.map fun b => ⟨fun _ => (Exact.Certificate.PackedData.decode b).getD #[]⟩

@[no_expose] def pricesArray (i : Id) : Weights :=
  let n := (ref i).toNat
  let a := (decodedPrices[n/32]?.map Thunk.get).getD #[]
  Vector.ofFn (fun j => (a.getD (118*(n%32)+j.val) 0).toNat)

attribute [local irreducible] blocks ref in
@[csimp] theorem prices_eq_array : prices = pricesArray := by
  funext i
  simp only [prices, pricesArray, decodedPrices, Array.getElem?_map, Option.map_map]
  cases blocks[(ref i).toNat/32]? <;> rfl

def row (t : Triple) : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site := {t.1,t.2.1,t.2.2}
def triples (g : Run→ℕ) : List Triple :=
  let F := centers g
  (List.finRange 27).flatMap fun a => (List.finRange 27).flatMap fun b =>
    if a<b then (List.finRange 27).filterMap fun c => if b<c ∧ row (a,b,c)∈F then some (a,b,c) else none
    else []
def table (g : Run→ℕ) : Table :=
  let a := (triples g).toArray
  Vector.ofFn (fun j => a.getD j.val (0,0,0))
def edge (t : Table) (e : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.E) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node×DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node :=
  if h : e.val<84 then
    let f : Fin 28 := ⟨e.val/3,by omega⟩
    let a := t.get f
    (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site (if e.val%3=0 then a.1 else if e.val%3=1 then a.2.1 else a.2.2),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.witness f)
  else
    let i : Slot := ⟨(e.val-84)/2,by omega⟩
    (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (if (e.val-84)%2=0 then i else i+1)),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor i)
def money (w : Weights) (e : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.E) : ℤ := (w.get e*DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.scale:ℕ)
def pivots := (List.range 55).reverse.map (·+17)
private abbrev GraphRows := Vector (Vector ℤ 72) 72

private def addWeight (rows : GraphRows) (u v : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node) (w : ℤ) : GraphRows :=
  rows.set u.val ((rows.get u).set v.val ((rows.get u).get v + w) v.isLt) u.isLt

private theorem get_addWeight (rows : GraphRows) (u v i j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node) (w : ℤ) :
    ((addWeight rows u v w).get i).get j =
      (rows.get i).get j + (if u = i ∧ v = j then w else 0) := by
  change (addWeight rows u v w)[i.val][j.val] =
    rows[i.val][j.val] + (if u = i ∧ v = j then w else 0)
  by_cases hu : u = i
  · subst i
    by_cases hv : v = j
    · subst j
      simp [addWeight]
      rfl
    · have hv' : v.val ≠ j.val := fun eq => hv (Fin.ext eq)
      simp [addWeight, hv, hv']
      rfl
  · have hu' : u.val ≠ i.val := fun eq => hu (Fin.ext eq)
    simp [addWeight, hu, hu']

private def graphRows {E : Type} (es : List E) (edge : E → DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node)
    (weight : E → ℤ) (rows : GraphRows) : GraphRows :=
  es.foldl (fun m e =>
    let (u, v) := edge e
    if u = v then m else addWeight (addWeight m u v (weight e)) v u (weight e)) rows

private theorem graphRows_get {E : Type} (es : List E) (edge : E → DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node)
    (weight : E → ℤ) (rows : GraphRows) (i j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node) :
    ((graphRows es edge weight rows).get i).get j = (rows.get i).get j +
      (es.map fun e =>
        if (edge e).1 ≠ (edge e).2 then
          (if (edge e).1 = i ∧ (edge e).2 = j then weight e else 0) +
          (if (edge e).1 = j ∧ (edge e).2 = i then weight e else 0)
        else 0).sum := by
  induction es generalizing rows with
  | nil => simp [graphRows]
  | cons e es ih =>
    rw [graphRows, List.foldl_cons, ←graphRows, ih]
    rcases h : edge e with ⟨u, v⟩
    by_cases eq : u = v
    · simp [h, eq]
    · simp only [h, eq, ite_false, Ne, not_false_eq_true, ite_true,
        get_addWeight, List.map_cons, List.sum_cons]
      simp only [and_comm (a := v = i) (b := u = j), add_assoc]

private def sparseTable {E : Type} (es : List E) (edge : E → DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node) (weight : E → ℤ) :=
  let rows := graphRows es edge weight (Vector.replicate 72 (Vector.replicate 72 0))
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (fun i j => (rows.get i).get j)

private theorem sparseTable_eq {E : Type} [DecidableEq E] [Fintype E] (es : List E)
    (nodup : es.Nodup) (all : es.toFinset = Finset.univ)
    (edge : E → DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node × DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node) (weight : E → ℤ) :
    sparseTable es edge weight = DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.graph edge weight) := by
  unfold sparseTable
  apply congrArg DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix
  funext i j
  rw [graphRows_get, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.graph, ←all, List.sum_toFinset _ nodup]
  simp [Vector.get]

def input (t : Table) (w : Weights) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.graph (edge t) (money w))
@[no_expose] def inputSparse (t : Table) (w : Weights) :=
  sparseTable (List.finRange 118) (edge t) (money w)

@[csimp] theorem input_eq_sparse : input = inputSparse := by
  funext t w
  exact (sparseTable_eq _ (List.nodup_finRange _) (by ext e; simp) _ _).symm

def terminal (t : Table) (w : Weights) := (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=72) pivots (input t w)).getD #[]
def terminalLocal (t : Table) (w : Weights) :=
  (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal (n:=72) 55 pivots (input t w)).getD #[]

@[csimp] theorem terminal_eq_local : terminal = terminalLocal := by
  funext t w
  simp only [terminal, terminalLocal, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal_eq, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached_eq]

def keep (a : Array (Array ℤ)) (p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair) :=
  if p.1<p.2 then (a.getD p.1.val #[]).getD p.2.val 0 else 0
def limit (w : Weights) : ℚ := (∑ e : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.E,(money w e:ℚ))*Root.cap^2
def outputTable (a : Array (Array ℤ)) :=
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.graph DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.boundary (keep a))

@[no_expose] def outputSparse (a : Array (Array ℤ)) :=
  sparseTable ((List.finRange 17).product (List.finRange 17)) DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.boundary (keep a)

@[csimp] theorem output_eq_sparse : outputTable = outputSparse := by
  funext a
  exact (sparseTable_eq _
    ((List.nodup_finRange _).product (List.nodup_finRange _))
    (by ext p; rcases p with ⟨i,j⟩; simp) _ _).symm

def cert (t : Table) (w : Weights) (a : Array (Array ℤ)) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 72 where
  boundary := 17
  pivots := pivots
  input := input t w
  output := outputTable a
def checked (i : Id) : Bool :=
  let g := wordAt i
  let t := table g
  let w := prices i
  let a := terminal t w
  decide (0≤ref i ∧ ref i<5926 ∧ (triples g).length=28 ∧ ∀ j,row (t.get j)∈centers g) &&
  (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 55 (cert t w a) &&
    (decide (∀ p, 0≤keep a p) && DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.quadraticCheck (keep a) (limit w)))

@[no_expose] def checkedSingleReplay (i : Id) : Bool :=
  let g := wordAt i
  let t := table g
  let w := pricesArray i
  let src := inputSparse t w
  let replay := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal (n:=72) 55 pivots src
  let a := replay.getD #[]
  let out := outputSparse a
  decide (0≤ref i ∧ ref i<5926 ∧ (triples g).length=28 ∧ ∀ j,row (t.get j)∈centers g) &&
  (((decide (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape 72 src ∧ DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableShape 72 out ∧
      DiskCovering.N29.Lower.Energy.SignedRoundedSchur.WellFormed (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n:=72) src) ∧ 17 ≤ 72) &&
      decide (replay = some out)) &&
    decide (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Supported 17 (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView (n:=72) out))) &&
    (decide (∀ p, 0≤keep a p) && DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.quadraticCheckInt (keep a) (limit w)))

attribute [local irreducible] input outputTable table prices pivots in
@[csimp] theorem checked_eq_single_replay : checked = checkedSingleReplay := by
  funext i
  simp only [checked, checkedSingleReplay, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal, cert, terminal,
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal_eq, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached_eq, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.quadraticCheck_eq_int, prices_eq_array, input_eq_sparse, output_eq_sparse]

private def place {g : Run→ℕ} {r : ℝ} (B : ChargePlacement g r) (w : Fin 28→Point) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Node) :=
  if h : k.val<17 then B.anchor ⟨k.val,h⟩ else if h' : k.val<44 then B.center ⟨k.val-17,by omega⟩
  else w ⟨k.val-44,by omega⟩

/-- The positive rod network bound on a physically realized bridge, for an arbitrary
retained price vector and its checked 55-site elimination. -/
theorem network_budget {g : Run→ℕ} {r : ℝ} (B : ChargePlacement g r) (t : Table) (w : Weights)
    (a : Array (Array ℤ)) (orig : ∀ j,row (t.get j)∈centers g)
    (net : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 55 (cert t w a)=true) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) :
    (∑ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,(keep a p:ℝ)*sqDist (B.anchor p.1) (B.anchor p.2))≤(limit w:ℝ) := by
  have each (j : Fin 28) := B.face (row (t.get j)) (orig j)
  choose p cost using each
  let z := place B p
  have qa (i) : z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor i)=B.anchor i := by simp [z,place,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor,i.isLt]
  have cen (i) : z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site i)=B.center i := by
    have small : 17+i.val < 44 := by omega
    have large : ¬17+i.val < 17 := by omega
    simp [z,place,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site,small,large]
  have wit (i) : z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.witness i)=p i := by
    have first : ¬44+i.val < 17 := by omega
    have second : ¬44+i.val < 44 := by omega
    simp [z,place,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.witness,first,second]
  have rods (e : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.E) : sqDist (z (edge t e).1) (z (edge t e).2)≤r^2 := by
    unfold edge
    split
    · rename_i h
      let f : Fin 28 := ⟨e.val/3,by omega⟩
      let a := t.get f
      let j := if e.val%3=0 then a.1 else if e.val%3=1 then a.2.1 else a.2.2
      change sqDist (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site j)) (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.witness f)) ≤ r^2
      rw [cen,wit]
      apply cost f
      dsimp only [j]
      split_ifs <;> simp [row,a]
    · rename_i h
      let i : Slot := ⟨(e.val-84)/2,by omega⟩
      change sqDist (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.site (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (if (e.val-84)%2=0 then i else i+1)))) (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor i)) ≤ r^2
      rw [cen,qa]
      split_ifs
      · exact (B.seam i).1
      · exact (B.seam i).2
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at net
  have cut := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (cert t w a) net z z (fun _ _ => rfl)
  have bound : weightedEnergy DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.boundary (fun p => (keep a p:ℝ)) z≤weightedEnergy (edge t) (fun e => (money w e:ℝ)) z := by
    simpa only [cert,input,outputTable,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.graph_cast,networkEnergy_edgeNetwork] using cut
  have pay : weightedEnergy (edge t) (fun e => (money w e:ℝ)) z≤(limit w:ℝ) := by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    apply mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ hr hu 2))
    unfold money;positivity
  have upper := bound.trans pay
  change (∑ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,(keep a p:ℝ)*sqDist (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor p.1)) (z (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.anchor p.2)))≤_ at upper
  simp only [qa] at upper
  exact upper

attribute [local irreducible] terminal prices table cert in
set_option maxHeartbeats 250000 in
theorem exclude {g : Run→ℕ} {r : ℝ} (B : ChargePlacement g r) (id : Id) (same : g=wordAt id)
    (ok : checked id=true) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : False := by
  subst g
  let g := wordAt id
  let t := table g
  let w := prices id
  let a := terminal t w
  simp only [checked, Bool.and_eq_true] at ok
  obtain ⟨src, net, nonnegative, priced⟩ := ok
  have orig := (of_decide_eq_true src).2.2.2
  have pos := of_decide_eq_true nonnegative
  have coeff := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.quadraticCheck_sound (keep a) (limit w) priced
  obtain ⟨base,phase⟩ := ordered_phases B.order
  have lo := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.whole_circle (keep a) (limit w) pos (fun p hp => by simp [keep,hp]) coeff
    B.order.degree_one (fun i => ⟨B.order.nonnegative i,B.order.capped i⟩) B.anchor phase
  exact lo.not_ge (network_budget B t w a orig net hr hu)

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank
