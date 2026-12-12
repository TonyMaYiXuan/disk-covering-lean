module

public import DiskCovering.N29.Lower.B17.K10.WordPatchBank
public import DiskCovering.N29.Lower.B17.VariableLedger
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric
open Geometry.Basic (length sqNorm vsub)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondMetric B17Unit22.VariableRadius B17Unit22.ChordWalk B17Unit22.SwitchMatrix
open scoped Classical

abbrev Node:=B17Unit22.VariableRadius.Station
structure Hop where
  target : Node
  path : List Nat
  cap : ℚ
  carry : Int
  price : ℚ
  anchor : Bool
  deriving Inhabited
structure Recipe where
  sites : List Node
  path : List Hop
  deriving Inhabited

def use (a : Node) (b : Hop) : B17Unit22.VariableRadius.Edge:=⟨a,b.target,b.path,b.cap,b.carry,b.price⟩
def arcs (R : Recipe) := R.sites.zip R.path

def hand (x : Node) := decide (x.grade=0 ∧ x.reference=x.key ∧ x.key<17 ∧ x.allowance=0)
def outer (g : List DiskCovering.Exact.Root.IntegerDifferenceClosure.Edge) (a : Node) (b : Hop) :=
  hand a && hand b.target && g.any (fun e=>decide (e.source=a.key ∧ e.target=b.target.key ∧ (e.weight:ℚ)≤1000000000*b.price))

def check (w : Central.Classification.SeventeenCentral.SourceRods.Word) (book : List B17Unit22.VariableRadius.Ledger.Tariff) (R : Recipe) :=
  let G:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w
  let g:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank
  decide (R.sites.Perm (R.path.map Hop.target) ∧ R.sites.length=R.path.length ∧ (R.path.map Hop.price).sum<0) &&
    (arcs R).all (fun (a,b)=>if b.anchor then outer g a b else B17Unit22.VariableRadius.Ledger.edge book G (use a b))

noncomputable section
attribute [local irreducible] DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network in
set_option maxRecDepth 1600 in
structure Realization (w : Central.Classification.SeventeenCentral.SourceRods.Word) where
  graph : B17Unit22.VariableRadius.Original (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w)
  fee : ∀ e : DiskCovering.Exact.Root.IntegerDifferenceClosure.Edge, e∈DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank →
    1000000000*graph.phase e.target-1000000000*graph.phase e.source≤(e.weight:ℝ)

theorem realized {p : Nat→Point} {g : Fin 17→ℝ} {r : ℝ} {w : Central.Classification.SeventeenCentral.SourceRods.Word}
    (winds : PhysicalGaps p g) (hr : 0≤r) (cap : r≤(upperBound:ℝ)) (disk : ∀ i,sqNorm (p i)≤1)
    (bound : ∀ e∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w),length (vsub (p e.1) (p e.2))≤r) : Nonempty (Realization w):=by
  obtain ⟨u,L⟩:=lift_of_gaps winds
  let M : B17Unit22.VariableRadius.Original (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w):=⟨p,u,L,fun e m=>(bound e (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.mem_rods.mp m)).trans cap⟩
  exact ⟨⟨M,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network_bound w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.verified L hr cap disk bound⟩⟩

private theorem anchor_angle {w : Central.Classification.SeventeenCentral.SourceRods.Word} (M : Realization w) {x : Node} (ok : hand x=true) :
    B17Unit22.VariableRadius.angle M.graph x=M.graph.phase x.key:=by
  obtain ⟨grade,ref,lt,fee⟩:=of_decide_eq_true ok
  have pin : B17Unit22.VariableRadius.anchorTest (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w) x=true:=by simp [B17Unit22.VariableRadius.anchorTest,grade,ref,fee,Nat.mod_eq_of_lt lt]
  have angle:=(B17Unit22.VariableRadius.angle_spec M.graph x pin).2
  rw [ref,fee] at angle
  have z : |B17Unit22.VariableRadius.angle M.graph x-M.graph.phase x.key|≤0:=by simpa using angle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp z)

private theorem step {w : Central.Classification.SeventeenCentral.SourceRods.Word} (M : Realization w) (book : List B17Unit22.VariableRadius.Ledger.Tariff)
    (valid : book.all B17Unit22.VariableRadius.Ledger.good=true) (a : Node) (b : Hop)
    (ok : (if b.anchor then outer (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.network w DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.bank) a b else
      B17Unit22.VariableRadius.Ledger.edge book (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches.rods w) (use a b))=true) :
    B17Unit22.VariableRadius.angle M.graph b.target-B17Unit22.VariableRadius.angle M.graph a≤(b.price:ℝ):=by
  by_cases yes:b.anchor=true
  · rw [ite_eq_left yes] at ok
    obtain ⟨hands,mem⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp hands
    obtain ⟨e,hit,addr⟩:=List.any_eq_true.mp mem
    obtain ⟨src,dst,fee⟩:=of_decide_eq_true addr
    have obs:=M.fee e hit
    rw [src,dst] at obs
    rw [anchor_angle M r,anchor_angle M l]
    have actual:(e.weight:ℝ)≤1000000000*(b.price:ℝ):=by exact_mod_cast fee
    linarith only [obs,actual]
  · rw [ite_eq_right yes] at ok
    exact B17Unit22.VariableRadius.edge_sound M.graph _ (B17Unit22.VariableRadius.Ledger.edge_sound valid ok)

theorem excluded {w : Central.Classification.SeventeenCentral.SourceRods.Word} (M : Realization w) (book : List B17Unit22.VariableRadius.Ledger.Tariff)
    (valid : book.all B17Unit22.VariableRadius.Ledger.good=true) (R : Recipe) (ok : check w book R=true) : False:=by
  obtain ⟨terms,all⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨perm,size,negative⟩:=of_decide_eq_true terms
  have sumBound (xs : List Node) (ys : List Hop) (same : xs.length=ys.length)
      (pay : ∀ v∈xs.zip ys,B17Unit22.VariableRadius.angle M.graph v.2.target-B17Unit22.VariableRadius.angle M.graph v.1≤(v.2.price:ℝ)) :
      ((ys.map Hop.target).map (B17Unit22.VariableRadius.angle M.graph)).sum≤(xs.map (B17Unit22.VariableRadius.angle M.graph)).sum+((ys.map Hop.price).sum:ℚ):=by
    induction xs generalizing ys with
    | nil=>cases ys <;> simp_all
    | cons x xs ih=>
      cases ys with
      | nil=>simp at same
      | cons y ys=>
        have first:=pay (x,y) (by simp)
        have later:=ih ys (by simpa using same) (fun v m=>pay v (by simp [m]))
        simp only [List.map_cons,List.sum_cons,Rat.cast_add]
        linarith only [first,later]
  have bound:=sumBound R.sites R.path size (fun v m=>step M book valid v.1 v.2 (List.all_eq_true.mp all v m))
  rw [(perm.map (B17Unit22.VariableRadius.angle M.graph)).sum_eq] at bound
  have neg:(((R.path.map Hop.price).sum:ℚ):ℝ)<0:=by exact_mod_cast negative
  linarith only [bound,neg]
end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.VariableRadius

abbrev StreamCursor := Array Int × Nat

def readNat (c : StreamCursor) : Option (Nat × StreamCursor) :=
  if h : c.2 < c.1.size then some ((c.1[c.2]).toNat, (c.1, c.2 + 1)) else none

def readInt (c : StreamCursor) : Option (Int × StreamCursor) :=
  if h : c.2 < c.1.size then some (c.1[c.2], (c.1, c.2 + 1)) else none

def readListAux {α : Type} (r : StreamCursor → Option (α × StreamCursor)) :
    Nat → StreamCursor → List α → Option (List α × StreamCursor)
  | 0, c, acc => some (acc.reverse, c)
  | n + 1, c, acc => do
    let (x, c) ← r c
    readListAux r n c (x :: acc)

def readList {α : Type} (r : StreamCursor → Option (α × StreamCursor)) (c : StreamCursor) :
    Option (List α × StreamCursor) := do
  let (n, c) ← readNat c
  readListAux r n c []

def parse {α : Type} (p : DiskCovering.Exact.Certificate.CompactStream.Payload)
    (r : StreamCursor → Option (α × StreamCursor)) : Option α := do
  let xs ← p.decode
  let (v, _) ← r (xs, 0)
  some v

def readNode (c : StreamCursor) : Option (Node × StreamCursor) := do
  let (key, c) ← readNat c
  let (ref, c) ← readNat c
  let (grade, c) ← readNat c
  let (fee, c) ← readNat c
  let (path, c) ← readList readNat c
  return (⟨key, ref, grade, path, (fee : ℚ) / 1000000⟩, c)

def readLine (c : StreamCursor) : Option ((Node × (Bool × ℚ × Int × ℚ × List Nat)) × StreamCursor) := do
  let (v, c) ← readNode c
  let (a, c) ← readNat c
  let (tau, c) ← readNat c
  let (carry, c) ← readInt c
  let (fee, c) ← readInt c
  let (path, c) ← readList readNat c
  return ((v, decide (a = 1), (tau : ℚ) / 1000000, carry, (fee : ℚ) / 1000000, path), c)

def readRecipe (c : StreamCursor) : Option (Recipe × StreamCursor) := do
  let (lines, c) ← readList readLine c
  let sites := lines.map Prod.fst
  let hops := (lines.map Prod.snd).zipWith (fun (b, t, k, p, l) v => (⟨v, l, t, k, p, b⟩ : Hop)) (sites.rotate 1)
  return (⟨sites, hops⟩, c)

def recipes (p : DiskCovering.Exact.Certificate.CompactStream.Payload) : List Recipe :=
  (parse p (readList readRecipe)).getD []
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource.Metric
