module

public import DiskCovering.N13.Lower.Classification.OrbitTransport
public import DiskCovering.N13.Lower.Energy.CatalogExclusion
public import Std.Data.HashMap.Basic

@[expose] public section

namespace DiskCovering.N13.Lower.Combinatorics.ImageIndex
open Geometry.Basic (length)

open DiskCovering.N13.Lower.Combinatorics.Orbit
open DiskCovering.N13.Lower.Energy.Metric

def faces (ids : List Nat) : List Triple :=
  ids.map fun id => DiskCovering.N13.Lower.Combinatorics.Orbit.triples.getD id (13,13,13)

def family : Nat → List Representative
  | 9 => catalog9
  | 10 => catalog10
  | 11 => catalog11
  | 12 => catalog12
  | _ => []

/-- A flag-normalized key and the actual old vertex names in encounter order. -/
structure Frame where
  key : Nat
  names : Array Nat
  deriving Inhabited

/-- Compiled proposal tables use only 13 labels. The final witness check
below rechecks incidence, so proposal acceleration has no logical role. -/
def rankTable : Array Nat :=
  Array.ofFn fun i : Fin 2197 => Orbit.Flag.rank (i.val/169) ((i.val/13)%13) (i.val%13)

def rankOf (a b c : Nat) : Nat := rankTable.getD (169*a+13*b+c) 286

def rankBit (a b c : Nat) : Nat := 2^(rankOf a b c)

def rankBitTable : Array Nat := rankTable.map fun k => 2^k

def indexedRankBit (a b c : Nat) : Nat :=
  rankBitTable.getD (169*a+13*b+c) (2^286)

@[csimp] theorem rankBit_eq_indexedRankBit : rankBit = indexedRankBit := by
  funext a b c
  simp only [rankBit, indexedRankBit, rankBitTable, rankOf, Array.getD_eq_getD_getElem?,
    Array.getElem?_map]
  cases rankTable[169*a+13*b+c]? <;>
    simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some]

def countNeighborBits (mask : Nat) : Nat :=
  ((List.range 13).filter mask.testBit).length

def neighborCount : Nat → Nat := countNeighborBits

def neighborCounts : Array Nat :=
  Array.ofFn fun i : Fin 8192 => countNeighborBits i.val

def indexedNeighborCount (mask : Nat) : Nat :=
  if h : mask < 8192 then neighborCounts[mask]'(by simpa [neighborCounts] using h)
  else countNeighborBits mask

@[csimp] theorem neighborCount_eq_indexedNeighborCount : neighborCount = indexedNeighborCount := by
  funext mask
  by_cases h : mask < 8192 <;> simp [neighborCount, indexedNeighborCount, neighborCounts, h]

/-- The image keys use binomial coefficients with at most 286 ranks and 15 faces.
An unrestricted input uses the original arithmetic when it exceeds either bound. -/
def subsetBinomials : Array (Array Nat) :=
  Array.ofFn fun n : Fin 287 => Array.ofFn fun k : Fin 16 => n.val.choose k.val

def subsetBinomial (n k : Nat) : Nat :=
  if n < 287 ∧ k < 16 then (subsetBinomials.getD n #[]).getD k 0 else n.choose k

theorem subsetBinomial_eq (n k : Nat) : subsetBinomial n k = n.choose k := by
  by_cases h : n < 287 ∧ k < 16
  · simp [subsetBinomial, subsetBinomials, Array.getD, h]
  · simp [subsetBinomial, h]

def subsetRankIndexed : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, code =>
    let top := Nat.log2 code
    subsetBinomial top (k+1) + subsetRankIndexed k (code ^^^ 2^top)

@[csimp] theorem subsetRank_eq_subsetRankIndexed : Orbit.Flag.subsetRank = subsetRankIndexed := by
  funext k code
  induction k generalizing code with
  | zero => rfl
  | succ k ih => simp only [Orbit.Flag.subsetRank, subsetRankIndexed, subsetBinomial_eq, ih]

structure Adjacency where
  others : Array Nat := Array.replicate 169 0
  neighbors : Array Nat := Array.replicate 13 0

def addEdge (xs : Array Nat) (u v w : Nat) : Array Nat :=
  let e := 13*u+v
  if e < xs.size then xs.set! e (xs.getD e 0 ^^^ (w+1)) else xs

def addNeighbors (xs : Array Nat) (u v w : Nat) : Array Nat :=
  if u < 13 then xs.set! u (xs.getD u 0 ||| 2^v ||| 2^w) else xs

def addTriangle (g : Adjacency) (t : Triple) : Adjacency :=
  let (a,b,c) := t
  let es := addEdge (addEdge g.others a b c) b a c
  let es := addEdge (addEdge es a c b) c a b
  let es := addEdge (addEdge es b c a) c b a
  let ns := addNeighbors (addNeighbors (addNeighbors g.neighbors a b c) b c a) c a b
  ⟨es,ns⟩

structure Walk where
  numbers : Array Nat
  names : Array Nat
  used : Nat
  faceCount : Nat
  queue : List Triple

def startWalk (t : Triple) : Walk :=
  let (a,b,c) := t
  let numbers := (((Array.replicate 13 13).set! a 0).set! b 1).set! c 2
  ⟨numbers,#[a,b,c],rankBit a b c,1,[(a,b,c),(b,c,a),(c,a,b)]⟩

def walk (g : Adjacency) : Nat → Walk → Walk
  | 0, w => w
  | fuel+1, w =>
    match w.queue with
    | [] => w
    | (a,b,c) :: qs =>
      let opposite := g.others.getD (13*a+b) 0 ^^^ (c+1)
      if opposite = 0 then walk g fuel {w with queue := qs}
      else
        let x := opposite-1
        let bit := rankBit a b x
        if x ≥ 13 || w.used &&& bit != 0 then walk g fuel {w with queue := qs}
        else
          let fresh := w.numbers.getD x 13 == 13
          let next := if fresh then w.numbers.set! x w.names.size else w.numbers
          let names := if fresh then w.names.push x else w.names
          walk g fuel ⟨next,names,w.used ||| bit,w.faceCount+1,qs ++ [(b,x,a),(x,a,b)]⟩

def frame (b : Nat) (fs : List Triple) : Option Frame := Id.run do
  if !(fs.all fun t => decide (t.1 < 13 ∧ t.2.1 < 13 ∧ t.2.2 < 13)) then return none
  let g := fs.foldl addTriangle {}
  let colors := ((List.range 13).map (fun u =>
    neighborCount (g.neighbors.getD u 0) +
      (if u < b then 0 else 16))).toArray
  let flags := fs.flatMap Orbit.Flag.orders
  let least := flags.foldl (fun m t => min m (Orbit.Flag.score colors t)) (32^3)
  let mut best : Option (Nat × Array Nat) := none
  for t in flags do
    if Orbit.Flag.score colors t == least then
      let w := walk g (2*fs.length+1) (startWalk t)
      if w.faceCount = fs.length ∧ w.names.size = 13 ∧ w.queue.isEmpty = true then
        let code := fs.foldl (fun value f =>
          value ||| rankBit (w.numbers.getD f.1 13)
            (w.numbers.getD f.2.1 13) (w.numbers.getD f.2.2 13)) 0
        match best with
        | none => best := some (code,w.names)
        | some (previous,_) => if code < previous then best := some (code,w.names)
  return best.map fun p => ⟨Orbit.Flag.subsetRank fs.length p.1,p.2⟩

def positions (names : Array Nat) : Array Nat :=
  (List.range names.size).foldl (fun inv k =>
    let v := names.getD k 13
    if v < 13 then inv.set! v k else inv) (Array.replicate 13 13)

structure Stored where
  index : Nat
  positions : Array Nat
  deriving Inhabited

structure Index (b : Nat) where
  rows : Array Representative
  rows_eq : rows = (family b).toArray
  proposed : Std.HashMap Nat Stored

/-- Only classes that have survived the direct short-chord test reach
this lookup. Each entry is a proposal, independently checked at every hit. -/
def build (b : Nat) : Index b := Id.run do
  let rows := (family b).toArray
  let mut proposals : Std.HashMap Nat Stored := {}
  for i in [:rows.size] do
    let r := rows.getD i default
    if r.kind != 0 then
      if let some f := frame b (decodedFaces b r.faces) then
        proposals := proposals.insert r.keyCode ⟨i,positions f.names⟩
  return ⟨rows,rfl,proposals⟩

structure Witness where
  row : Nat
  start : Nat
  reverse : Bool
  interior : Array Nat
  deriving Inhabited

def propose (b : Nat) (index : Index b) (fs : List Triple) : Option Witness := do
  let target ← frame b fs
  let source ← index.proposed[target.key]?
  let label := fun v => target.names.getD (source.positions.getD v 13) 13
  let start := label 0
  let reverse := label 1 != (start+1)%b
  let interior := ((List.range (13-b)).map (fun i => label (b+i))).toArray
  return ⟨source.index,start,reverse,interior⟩

def Witness.label (w : Witness) (b i : Nat) : Nat :=
  if i < b then Classification.OrbitTransport.dihedralOwner b w.start w.reverse i else w.interior.getD (i-b) 13

def innerPermutation (b : Nat) (w : Witness) : Bool :=
  (w.interior.size == 13-b) && (List.range (13-b)).all
    (fun i => w.interior.any fun x => x == b+i)

def checkWitness (b : Nat) (old : List Triple) (w : Witness) (r : Representative) : Bool :=
  (decide (w.start < b) && innerPermutation b w) &&
    (decodedFaces b r.faces).all
      (fun f => decide (Classification.OrbitTransport.relabeledFace (w.label b) f ∈ old))

def check (b : Nat) (index : Index b) (ids : List Nat) : Bool :=
  let old := faces ids
  match propose b index old with
  | none => false
  | some w =>
    match index.rows[w.row]? with
    | none => false
    | some r => checkWitness b old w r

theorem belongs {b : Nat} {index : Index b} {i : Nat} {r : Representative}
    (hr : index.rows[i]? = some r) : r ∈ family b := by
  rw [index.rows_eq] at hr
  exact List.mem_iff_getElem?.mpr ⟨i,by simpa using hr⟩

theorem accepted_witness {b : Nat} {index : Index b} {ids : List Nat}
    (h : check b index ids = true) :
    ∃ w r, r ∈ family b ∧ w.start < b ∧ innerPermutation b w = true ∧
      ∀ f ∈ decodedFaces b r.faces, Classification.OrbitTransport.relabeledFace (w.label b) f ∈ faces ids := by
  cases hp : propose b index (faces ids) with
  | none => simp [check,hp] at h
  | some w =>
    cases hr : index.rows[w.row]? with
    | none => simp [check,hp,hr] at h
    | some r =>
      have hw : checkWitness b (faces ids) w r = true := by simpa only [check,hp,hr] using h
      unfold checkWitness at hw
      obtain ⟨hwi,hfs⟩ := Bool.and_eq_true_iff.mp hw
      obtain ⟨hc,hi⟩ := Bool.and_eq_true_iff.mp hwi
      exact ⟨w,r,belongs hr,of_decide_eq_true hc,hi,
        fun f hf => of_decide_eq_true (List.all_eq_true.mp hfs f hf)⟩

theorem exclude {b : Nat} {index : Index b} {ids : List Nat}
    (hfamily : b=9 ∨ b=10 ∨ b=11 ∨ b=12) (h : check b index ids = true)
    (P : Physical b (faces ids)) (hs : P.rho < radius) : False := by
  obtain ⟨w,r,hr,hstart,_,hface⟩ := accepted_witness h
  let start : Fin b := ⟨w.start,hstart⟩
  have hboundary (i : Nat) (hi : i < b) :
      w.label b i = Classification.OrbitTransport.dihedralOwner b start.val w.reverse i := by
    simp [Witness.label,hi,start]
  let Q := Classification.OrbitTransport.transport P start w.reverse (w.label b) hboundary hface
  have hsmall : Q.rho < radius := hs
  rcases hfamily with rfl | rfl | rfl | rfl
  · exact exclude_family9 r hr Q hsmall
  · exact exclude_family10 r hr Q hsmall
  · exact exclude_family11 r hr Q hsmall
  · exact exclude_family12 r hr Q hsmall

end DiskCovering.N13.Lower.Combinatorics.ImageIndex
