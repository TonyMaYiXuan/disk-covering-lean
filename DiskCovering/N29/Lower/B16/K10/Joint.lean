module

public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.N29.Root.Input
public import DiskCovering.N29.Lower.B16.Winding

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge

@[expose] public section

/-! The actual ten-shell Schur forms use the first sixteen nodes for unit boundary
anchors. Each remaining slot names an original center, triangle witness or seam.
The sign of an equality price is absorbed in its form before multiplication. -/
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint
open DiskCovering.N29.Lower.Classification (cycleNext)
open Geometry.Basic (cross dot length sqNorm)

open DiskCovering.Exact.Certificate.CompactStream Energy.Schur.Exact.HermitianSchur
open scoped BigOperators
abbrev Node := Fin 96
abbrev Form := Terms 96

structure Group where
  terms : Form
  cap : ℚ

structure Leg where
  a : Node
  b : Node
  costSq : ℚ
  price : Nat

structure Row where
  kind : Nat
  word : List Nat
  tag : List Nat
  nodes : Nat
  denominator : Nat
  legs : List Leg
  diagonal : Array Int
  groups : List (Group × Nat)

def readQ : Reader ℚ := fun c => do
  let (a,c) ← readInt c
  let (d,c) ← readNat c
  guard (0 < d)
  return ((a : ℚ) / d,c)

def readNode : Reader Node := fun c => do
  let (a,c) ← readNat c
  if h : a < 96 then return (⟨a,h⟩,c) else none

def readTerm : Reader (ℚ × Atom 96) := fun c => do
  let (k,c) ← readNat c
  let (a,c) ← readNode c
  let (b,c) ← readNode c
  let (q,c) ← readQ c
  let atom : Atom 96 ← match k with
    | 0 => if a = b then some (.norm a) else none
    | 1 => if a ≠ b then some (.rod a b) else none
    | 2 => if a ≠ b then some (.cross a b) else none
    | _ => none
  return ((q,atom),c)

def readGroup : Reader Group := fun c => do
  let (q,c) ← readQ c
  let (ts,c) ← readList readTerm c
  return (⟨ts,q⟩,c)

def readLeg : Reader Leg := fun c => do
  let (a,c) ← readNode c
  let (b,c) ← readNode c
  let (q,c) ← readQ c
  let (w,c) ← readNat c
  guard (a ≠ b ∧ 0 < q ∧ 0 < w)
  return (⟨a,b,q,w⟩,c)

def readPaid (groups : Array Group) : Reader (Group × Nat) := fun c => do
  let (id,c) ← readNat c
  let (w,c) ← readNat c
  let g ← groups[id]?
  guard (0 < w)
  return ((g,w),c)

def readRow (groups : Array Group) : Reader Row := fun c => do
  let (k,c) ← readNat c
  let (word,c) ← readList readNat c
  let (tag,c) ← readList readNat c
  let (n,c) ← readNat c
  let (den,c) ← readNat c
  guard (k < 10 ∧ 0 < word.length ∧ word.length ≤ 10 ∧ word.sum ≤ 16 ∧
    (k ≥ 2 → word.length = 10 ∧ word.sum = 16) ∧ 16 ≤ n ∧ n ≤ 96 ∧ 0 < den)
  let (rods,c) ← readList readLeg c
  let (diag,c) ← readMany readInt 16 c
  let (fees,c) ← readList (readPaid groups) c
  return (⟨k, word, tag, n, den, rods, diag.toArray, fees⟩,c)

def readRows : Reader (List Row) := fun c => do
  let (groups,c) ← readArray readGroup c
  readList (readRow groups) c

structure Ticket where
  terms : Form
  rate : ℚ
  fixed : ℚ
  price : Nat

def legTicket (s : Leg) : Ticket := ⟨[(1,.rod s.a s.b)],s.costSq,0,s.price⟩
def anchor (i : Fin 16) : Node := i.castAdd 80
def unitTicket (d : Array Int) (i : Fin 16) : Ticket :=
  let q : ℚ := d.getD i.val 0
  ⟨[(q,.norm (anchor i))],0,q,1⟩
def groupTicket (g : Group × Nat) : Ticket := ⟨g.1.terms,g.1.cap,0,g.2⟩
def Row.tickets (row : Row) : List Ticket := (row.legs.map legTicket ++
  (List.finRange 16).map (unitTicket row.diagonal)) ++ row.groups.map groupTicket

def scaled (w : Nat) (ts : Form) : Form := ts.map fun t => ((w:ℚ)*t.1,t.2)
def form : List Ticket → Form
  | [] => []
  | t :: ts => scaled t.price t.terms ++ form ts

def rate : List Ticket → ℚ
  | [] => 0
  | t :: ts => t.price * t.rate + rate ts

def fixed : List Ticket → ℚ
  | [] => 0
  | t :: ts => t.price * t.fixed + fixed ts

def windingTerm (i : Fin 16) : Form :=
  let a := anchor i
  let b := anchor (cycleNext (cycleNext i))
  [(DiskCovering.N29.Lower.B16.Classification.SixteenWind.diagonal,.norm a),(DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart,.norm a),
   (DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart,.norm b),(-DiskCovering.N29.Lower.B16.Classification.SixteenWind.realPart,.rod a b),
   (-2*DiskCovering.N29.Lower.B16.Classification.SixteenWind.imagPart,.cross a b)]

def winding : Form := (List.finRange 16).flatMap windingTerm

def hasWinding (row : Row) : Bool :=
  match row.groups with
  | [] => false
  | g :: _ => decide (g.1.terms = winding ∧ g.1.cap = 0 ∧ g.2 = row.denominator)

def checkRow (row : Row) : Bool :=
  let ts := row.tickets
  hasWinding row && (decide (0 ≤ rate ts ∧ Root.cap^2 * rate ts + fixed ts < 0) && Energy.Schur.Exact.HermitianSchur.check (form ts))

def checkBlock (payload : Payload) (count : Nat) : Bool :=
  match parse payload readRows with
  | none => false
  | some rows => decide (rows.length = count) && rows.all checkRow

noncomputable section

private theorem eval_append (z : Node → Point) (xs ys : Form) :
    eval z (xs ++ ys) = eval z xs + eval z ys := by
  induction xs with
  | nil => simp [eval]
  | cons h xs ih => obtain ⟨q,a⟩ := h; simp [eval,ih,add_assoc]

theorem winding_value (z : Node → Point) : eval z winding = DiskCovering.N29.Lower.B16.Classification.SixteenWind.form (z ∘ anchor) := by
  have add (l : List (Fin 16)) : eval z (l.flatMap windingTerm) = (l.map (fun i => eval z (windingTerm i))).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [eval_append,ih]
  rw [winding,add]
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  unfold DiskCovering.N29.Lower.B16.Classification.SixteenWind.form
  apply Finset.sum_congr rfl
  intro i _
  simp [windingTerm,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,Function.comp_apply,Rat.cast_mul,sqNorm,sqDist,dot]; ring

private theorem eval_scaled (z : Node → Point) (w : Nat) (ts : Form) :
    eval z (scaled w ts) = (w:ℝ) * eval z ts := by
  induction ts with
  | nil => simp [scaled,eval]
  | cons p ts ih =>
    obtain ⟨q,a⟩ := p
    change (((w:ℚ)*q:ℚ):ℝ)*a.eval z + eval z (scaled w ts) = (w:ℝ)*((q:ℝ)*a.eval z + eval z ts)
    rw [ih,Rat.cast_mul,Rat.cast_natCast]; ring

private theorem account (z : Node → Point) (r : ℝ) (ts : List Ticket)
    (bounds : ∀ t ∈ ts, eval z t.terms ≤ (t.rate:ℝ)*r^2 + t.fixed) :
    eval z (form ts) ≤ (rate ts:ℝ)*r^2 + fixed ts := by
  induction ts with
  | nil => simp [form,rate,fixed,eval]
  | cons t ts ih =>
    have head := mul_le_mul_of_nonneg_left (bounds t (by simp)) (show 0 ≤ (t.price:ℝ) by positivity)
    have tail := ih (fun s h => bounds s (List.mem_cons_of_mem _ h))
    simp only [form,eval_append,eval_scaled,rate,fixed,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast]
    linarith only [head,tail]

/-- A placement names physical endpoints of each priced rod, sixteen true boundary
anchors, and the actual annular or central signed forms used by this row. -/
structure Placement (row : Row) (z : Node → Point) (r : ℝ) : Prop where
  rods : ∀ s ∈ row.legs, sqDist (z s.a) (z s.b) ≤ (s.costSq:ℝ)*r^2
  units : ∀ i : Fin 16, sqNorm (z (anchor i)) = 1
  wind : DiskCovering.N29.Lower.B16.Classification.SixteenWind.form (z ∘ anchor) ≤ 0
  groups : ∀ g ∈ row.groups.tail, eval z g.1.terms ≤ (g.1.cap:ℝ)*r^2

theorem exclude (row : Row) {z : Node → Point} {r : ℝ} (hr : 0 ≤ r)
    (cap : r ≤ (Root.cap:ℝ)) (geometry : Placement row z r) (ok : checkRow row = true) : False := by
  obtain ⟨wind,costOk⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨money,psd⟩ := Bool.and_eq_true_iff.mp costOk
  have cash : 0 ≤ rate row.tickets ∧ Root.cap^2 * rate row.tickets + fixed row.tickets < 0 :=
    of_decide_eq_true money
  have nonneg := check_sound (form row.tickets) psd z
  have bound := account z r row.tickets (by
    intro t mem
    rcases List.mem_append.mp mem with h | h
    · rcases List.mem_append.mp h with leg | unit
      · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp leg
        simpa [legTicket,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using geometry.rods s hs
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp unit
        simp [unitTicket,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,geometry.units]
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
      cases he : row.groups with
      | nil => simp [he] at hg
      | cons first rest =>
        have firstBound : first.1.terms = winding ∧ first.1.cap = 0 ∧ first.2 = row.denominator := by
          simpa [hasWinding,he] using wind
        rw [he] at hg
        rcases List.mem_cons.mp hg with rfl | tail
        · simpa [groupTicket,firstBound.1,firstBound.2.1,winding_value] using geometry.wind
        · exact (by simpa [groupTicket] using geometry.groups g (by simpa [he] using tail)))
  have rn : (0:ℝ) ≤ (rate row.tickets:ℝ) := by exact_mod_cast cash.1
  have neg : (Root.cap:ℝ)^2 * (rate row.tickets:ℝ) + (fixed row.tickets:ℝ) < 0 := by
    exact_mod_cast cash.2
  have sq : r^2 ≤ (Root.cap:ℝ)^2 := pow_le_pow_left₀ hr cap 2
  linarith only [nonneg,bound,neg,mul_le_mul_of_nonneg_left sq rn]

theorem exclude_of_block {p : Payload} {count : Nat} {rows : List Row} (ok : checkBlock p count = true)
    (decoded : parse p readRows = some rows) {row : Row} (mem : row ∈ rows) {z : Node → Point} {r : ℝ}
    (hr : 0 ≤ r) (cap : r ≤ (Root.cap:ℝ)) (geometry : Placement row z r) : False := by
  have h : (decide (rows.length = count) && rows.all checkRow) = true := by
    simpa only [checkBlock,decoded] using ok
  exact exclude row hr cap geometry (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ mem)

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint
