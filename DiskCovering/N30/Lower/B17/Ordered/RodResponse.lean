module

public import DiskCovering.N30.Lower.B17.HighDegree.Receiver
public import DiskCovering.N30.Lower.B17.Ordered.Prices
public import DiskCovering.Energy.Graph.IntegerGramSound
public import DiskCovering.N30.Lower.Energy.IntegerGramSchur
public import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N30.Lower.Energy.IntegerGramSchur
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ordered
open Geometry.Basic (length)

abbrev Site := Fin 88
def lab (i : Nat) : Site := ⟨i%88,Nat.mod_lt _ (by decide)⟩
def allPairs : List (Nat × Nat) :=
  (List.range 8).flatMap fun j => (List.range 17).map fun i => (i,(i+j+1)%17)

structure Edge where
  a : Site
  b : Site
  w : Nat

def edges (es : List (Nat × Nat)) (ws : List Nat) : List Edge :=
  (es.zip ws).map fun e => ⟨lab e.1.1,lab e.1.2,e.2⟩

structure Row where
  bank : Nat
  key : Nat
  prices : List Nat
  response : List Nat
  bits : Nat
  columns : List (Energy.Graph.IntegerGram.Vector 88)

def Row.original (r : Row) := (DiskCovering.N30.Lower.B17.HighDegree.sourceEdges r.key).getD []
def Row.rods (r : Row) := edges r.original r.prices
def Row.chords (r : Row) : List Edge := (List.finRange 136).map fun i =>
  ⟨lab (i.val%17),lab ((i.val%17+i.val/17+1)%17),r.response.getD i.val 0⟩
def Row.weight (r : Row) : Nat := (r.rods.map Edge.w).sum
def scale : Nat := 10^12
def radius : ℚ := 218039432/10^9

def Edge.vector (e : Edge) : Energy.Graph.IntegerGram.Vector 88 :=
  (if e.a=0 then [] else [(e.a,1)]) ++ (if e.b=0 then [] else [(e.b,-1)])

def Edge.form (e : Edge) : Energy.Graph.IntegerGram.Form 88 :=
  Energy.Graph.IntegerGram.scale e.w (Energy.Graph.IntegerGram.outer e.vector e.vector)

def Row.form (r : Row) : Energy.Graph.IntegerGram.Form 88 :=
  Energy.Graph.IntegerGram.scale scale (r.rods.flatMap Edge.form) ++
  Energy.Graph.IntegerGram.scale (-(r.weight : Int)) (r.chords.flatMap Edge.form)

def checkRow (r : Row) : Bool :=
  decide (priceBanks[r.bank]?=some (r.key,r.response) ∧ r.original.length=157 ∧ r.prices.length=157 ∧
    r.response.length=136 ∧ 0<r.weight) &&
  DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm 1 r.form

abbrev Reader (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α

def readRow : Reader Row := do
  let bank ← Exact.Certificate.CompactStream.readNat
  let key ← Exact.Certificate.CompactStream.readNat
  let ws ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readNat 157
  let cs ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readNat 136
  return ⟨bank,key,ws,cs,0,[]⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readRow)

def accepts (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) :=
  match decode p with
  | none => false
  | some rs => decide (rs.map Row.bank=ids) && rs.all checkRow
abbrev Checked := {l : List Row // l.all checkRow=true}
def checked (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) (h : accepts p ids=true) : Checked := by
  refine ⟨(decode p).getD [],?_⟩
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs => rw [accepts,hr] at h; exact (Bool.and_eq_true_iff.mp h).2

theorem checked_ids (p : Exact.Certificate.CompactStream.Payload) (ids : List Nat) (h : accepts p ids=true) :
    (checked p ids h).val.map Row.bank=ids := by
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    have hp:=h
    rw [accepts,hr] at hp
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1 : rs.map Row.bank=ids)

noncomputable section

private theorem edge_value (e : Edge) (x : Site→ℝ) (hx : x 0=0) :
    Energy.Graph.IntegerGram.value e.form x = (e.w : ℝ)*(x e.a-x e.b)^2 := by
  have linear : Energy.Graph.IntegerGram.linear e.vector x = x e.a - x e.b := by
    by_cases ha : e.a = 0 <;> by_cases hb : e.b = 0 <;>
      simp [Edge.vector, ha, hb, hx, Energy.Graph.IntegerGram.linear, sub_eq_add_neg]
  simp only [Edge.form, Energy.Graph.IntegerGram.value_scale, Energy.Graph.IntegerGram.value_outer, linear,
    Int.cast_natCast, pow_two]

private theorem list_value (l : List Edge) (x : Site→ℝ) (hx : x 0=0) :
    Energy.Graph.IntegerGram.value (l.flatMap Edge.form) x =
      (l.map fun e => (e.w : ℝ)*(x e.a-x e.b)^2).sum := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [List.flatMap_cons,Energy.Graph.IntegerGram.value_append,edge_value _ _ hx,List.map_cons,List.sum_cons,ih]

def charge (l : List Edge) (z : Site→Point) : ℝ :=
  (l.map fun e => (e.w : ℝ)*sqDist (z e.a) (z e.b)).sum

def RealizedBound (r : Row) : Prop := ∀ z : Site→Point,
  (∀ e∈r.rods, sqDist (z e.a) (z e.b) ≤ (radius : ℝ)^2) →
  charge r.chords z ≤ (scale : ℝ)*(radius : ℝ)^2

theorem row_sound (r : Row) (h : checkRow r=true) : RealizedBound r := by
  obtain ⟨hshape,hg⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_,_,_,_,hw⟩ := of_decide_eq_true hshape
  intro z hr
  let x (i : Site) := (z i).1-(z 0).1
  let y (i : Site) := (z i).2-(z 0).2
  have axis (v : Site→ℝ) (hv : v 0=0) :
      (r.weight : ℝ)*(r.chords.map fun e => (e.w : ℝ)*(v e.a-v e.b)^2).sum ≤
      (scale : ℝ)*(r.rods.map fun e => (e.w : ℝ)*(v e.a-v e.b)^2).sum := by
    have hh := DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm_sound 1 _ hg v
    simp only [Row.form,Energy.Graph.IntegerGram.value_append,Energy.Graph.IntegerGram.value_scale,Int.cast_natCast,Int.cast_neg,list_value _ _ hv] at hh
    linarith
  have hx:=axis x (sub_self _)
  have hy:=axis y (sub_self _)
  have splitCharge (l : List Edge) : charge l z =
      (l.map fun e => (e.w : ℝ)*(x e.a-x e.b)^2).sum +
      (l.map fun e => (e.w : ℝ)*(y e.a-y e.b)^2).sum := by
    induction l with
    | nil => simp [charge]
    | cons e l ih =>
      simp only [charge,List.map_cons,List.sum_cons] at ih ⊢
      dsimp [sqDist,x,y] at *
      simp only [sub_sub_sub_cancel_right] at *
      nlinarith only [ih]
  have bound (l : List Edge) (hh : ∀ e∈l, sqDist (z e.a) (z e.b) ≤ (radius : ℝ)^2) :
      charge l z ≤ (((l.map Edge.w).sum : Nat) : ℝ)*(radius : ℝ)^2 := by
    induction l with
    | nil => simp [charge]
    | cons e l ih =>
      simp only [charge,List.map_cons,List.sum_cons,Nat.cast_add,add_mul] at *
      exact add_le_add (mul_le_mul_of_nonneg_left (hh e List.mem_cons_self) (Nat.cast_nonneg _))
        (ih (fun f hf => hh f (List.mem_cons_of_mem _ hf)))
  have hs : (r.weight : ℝ)*charge r.chords z ≤ (scale : ℝ)*charge r.rods z := by
    rw [splitCharge,splitCharge,mul_add,mul_add]
    exact add_le_add hx hy
  have hbudget := mul_le_mul_of_nonneg_left (bound r.rods hr) (by positivity : 0≤(scale : ℝ))
  apply (mul_le_mul_iff_right₀ (show 0<(r.weight : ℝ) by exact_mod_cast hw)).mp
  change _ ≤ _ at hs
  change _ ≤ (scale : ℝ)*((r.weight : ℝ)*(radius : ℝ)^2) at hbudget
  nlinarith only [hs,hbudget]

end
end DiskCovering.N30.Lower.B17.Ordered
