module

public import DiskCovering.N28.Lower.Classification.AnnularRodRows

@[expose] public section

/-! Recover the original anchor rods, face witnesses, shell ears and area
budgets from the ASCII keys of the two nine-shell price families. -/

namespace DiskCovering.N28.Lower.B18.PortShape
open Geometry.Basic (length sqNorm)

open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle triangleCap)

structure Shape where
  word : List Nat
  cut : Option Nat
  marks : List Nat
  full : Bool
  credit : ℚ

def byteString (k : Nat) : String :=
  String.ofList ((((List.range 32).reverse.map fun i =>
    (k / 256^i) % 256).dropWhile (· == 0)).map Char.ofNat)

def digits (s : String) (limit : Nat) : Option (List Nat) :=
  s.toList.mapM fun c =>
    if 48 ≤ c.toNat ∧ c.toNat < 48+limit then some (c.toNat-48) else none

def read (clipped : Bool) (k : Nat) : Option Shape := do
  if k ≥ 256^32 then return ← none
  let [w, tag, ms] := (byteString k).splitOn ":" | none
  let g ← digits w 4
  let m ← digits ms 9
  if g.length != 9 || g.sum != (if clipped then 17 else 18) then return ← none
  if clipped then
    let c ← tag.toNat?
    if 17 ≤ c || tag != toString c || 2 < m.length then return ← none
    return ⟨g,some c,m,false,0⟩
  else
    match tag, m with
    | "base", [] => return ⟨g,none,[],false,0⟩
    | "ear", [_] => return ⟨g,none,m,false,0⟩
    | "ear8", [_] => return ⟨g,none,m,false,735/1000⟩
    | "ears", [_,_] => return ⟨g,none,m,false,0⟩
    | "full7", [_,_] => return ⟨g,none,m,true,208/1000⟩
    | _,_ => none

def ownerCount (s : Shape) := if s.cut.isSome then 17 else 18
def shell (i : Nat) := 36+i%9

def ears (s : Shape) : List (List Nat) :=
  s.marks.map fun i => [shell i,shell (i+1),shell (i+2)]

def shellCode (i : Fin 9) := 36+i.val
def clippedOwner (c : Fin 17) (s : Nat) := 18+(16-c.val+s)%17

def clippedStrip (g : Fin 9→Nat) (c : Fin 17) (i : Fin 9) : List (List Nat) :=
  let s := Classification.AnnularRodRows.incoming g i
  (List.ofFn fun j : Fin (g i) =>
    [clippedOwner c (s+j.val),clippedOwner c (s+(j.val+1)),shellCode i]) ++
  [[shellCode i,clippedOwner c (s+g i),shellCode (i+1)]]

def bandFaces (s : Shape) : List (List Nat) :=
  let g := fun i : Fin 9 => s.word.getD i.val 0
  match s.cut with
  | some c => (List.ofFn (clippedStrip g (Fin.ofNat 17 c))).flatten
  | none => Classification.AnnularRodRows.faces 18 g

def clippedFaces (g : Fin 9→Nat) (c : Fin 17) (ms : List (Fin 9)) : List (List Nat) :=
  (List.ofFn (clippedStrip g c)).flatten ++ [[34,35,18]] ++
    ms.map (fun i => [shellCode i,shellCode (i+1),shellCode (i+2)])

def pairs (s : Shape) : List (Nat × Nat) :=
  let kept := (List.range 9).filter (fun i => !(s.marks.contains ((i+8)%9)))
  kept.zip (kept.drop 1 ++ kept.take 1)

def faces (s : Shape) : List (List Nat) :=
  let clipped := if s.cut.isSome then [[34,35,18]] else []
  let fan := if s.full then (pairs s).map
    (fun p => [shell p.1,shell p.2,45]) else []
  bandFaces s ++ clipped ++ ears s ++ fan

def first (s : Shape) : Nat := if s.full then 46 else 45

def anchorRod (a c : Site) : Prop :=
  a.val<18 ∧ (c.val=18+a.val ∨ c.val=18+(a.val+1)%18)
instance (a c : Site) : Decidable (anchorRod a c) := by unfold anchorRod; infer_instance

def faceRod (first : Nat) (fs : List (List Nat)) (a c : Site) : Prop :=
  first≤a.val ∧ ∃ f∈(fs[a.val-first]?).toList,c.val∈f
instance (first : Nat) (fs : List (List Nat)) (a c : Site) : Decidable (faceRod first fs a c) := by
  unfold faceRod
  infer_instance

def rim (s : Shape) : List Arc :=
  cycle 36 9 ++ s.marks.flatMap fun i => (List.range 3).map fun j =>
    ⟨Fin.ofNat 86 (shell (i+j)),Fin.ofNat 86 (shell (i+(j+1)%3)),-1⟩

def outerCap (s : Shape) : ℚ :=
  (if s.cut.isSome then 35 else 36)*triangleCap - s.credit

def innerCap (s : Shape) : ℚ :=
  (9-(s.marks.length:ℚ))*triangleCap - s.credit

def shapeCharge (s : Shape) (fs : List (List Nat)) : Charge → Bool
  | .rod i j _ c => decide (c=1 ∧ (anchorRod i j ∨ faceRod (first s) fs i j))
  | .diagonal i _ => decide (i.val < 18)
  | .lowerArea arcs _ _ => decide (arcs = cycle 0 18)
  | .upperArea arcs _ c => decide
      ((arcs=cycle 18 (ownerCount s) ∧ c=outerCap s) ∨ (arcs=rim s ∧ c=innerCap s))
  | _ => false

def marksOK (s : Shape) : Prop :=
  s.marks.Nodup ∧ ∀ i ∈ s.marks, i < 9
instance (s : Shape) : Decidable (marksOK s) := by unfold marksOK; infer_instance

def checkRow (clipped : Bool) (r : Row) : Bool :=
  match read clipped r.key with
  | none => false
  | some s => decide (marksOK s) && r.charges.all (shapeCharge s (faces s))

def checkBlock (clipped : Bool) {ks : List Nat} (b : Block ks) : Bool :=
  b.rows.all (checkRow clipped)

structure Deployment (s : Shape) (z : Site → Point) : Prop where
  anchor : ∀ i : Site, i.val<18 → sqNorm (z i)=1
  rod : ∀ i j : Site, (anchorRod i j ∨ faceRod (first s) (faces s) i j) → sqDist (z i) (z j) ≤ (U:ℝ)^2
  ordered : Ordered (cycle 0 18) z
  outer : area (cycle 18 (ownerCount s)) z ≤ (outerCap s:ℝ)*(U:ℝ)^2
  inner : area (rim s) z ≤ (innerCap s:ℝ)*(U:ℝ)^2

private theorem pays {s : Shape} {z : Site → Point} (D : Deployment s z)
    (q : Charge) (h : shapeCharge s (faces s) q=true) : q.Physical z := by
  cases q <;> simp [shapeCharge] at h
  case rod i j w c =>
    obtain ⟨rfl,hr⟩ := h
    simpa [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Physical,DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized] using D.rod i j hr
  case diagonal i w => exact D.anchor i h
  case lowerArea arcs w c =>
    subst arcs
    exact D.ordered
  case upperArea arcs w c =>
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact D.outer
    · exact D.inner

theorem excludes {ks : List Nat} {b : Block ks} {clipped : Bool} (ok : checkBlock clipped b=true)
    {r : Row} (hr : r∈b.rows) {s : Shape} (hs : read clipped r.key=some s)
    {z : Site → Point} (D : Deployment s z) : False := by
  have hc := List.all_eq_true.mp ok r hr
  rw [checkRow,hs] at hc
  exact DiskCovering.N28.Lower.Energy.Area.Network.excludes r (b.checked_rows r hr) z
    (fun q hq => pays D q (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 q hq))

end DiskCovering.N28.Lower.B18.PortShape
