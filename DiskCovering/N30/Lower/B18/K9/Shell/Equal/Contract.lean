module

public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Motion
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualContract
open Root (upperRadius)

open Planar.Phases.B18Actual.PhaseBounds Planar.Phases.B18Actual.PhaseLines DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualMotion

structure Quote where
  rods : List Nat
  lines : Array Nat
  dual : List (Nat×Int)
  deriving Inhabited

structure Move where
  arc : Chord
  point : Int
  high : Bool
  bill : Quote
  deriving Inhabited

structure State where
  matrix : Matrix
  context : Array Window

def beginState : State := ⟨Planar.Phases.B18Actual.PhaseBounds.start,#[]⟩

def half (s : State) (a : Chord) (v : Int) (high : Bool) : Window :=
  if high then ⟨a,v,upper s.matrix a⟩ else ⟨a,lower s.matrix a,v⟩

def push (s : State) (w : Window) : State := ⟨add s.matrix w,s.context.push w⟩
def extend : State→List Window→State
  | s,[]=>s
  | s,w::ws=>extend (push s w) ws

def leaf (s : State) (q : Quote) : Planar.Phases.B18Actual.PhaseTree.Leaf :=
  ⟨q.lines,q.dual.foldl (fun v k=>v.setIfInBounds k.1 k.2) (Array.replicate s.context.size 0)⟩

def paid (pool : Array Line) (s : State) (q : Quote) :=
  let es:=Planar.Phases.B18Actual.PhaseRods.original fs q.rods
  let tbl:=Planar.Phases.B18Actual.PhaseRods.conductTable es
  decide (Unequal.B18Actual.NineUnequal.coeff es≤Planar.Phases.B18Actual.PhaseRods.unit) &&
    Planar.Phases.B18Actual.PhaseTree.leafOK pool (fun a => tbl.getD a.val 0) s.matrix s.context (leaf s q)

def reject (s : State) (m : Move) := push s (half s m.arc m.point m.high)
def keep (s : State) (m : Move) := half s m.arc m.point (!m.high)
def next (s : State) (m : Move) := extend s (orbit (keep s m))

def check (pool : Array Line) (final : Quote) : State→List Move→Bool
  | s,[]=>paid pool s final
  | s,m::ms=>paid pool (reject s m) m.bill && check pool final (next s m) ms

def readPairCS : Exact.Certificate.CompactStream.Reader (Nat × Int) := fun c => do
  let (a, c) ← Exact.Certificate.CompactStream.readNat c
  let (b, c) ← Exact.Certificate.CompactStream.readInt c
  return ((a, b), c)

def readQuoteCS : Exact.Certificate.CompactStream.Reader Quote := fun c => do
  let (rods, c) ← Exact.Certificate.CompactStream.readList Exact.Certificate.CompactStream.readNat c
  let (lines, c) ← Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat c
  let (dual, c) ← Exact.Certificate.CompactStream.readList readPairCS c
  return (⟨rods, lines, dual⟩, c)

def decodeQuoteCS (p : Exact.Certificate.CompactStream.Payload) : Quote :=
  (Exact.Certificate.CompactStream.parse p readQuoteCS).getD default

def readMoveCS : Exact.Certificate.CompactStream.Reader Move := fun c => do
  let (arc, c) ← Exact.Certificate.CompactStream.readNat c
  let (pt, c) ← Exact.Certificate.CompactStream.readInt c
  let (hi, c) ← Exact.Certificate.CompactStream.readNat c
  let (b, c) ← readQuoteCS c
  return (⟨Fin.ofNat 153 arc, pt, hi == 1, b⟩, c)

def decodeMovesCS (p : Exact.Certificate.CompactStream.Payload) : List Move :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readMoveCS)).getD []

noncomputable section
def holdsState (r : ℝ) (s : State) := ∀F : Lenses.B18Actual.LensWindows.Frame r fs,valid F.phase s.matrix ∧
  ∀i : Fin s.context.size,holds F.phase s.context[i]

private theorem append_real (x : Fin 18→ℝ) (s : State) (w : Window) (ok : valid x s.matrix)
    (within : ∀i : Fin s.context.size,holds x s.context[i]) (h : holds x w) :
    valid x (push s w).matrix ∧ ∀i : Fin (push s w).context.size,holds x (push s w).context[i] :=
  ⟨add_sound x s.matrix ok w h,Planar.Phases.B18Actual.PhaseTree.context_push s.context x w h within⟩

theorem denied {r : ℝ} (pool : Array Line) (known : ∀i : Fin pool.size,Planar.Phases.B18Actual.PhaseTree.Supported pool[i])
    (s : State) (q : Quote) (pay : paid pool s q=true) (F : Lenses.B18Actual.LensWindows.Frame r fs) (r0 : 0≤r) (rU : r≤upperRadius)
    (ok : valid F.phase s.matrix) (within : ∀i : Fin s.context.size,holds F.phase s.context[i]) : False := by
  obtain ⟨raw,line⟩:=Bool.and_eq_true_iff.mp pay
  have upper:=Planar.Phases.B18Actual.PhaseRods.energy F q.rods (of_decide_eq_true raw) r0 rU
  have ceiling (i : Fin 18) : Four.B18Actual.FourCircle.gaps F.phase i≤(Four.B18Actual.FourAngle.gapCap:ℝ):=(F.maximum i).trans (by
    norm_num [Four.B18Actual.FourAngle.gapCap,Classification.OwnerWindows.maxTurn])
  exact (not_lt_of_ge upper) (Planar.Phases.B18Actual.PhaseTree.at_leaf pool known _ _ _ _ line F.phase ok within F.positive ceiling)

private theorem extend_real {r : ℝ} (s : State) (words : List Window) (base : holdsState r s)
    (extra : ∀F : Lenses.B18Actual.LensWindows.Frame r fs,∀w∈words,holds F.phase w) : holdsState r (extend s words) := by
  induction words generalizing s with
  | nil=>exact base
  | cons w ws ih=>
    apply ih (push s w)
    · intro F
      exact append_real F.phase s w (base F).1 (base F).2 (extra F w List.mem_cons_self)
    · exact fun F u h=>extra F u (List.mem_cons_of_mem _ h)

theorem step {r : ℝ} (pool : Array Line) (known : ∀i : Fin pool.size,Planar.Phases.B18Actual.PhaseTree.Supported pool[i])
    (s : State) (m : Move) (ok : holdsState r s) (pay : paid pool (reject s m) m.bill=true)
    (r0 : 0≤r) (rU : r≤upperRadius) : holdsState r (next s m) := by
  have admissible (F : Lenses.B18Actual.LensWindows.Frame r fs) : holds F.phase (keep s m):=by
    have choice:=cut_cases F.phase s.matrix (ok F).1 m.arc m.point
    have divide : holds F.phase (half s m.arc m.point m.high) ∨ holds F.phase (keep s m):=by
      cases b : m.high <;> simp [half,keep,b] <;> first | exact choice | exact Or.symm choice
    rcases divide with wrong|h
    · obtain ⟨mat,context⟩:=append_real _ s _ (ok F).1 (ok F).2 wrong
      exact False.elim (denied pool known (reject s m) m.bill pay F r0 rU mat context)
    · exact h
  exact extend_real s _ ok (orbit_sound _ admissible)

theorem sound {r : ℝ} (pool : Array Line) (known : ∀i : Fin pool.size,Planar.Phases.B18Actual.PhaseTree.Supported pool[i])
    (s : State) (moves : List Move) (final : Quote) (pass : check pool final s moves=true) (ok : holdsState r s)
    (F : Lenses.B18Actual.LensWindows.Frame r fs) (r0 : 0≤r) (rU : r≤upperRadius) : False := by
  induction moves generalizing s with
  | nil=>exact denied pool known s final pass F r0 rU (ok F).1 (ok F).2
  | cons m ms ih=>
    obtain ⟨good,later⟩:=Bool.and_eq_true_iff.mp pass
    exact ih (next s m) later (step pool known s m ok good r0 rU)

theorem initial (r : ℝ) : holdsState r beginState := by
  intro F
  exact ⟨start_sound F.phase F.positive F.maximum,fun i=>Fin.elim0 i⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Equal.B18Actual.NineEqualContract
