module

public import DiskCovering.N27.Lower.B17.Area17.Ports
public import DiskCovering.N27.Lower.B17.Area17.Thin

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

structure Action where
  offset : Nat
  base : Nat
  reverse : Bool
  deriving DecidableEq, Repr

def Action.shell (a : Action) (k i : Nat) : Nat :=
  if a.reverse then (a.offset+2*k-i)%k else (a.offset+i)%k

def Action.owner (a : Action) (i : Nat) : Fin 17 :=
  if a.reverse then oi (a.base+17-i) else oi (a.base+i)

def Action.lookup (a : Action) (s : Shape) (i : Nat) : Port :=
  let k := s.word.length
  if i<17 then .anchor (if a.reverse then oi (a.base+33-i) else oi (a.base+i))
  else if i<34 then .owner (a.owner (i-17))
  else if i<34+k then .shell (a.shell k (i-34))
  else let j := s.selected.getD (i-(34+k)) 0
       .witness (a.shell k (if a.reverse then j+1 else j))

def Action.mount (a : Action) (s : Shape) : Mount :=
  ⟨a.reverse,((List.range (34+s.word.length+s.selected.length)).map (a.lookup s)).toArray⟩

structure Transport where
  source : Nat
  target : List Nat
  action : Action
  deriving DecidableEq, Repr

def sources : Array Shape := Thin.certified.val.toArray

def validates (t : Transport) : Bool :=
  match sources[t.source]? with
  | none => false
  | some s => decide (s.sectors=[] ∧ (t.action.mount s).Binds s t.target)

/-- Bind the mount using a single expansion of each source and target arm list. -/
private def mountCheck (m : Mount) (s : Shape) (w : List Nat) : Bool :=
  if s.sectors = [] then
    let source := s.groups
    let equalities := source.flatMap fun g => match g with
      | [] => []
      | x :: xs => xs.map (fun y => (y,x))
    let main := (source.filterMap (fun g => g.head?.map (fun a => (a,1)))) ++
      (cycle s.word.length 34).map (fun a => (a,4))
    let pairs := paired w
    let lengths := rope w
    decide (s.word.length = w.length ∧
      ∀ i ∈ List.range 17, ∃ j : Fin 17, m.atSite (site i) = .anchor j) &&
    equalities.all (fun e => decide ((m.atEdge e.1,m.atEdge e.2) ∈ pairs)) &&
    main.all (fun e => decide ((m.atEdge e.1,e.2) ∈ lengths)) &&
    (List.range (34+s.word.length)).all (fun i => decide (17 ≤ i →
      if i < 34 then ∃ j : Fin 17, m.atSite (site i) = .owner j
      else ∃ j ∈ List.range w.length, m.atSite (site i) = .shell j)) &&
    decide (((cycle s.word.length 34).map m.orient).Perm (rim w.length) ∧
      ((cycle 17 0).map m.orient).Perm switches)
  else false

private theorem mountCheck_eq (m : Mount) (s : Shape) (w : List Nat) :
    mountCheck m s w = decide (s.sectors = [] ∧ m.Binds s w) := by
  apply Bool.eq_iff_iff.mpr
  by_cases hs : s.sectors = []
  · rw [mountCheck, ite_eq_left hs, decide_eq_true_eq]
    unfold Mount.Binds
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hs, List.not_mem_nil,
      false_implies, implies_true, true_and, Shape.equalities, Shape.main, and_assoc]
    rfl
  · simp [mountCheck, hs]

@[no_expose] def validatesFast (t : Transport) : Bool :=
  match sources[t.source]? with
  | none => false
  | some s => mountCheck (t.action.mount s) s t.target

@[csimp] theorem validates_eq_fast : validates = validatesFast := by
  funext t
  simp only [validates, validatesFast, mountCheck_eq]

def ExcludedWord (w : List Nat) : Prop := ∀ (r : ℝ) (z : Port → Point),
  0≤r → r≤upperRadius → Original w r z → False

theorem validated (t : Transport) (h : validates t=true) : ExcludedWord t.target := by
  cases hs : sources[t.source]? with
  | none => simp [validates,hs] at h
  | some s =>
    have he : s.sectors=[] ∧ (t.action.mount s).Binds s t.target := of_decide_eq_true (by simpa [validates,hs] using h)
    have hin : s∈Thin.certified.val := by simpa [sources] using Array.mem_of_getElem? hs
    intro r z hr hu o
    exact Thin.certified.property s hin ((t.action.mount s).place z) r hr hu
      (placed_model s t.target _ he.2 o he.1)

abbrev WordBlock := {words : List (List Nat) // ∀ w∈words, ExcludedWord w}

def collect (xs : List Transport) (h : xs.all validates = true) : WordBlock :=
  ⟨xs.map Transport.target,by
    intro w hw
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hw
    exact validated t (List.all_eq_true.mp h t ht)⟩

def joinWords (groups : List WordBlock) : WordBlock :=
  ⟨groups.flatMap Subtype.val,by
    intro w hw
    obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hw
    exact g.property _ h⟩

end DiskCovering.N27.Classification.Area17
