module

public import DiskCovering.N27.Lower.B17.RingArea.Balanced

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

open Residual.PhaseClosure Residual.PhaseClosure.ProductCertificate Posterior.PathCycle

def packets (ss : List (List Step)) (ok : ss.all certified=true) : List E :=
  ss.attach.map (fun row => ⟨needed row.val, packet_excludes _ (List.all_eq_true.mp ok _ row.property)⟩)

abbrev Rules := {ls : List (List Pair) // ∀ xs∈ls, ∀ i, «matches» i xs=true → Universal i}

def ruleCheck (pool : Array E) (d : Nat × List Pair) : Bool :=
  match pool[d.1]? with
  | none => false
  | some e => validRoute e d.2

def rules (pool : Array E) (ls : List (Nat × List Pair)) (ok : ls.all (ruleCheck pool)=true) : Rules :=
  ⟨ls.map Prod.snd,by
    intro xs hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    have he := List.all_eq_true.mp ok d hd
    cases h : pool[d.1]? with
    | none => simp [ruleCheck,h] at he
    | some e => exact fun i hi => sparse e d.2 (by simpa [ruleCheck,h] using he) hi⟩

def unionRules (gs : List Rules) : Rules :=
  ⟨gs.flatMap Subtype.val,by
    intro x hx
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hx
    exact g.property x hg⟩

def referral (cycles : Array E) (wheel : Bool) (i : Nat) : Option E :=
  if wheel then
    if h : i<PhaseClosure.B17CompactWheelMapsData.rows.size then some (PhaseClosure.B17ExitBank.wheelEntry ⟨i,h⟩) else none
  else cycles[i]?

abbrev Request := Fin 256 × Bool × Nat

def modeCheck (cycles : Array E) (r : Request) : Bool :=
  match referral cycles r.2.1 r.2.2 with
  | none => false
  | some e => subsetBits e.mask (wheelMask r.1)

def modes (cycles : Array E) (ls : List Request) (ok : ls.all (modeCheck cycles)=true) : Modes :=
  ⟨ls.map Prod.fst,by
    intro b hb
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    have hh := List.all_eq_true.mp ok r hr
    cases e : referral cycles r.2.1 r.2.2 with
    | none => simp [modeCheck,e] at hh
    | some x =>
      intro R C hcount actualSize actual outer reverse mapping realization
      exact rim r.1 x (by simpa [modeCheck,e] using hh) (R := R) C hcount
        (l := actualSize) actual outer reverse mapping realization⟩

def unionModes (gs : List Modes) : Modes :=
  ⟨gs.flatMap Subtype.val,by
    intro x hx
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hx
    exact g.property x hg⟩

inductive Action where
  | area (slot : Nat)
  | route (slot : Nat)
  | wheel
  deriving DecidableEq, Repr

abbrev Plan := Fin 2002 × Action

def areaRows := DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.StarRows.certified.val.toArray

def checkPlan (opts : Array (List Pair)) (p : Plan) : Bool :=
  match p.2 with
  | .area s => match areaRows[s]? with
    | none => false
    | some fs => fs.all (fun f => decide (DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star.triangle p.1 f))
  | .route s => match opts[s]? with
    | none => false
    | some pr => «matches» p.1 pr
  | .wheel => decide (p.1=whole)

abbrev Cases := {ls : List (Fin 2002) // ∀i∈ls,Closed i}

def casesChecked (routes : Rules) (wheelDone : Universal whole) (ps : List Plan)
    (ok : ps.all (checkPlan routes.val.toArray)=true) : Cases :=
  ⟨ps.map Prod.fst,by
    intro i hi
    obtain ⟨⟨i,action⟩,hp,rfl⟩ := List.mem_map.mp hi
    have hh := List.all_eq_true.mp ok (i,action) hp
    cases action with
    | wheel =>
      have eqn : i=whole := of_decide_eq_true hh
      subst i
      intro R C P h hw hi
      exact close wheelDone (R := R) (C := C) P h hw hi
    | route s =>
      cases a : routes.val.toArray[s]? with
      | none => simp [checkPlan,a] at hh
      | some xs =>
        have mem : xs∈routes.val := by simpa using Array.mem_of_getElem? a
        intro R C P h hw hi
        exact close (routes.property xs mem i (by simpa [checkPlan,a] using hh))
          (R := R) (C := C) P h hw hi
    | area s =>
      cases a : areaRows[s]? with
      | none => simp [checkPlan,a] at hh
      | some xs =>
        have mem : xs∈DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.StarRows.certified.val := by simpa [areaRows] using Array.mem_of_getElem? a
        have paid : DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star.acceptsCore i=true := List.any_eq_true.mpr ⟨xs,mem,by simpa [checkPlan,a] using hh⟩
        intro R C P h hw hi
        exact DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star.excluded_core P h hw i hi paid⟩

def collectCases (gs : List Cases) : Cases :=
  ⟨gs.flatMap Subtype.val,by
    intro x hx
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hx
    exact g.property x hg⟩

theorem actual (bank : Cases) (complete : bank.val=List.finRange 2002)
    {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (h : Residual.PhaseClosure.Goals.InParent C Residual.PhaseClosure.Goals.fourth) (hw : P.word=W) : False := by
  obtain ⟨i,hi⟩ := P.fourth_central h
  exact bank.property i (complete.symm ▸ List.mem_finRange i) P h hw hi

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Balanced
