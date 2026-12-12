module

public import DiskCovering.N15.Lower.Classification.Census.ParameterDomain
public import DiskCovering.N15.Lower.Classification.Census.Transport
public import DiskCovering.N15.Lower.Classification.Census.Farkas
public import DiskCovering.N15.Lower.Classification.Census.Difference
public import DiskCovering.N15.Lower.Classification.Census.AngleTransport
public import DiskCovering.N15.Lower.Classification.Census.AngleConstraints

@[expose] public section

/-! Exhaustive finite dispatch to a checked Farkas system or an actual tree.

The table does not enumerate an assumed list of geometric competitors.  It
is zipped against the independently generated complete parameter domain;
omission, extra entries, bad indices and failed literal transports reject.
-/
namespace DiskCovering.N15.Lower.Classification.Census

structure FarkasCase where
  model : Model
  certificateIndex : Nat
  deriving Repr, DecidableEq

inductive Route where
  | farkas (index : Nat)
  | tree (index : Nat)
  deriving Repr, DecidableEq

structure DispatchRow where
  route : Route
  transport : TransportData
  deriving Repr, DecidableEq

structure CensusCertificate where
  farkasCases : Array FarkasCase
  rows10 : List DispatchRow
  rows11 : List DispatchRow
  deriving Repr, DecidableEq

def targetModel? (trees : Array Residual.Forest.ForestCase) (c : CensusCertificate) :
    Route → Option Model
  | .farkas k => (c.farkasCases[k]?).map (·.model)
  | .tree k => (trees[k]?).map (·.model)

def FarkasCase.check (inputs : Array FarkasInput) (c : FarkasCase) : Bool :=
  match inputs[c.certificateIndex]? with
  | none => false
  | some d => c.model.check && d.check && decide (c.model.B = d.B) &&
      decide (signature c.model = some d.masks) && angleConstraintsCheck c.model

def forestMatrixCheck (f : Residual.Forest.ForestCase) : Bool :=
  angleConstraintsCheck f.model &&
  match signature f.model with
  | none => false
  | some masks => matrixBindingCheck f.model.B masks f.matrix

def dispatchRowCheck (trees : Array Residual.Forest.ForestCase) (c : CensusCertificate)
    (B : Nat) (p : Parameters) (row : DispatchRow) : Bool :=
  match targetModel? trees c row.route with
  | none => false
  | some target => row.transport.check (model B p) target && angleTransportCheck B row.transport

def dispatchRowsCheck (trees : Array Residual.Forest.ForestCase) (c : CensusCertificate)
    (B : Nat) : List Parameters → List DispatchRow → Bool
  | [], [] => true
  | p :: ps, row :: rs =>
      dispatchRowCheck trees c B p row && dispatchRowsCheck trees c B ps rs
  | _, _ => false

def routePresent (c : CensusCertificate) (route : Route) : Bool :=
  (c.rows10 ++ c.rows11).any (fun row => decide (row.route = route))

def CensusCertificate.check (inputs : Array FarkasInput)
    (trees : Array Residual.Forest.ForestCase) (c : CensusCertificate) : Bool :=
  decide (inputs.size = 35 ∧ trees.size = 157 ∧ c.farkasCases.size = 420) &&
  c.farkasCases.toList.all (FarkasCase.check inputs) &&
  trees.toList.all forestMatrixCheck &&
  dispatchRowsCheck trees c 10 (domain 10) c.rows10 &&
  dispatchRowsCheck trees c 11 (domain 11) c.rows11 &&
  (List.range c.farkasCases.size).all (fun k => routePresent c (.farkas k)) &&
  (List.range trees.size).all (fun k => routePresent c (.tree k)) &&
  (List.range inputs.size).all (fun k =>
    c.farkasCases.toList.any (fun row => decide (row.certificateIndex = k)))

theorem dispatchRows_complete {trees : Array Residual.Forest.ForestCase} {c : CensusCertificate}
    {B : Nat} {ps : List Parameters} {rs : List DispatchRow}
    (h : dispatchRowsCheck trees c B ps rs = true) (p : Parameters) (hp : p ∈ ps) :
    ∃ row ∈ rs, ∃ target, targetModel? trees c row.route = some target ∧
      row.transport.Valid (model B p) target ∧ angleTransportCheck B row.transport = true := by
  induction ps generalizing rs with
  | nil => simp at hp
  | cons q qs ih =>
    cases rs with
    | nil => simp [dispatchRowsCheck] at h
    | cons row rs =>
      have hh : dispatchRowCheck trees c B q row = true ∧
          dispatchRowsCheck trees c B qs rs = true := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hp with heq | hmem
      · subst p
        cases ht : targetModel? trees c row.route with
        | none => simp [dispatchRowCheck, ht] at hh
        | some target =>
          have hboth : row.transport.check (model B q) target = true ∧
              angleTransportCheck B row.transport = true := by
            simpa [dispatchRowCheck,ht] using hh.1
          exact ⟨row,by simp,target,ht,TransportData.valid_of_check hboth.1,hboth.2⟩
      · obtain ⟨row', hr, target, ht, hv⟩ := ih hh.2 hmem
        exact ⟨row', List.mem_cons_of_mem row hr, target, ht, hv⟩

/-- Every legal parameter tuple has a literal transport to a target.  The
returned route identifies the actual certificate, rather than an orbit key. -/
theorem CensusCertificate.complete {inputs : Array FarkasInput}
    {trees : Array Residual.Forest.ForestCase} {c : CensusCertificate}
    (hc : c.check inputs trees = true) (B : Nat) (p : Parameters)
    (hp : ParametersValid B p) :
    ∃ row ∈ c.rows10 ++ c.rows11, ∃ target,
      targetModel? trees c row.route = some target ∧
        row.transport.Valid (model B p) target ∧ angleTransportCheck B row.transport = true := by
  have hrows :
      dispatchRowsCheck trees c 10 (domain 10) c.rows10 = true ∧
      dispatchRowsCheck trees c 11 (domain 11) c.rows11 = true := by
    simp only [CensusCertificate.check, Bool.and_eq_true_iff] at hc
    tauto
  have hmem := (mem_domain_iff B hp.1 p).mpr hp
  rcases hp.1 with hB | hB
  · subst B
    obtain ⟨row, hr, target, ht, hv⟩ := dispatchRows_complete hrows.1 p hmem
    exact ⟨row, List.mem_append_left _ hr, target, ht, hv⟩
  · subst B
    obtain ⟨row, hr, target, ht, hv⟩ := dispatchRows_complete hrows.2 p hmem
    exact ⟨row, List.mem_append_right _ hr, target, ht, hv⟩

theorem FarkasCase.checked_excludes {inputs : Array FarkasInput} {c : FarkasCase}
    (hc : c.check inputs = true) :
    ∃ d, inputs[c.certificateIndex]? = some d ∧ c.model.B = d.B ∧
      signature c.model = some d.masks ∧
      ∀ x : Fin d.B → ℝ, ¬ GapConstraints d.B d.masks x := by
  cases hd : inputs[c.certificateIndex]? with
  | none => simp [FarkasCase.check, hd] at hc
  | some d =>
    have hh : d.check = true ∧ c.model.B = d.B ∧
        signature c.model = some d.masks := by
      simp only [FarkasCase.check, hd, Bool.and_eq_true_iff, decide_eq_true_eq] at hc
      tauto
    exact ⟨d, rfl, hh.2.1, hh.2.2, fun x => d.sound hh.1 x⟩

end DiskCovering.N15.Lower.Classification.Census
