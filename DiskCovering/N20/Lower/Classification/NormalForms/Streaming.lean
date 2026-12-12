module

public import DiskCovering.N20.Lower.Classification.NormalForms.Parameters
meta import DiskCovering.N20.Lower.Classification.NormalForms.Parameters

@[expose] public section

/-! Streaming finite checks over the complete parameter domain.  No array of
5.6 million full face tables is constructed.  This is a change of evaluation
order only: `parameterCheck_sound` covers every honest complete presentation.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms

def checkRows (options : List Fan) : ℕ → ℕ → (FanRow → Bool) → Bool
  | 0,remaining,accept => if remaining = 0 then accept [] else true
  | slots+1,remaining,accept => options.all (fun fan =>
      if weight fan ≤ remaining then
        checkRows options slots (remaining-weight fan) (fun rest => accept (fan::rest))
      else true)

theorem checkRows_sound (options : List Fan) (slots remaining : ℕ)
    (accept : FanRow → Bool) (hc : checkRows options slots remaining accept = true)
    (row : FanRow) (hlen : row.length = slots) (hw : rowWeight row = remaining)
    (hall : ∀ fan ∈ row, fan ∈ options) : accept row = true := by
  induction slots generalizing row remaining accept with
  | zero =>
    have hnil : row = [] := by
      cases row with
      | nil => rfl
      | cons _ _ => simp at hlen
    have hrem : remaining = 0 := by simpa [hnil,rowWeight] using hw.symm
    simpa [checkRows,hrem,hnil] using hc
  | succ slots ih =>
    cases row with
    | nil => simp at hlen
    | cons fan rest =>
      have htailLen : rest.length = slots := by simpa using hlen
      have hweight : weight fan + rowWeight rest = remaining := by
        simpa [rowWeight] using hw
      have hbound : weight fan ≤ remaining := by omega
      have hh := List.all_eq_true.mp hc fan (hall fan (by simp))
      have hcheck : checkRows options slots (remaining-weight fan)
          (fun tail => accept (fan::tail)) = true := by simpa [hbound] using hh
      exact ih (remaining := remaining-weight fan) (accept := fun tail => accept (fan::tail))
        (row := rest) hcheck htailLen (by omega)
        (fun f hf => hall f (by simp [hf]))

def parameterCheck (branch : Fin 5) (accept : Parameter → Bool) : Bool :=
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  let options := (branchFans branch)
  c.representatives.all (fun core =>
    checkRows options c.circle c.boundary (fun fans =>
      if c.minimumGuards ≤ guards fans ∧ degreeOK core fans then accept ⟨core,fans⟩ else true))

theorem parameterCheck_sound (branch : Fin 5) (accept : Parameter → Bool)
    (hc : parameterCheck branch accept = true) (p : Parameter)
    (hp : Presentation branch p) : accept p = true := by
  have hcore := List.all_eq_true.mp hc p.core hp.core
  have hrow := checkRows_sound
    (branchFans branch)
    (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
    (fun fans => if (DiskCovering.N20.Lower.Classification.CoreData.actual branch).minimumGuards ≤ guards fans ∧ degreeOK p.core fans
      then accept ⟨p.core,fans⟩ else true)
    hcore p.fans hp.count hp.fullCycle
    (fun fan hfan => mem_branchFans.mpr (fanOptions_iff.mpr (hp.fans fan hfan)))
  simpa [hp.guards,hp.degree] using hrow

/-- Polynomial coefficient table indexed by total original outer steps and
number of nonempty fans.  Cap triangulations contribute separate choices. -/
def coefficientTable (B k : ℕ) (core : DiskCovering.N20.Lower.Classification.CoreEnumeration.Complex)
    (options : List Fan) : Array ℕ := Id.run do
  let width := k+1
  let mut p := (Array.replicate ((B+1)*width) 0).set! 0 1
  for v in List.range k do
    let mut q := Array.replicate ((B+1)*width) 0
    for fan in options do
      if 4 ≤ (coreNeighbors core v).card + fan.length + 1 then
        let w := weight fan
        let g := if fan.isEmpty then 0 else 1
        for oldWeight in List.range (B+1) do
          for oldGuards in List.range width do
            if oldWeight+w ≤ B ∧ oldGuards+g ≤ k then
              let source := oldWeight*width+oldGuards
              let target := (oldWeight+w)*width+oldGuards+g
              q := q.set! target (q.getD target 0 + p.getD source 0)
    p := q
  return p

def coefficientCount (branch : Fin 5) : ℕ :=
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  let options := (branchFans branch)
  (c.representatives.map (fun core =>
    let p := coefficientTable c.boundary c.circle core options
    ((List.range (c.circle+1)).filter (fun g => decide (c.minimumGuards ≤ g))).foldl
      (fun total g => total + p.getD (c.boundary*(c.circle+1)+g) 0) 0)).sum

/-- Exact evaluation of the five complete coefficient products.  This count
is ancillary: the completeness theorem uses the explicit presentations and
streaming universal checker above, never a count equality. -/
theorem coefficient_counts :
    (List.ofFn (fun i : Fin 5 => coefficientCount i)) =
      [41068,3192,1142616,135180,4334669] := by
  native_decide

theorem coefficient_total :
    (List.ofFn (fun i : Fin 5 => coefficientCount i)).sum = 5656725 := by
  rw [coefficient_counts]
  norm_num

end DiskCovering.N20.Lower.Classification.NormalForms
