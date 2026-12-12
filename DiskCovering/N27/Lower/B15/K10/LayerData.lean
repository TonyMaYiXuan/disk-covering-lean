module

public import DiskCovering.N27.Lower.B15.K10.Bundle01
public import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.Exact.Certificate.FiniteTable
meta import DiskCovering.N27.Lower.B15.K10.Bundle01
public import DiskCovering.N27.Lower.B15.Elimination.AdditionalPath.Ten
meta import DiskCovering.N27.Lower.B15.Elimination.AdditionalPath.Ten
public import DiskCovering.N27.Lower.B15.K10.LayerData.Part00
meta import DiskCovering.N27.Lower.B15.K10.LayerData.Part00
public import DiskCovering.N27.Lower.B15.K10.LayerData.Part01
meta import DiskCovering.N27.Lower.B15.K10.LayerData.Part01

@[expose] public section

namespace DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData
def code : String := LayerData.Classification.B15TenLayerData.Part0.code ++ LayerData.Classification.B15TenLayerData.Part1.code
open DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.B15.K10.Classification.B15TenFinite

def parsed := DiskCovering.N27.Lower.B15.K10.Classification.CompactB15TenLayer.decode Elimination.AdditionalPath.Residual.B15Ten.certificates code
def actual := parsed.getD (DiskCovering.N27.Lower.B15.K10.Classification.CompactB15TenLayer.empty Elimination.AdditionalPath.Residual.B15Ten.certificates)
def table : Table 1167 14767 1832 := { actual with paths := Elimination.AdditionalPath.Residual.B15Ten.certificates }
theorem decoded : parsed.isSome=true := by native_decide
abbrev source := table.source
abbrev wordEarly := table.wordEarly
abbrev outerEarly := table.outerEarly
abbrev slot := table.slot
abbrev word := table.word
abbrev ear := table.ear
abbrev chordCount := table.chordCount
abbrev chord := table.chord
abbrev blocked := table.blocked
abbrev late := table.late

theorem paths_binding : table.paths=Elimination.AdditionalPath.Residual.B15Ten.certificates := by
  rfl

theorem paths_checked : ∀ i,(table.paths i).check=true := by
  rw [paths_binding]
  exact Elimination.AdditionalPath.Residual.B15Ten.checked

section
open Elimination.Residual.B15TenAnnulus
variable {p n m : ℕ}

def allowedWith (neighbors : Fin 10 → Finset (Fin 15)) (a b : Fin 10) : Bool :=
  let A := neighbors a
  let B := neighbors b
  decide (a < b ∧ DiskCovering.Exact.Certificate.TwoDeepGraph.rim a b = false ∧ Disjoint A B) &&
    A.checkAll (fun i => B.checkAll (fun j => decide (DiskCovering.N27.Lower.Classification.ShortPaths.cyclicSpan i j ≤ 5)))

theorem allowedWith_eq (w : Fin 2967) (e : EarChoice) (a b : Fin 10) :
    allowedWith (near w e) a b = decide (AllowedChord w e a b) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  simp only [allowedWith, AllowedChord, Bool.and_eq_true, decide_eq_true_eq,
    Finset.checkAll_eq_true, and_assoc]

def nearWith (faces : Finset (Finset ℕ)) (j : Fin 10) : Finset (Fin 15) :=
  let incident := faces.filter (fun f => 15+j.val∈f)
  Finset.univ.filter (fun a => ∃ f∈incident,a.val∈f)

def adjacencyWith (faces : Finset (Finset ℕ)) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (a b : Fin 27) : Bool :=
  if ha : 15≤a.val then
    if hb : 15≤b.val then d.adj ⟨a.val-15,by have := a.isLt;omega⟩
      ⟨b.val-15,by have := b.isLt;omega⟩
    else decide (a≠b ∧ ∃ f∈faces,a.val∈f ∧ b.val∈f)
  else decide (a≠b ∧ ∃ f∈faces,a.val∈f ∧ b.val∈f)

theorem adjacencyWith_eq (w : Fin 2967) (e : EarChoice) (d : DiskCovering.Exact.Certificate.TwoDeepGraph.Data 10)
    (a b : Fin 27) :
    adjacencyWith (collarFaces (present e) w ∪ earFaces e) d a b = adjacency w e d a b := rfl

/-- Reuse the physical collar and its shell-neighbor sets within one state. -/
def formatAtFast (t : Table p n m) (s : Fin m) : Bool :=
  let w := t.word s
  let e := t.ear s
  let collar := collarFaces (present e) w
  let neighbors := Vector.ofFn (nearWith collar)
  let faces := collar ∪ earFaces e
  decide (∀ a b, allowedWith neighbors.get a b = true →
    (∃ i : Fin 13, i.val < (t.chordCount s).val ∧ t.chord s i = (a,b)) ∨
    blockedChord (t.blocked s) a b = true) &&
  (t.blocked s).all (fun z =>
    (t.source z.2).required.all (fun pair => decide (pair.1 = pair.2) ||
      adjacencyWith faces (singleChord z.1.1 z.1.2) pair.1 pair.2))

set_option maxHeartbeats 200000 in
theorem formatAt_eq_fast (t : Table p n m) (s : Fin m) :
    t.formatAt s = formatAtFast t s := by
  have h (w : Fin 2967) (e : EarChoice) : nearWith (collarFaces (present e) w) = near w e := by
    funext j
    ext a
    simp only [nearWith, near, nearGeneral, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f,⟨hf,hj⟩,ha⟩
      exact ⟨f,hf,ha,hj⟩
    · rintro ⟨f,hf,ha,hj⟩
      exact ⟨f,⟨hf,hj⟩,ha⟩
  unfold B15TenFinite.Table.formatAt formatAtFast
  apply congrArg₂ (· && ·)
  · apply decide_eq_decide.mpr
    simp only [DiskCovering.Exact.Certificate.FiniteTable.vector_get_ofFn, h, allowedWith_eq, decide_eq_true_eq]
  · simp only [adjacencyWith_eq, B15TenFinite.Source.supported]

def formatCheckFast (t : Table p n m) : Bool :=
  (List.finRange m).all (formatAtFast t)

theorem formatCheck_eq_fast (t : Table p n m) :
    t.formatCheck = formatCheckFast t := by
  unfold B15TenFinite.Table.formatCheck formatCheckFast
  exact congrArg (List.all (List.finRange m)) (funext (formatAt_eq_fast t))
end

private theorem formatFast_checked : formatCheckFast table = true := by native_decide

theorem format_checked : table.formatCheck=true :=
  (formatCheck_eq_fast table).trans formatFast_checked

end DiskCovering.N27.Lower.B15.K10.Classification.B15TenLayerData
