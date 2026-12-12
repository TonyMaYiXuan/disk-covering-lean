module

public import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverageCheck
import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage.Branch00
import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage.Branch01
import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage.Branch02
import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage.Branch03
import DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage.Branch04

@[expose] public section

namespace DiskCovering.N20.Lower.Classification.NormalForms
open DiskCovering.N20.Lower.Classification.NormalForms.FiniteCoverage
open DiskCovering.N20.Lower.Classification.CoreEnumeration Residual.Forest DiskCovering.N20.Lower.Classification.LiteralTransport

theorem branchCheck_true (branch : Fin 5) : branchCheck branch = true := by
  have casesBranch : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
    decide +kernel
  rcases casesBranch branch with rfl | rfl | rfl | rfl | rfl
  · exact branch0_checked
  · exact branch1_checked
  · exact branch2_checked
  · exact branch3_checked
  · exact branch4_checked

theorem surviving_labelled_presentation_matches (branch : Fin 5) (p : Parameter)
    (hp : LabelledPresentation branch p) (M : RawMatrix)
    (hwindow : Windows.run (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans = some M)
    (hirred : Irredundant (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
      (model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p))
    (horigin : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep = true ∨
      OriginLens.originAccept (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
        (Windows.fanNeighbors (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans) M = true) :
    modelBindingCheck branch p = true ∧
      Matching.check ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) (modelRow branch p) = true := by
  let c := DiskCovering.N20.Lower.Classification.CoreData.actual branch
  change Windows.run c.boundary p.fans = some M at hwindow
  cases hb : Windows.base c.boundary with
  | none => simp [Windows.run, hb] at hwindow
  | some initial =>
    have hrun : Windows.finishRows c.boundary ⟨initial,0,0,0⟩ p.fans = some M := by
      simpa [Windows.run, hb] using hwindow
    have hstart : windowCheckRows c.boundary (branchFans branch) c.circle c.boundary
        ⟨initial,0,0,0⟩ [] (checkFanRow branch) = true := by
      have heq := congrArg (branchCheckFrom branch) hb
      exact heq.symm.trans (branchCheck_true branch)
    have hall := windowCheckRows_sound c.boundary (branchFans branch) c.circle c.boundary
      ⟨initial,0,0,0⟩ [] (checkFanRow branch) hstart p.fans hp.count hp.fullCycle
      (fun f hf => mem_branchFans.mpr (fanOptions_iff.mpr (hp.fans f hf))) M hrun
    simp only [List.reverse_nil, List.nil_append] at hall
    have hor : (c.deep || OriginLens.originAccept c.boundary
        (Windows.fanNeighbors c.boundary p.fans) M) = true := Bool.or_eq_true_iff.mpr horigin
    unfold checkFanRow at hall
    change (if c.minimumGuards ≤ guards p.fans then
      if c.deep || OriginLens.originAccept c.boundary (Windows.fanNeighbors c.boundary p.fans) M
        then _ else true else true) = true at hall
    rw [ite_eq_left hp.guards, ite_eq_left hor] at hall
    have hmem : p.core ∈ labelledFamilies.get branch := by
      rw [labelledFamilies_get]
      exact hp.core
    have hcore := (Finset.checkAll_eq_true _ _).mp hall p.core hmem
    have hi := irredundantCheck_of _ _ hirred
    have both : (modelBindingCheck branch p &&
        Matching.check (c.boundary-1) (modelRow branch p)) = true := by
      simp only [ite_eq_left hp.degree, ite_eq_left hi] at hcore
      exact hcore
    exact Bool.and_eq_true_iff.mp both

theorem surviving_presentation_matches (branch : Fin 5) (p : Parameter)
    (hp : Presentation branch p) (M : RawMatrix)
    (hwindow : Windows.run (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans = some M)
    (hirred : Irredundant (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
      (model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p))
    (horigin : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep = true ∨
      OriginLens.originAccept (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
        (Windows.fanNeighbors (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans) M = true) :
    modelBindingCheck branch p = true ∧
      Matching.check ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) (modelRow branch p) = true := by
  exact surviving_labelled_presentation_matches branch p hp.labelled M hwindow hirred horigin

theorem surviving_presentation_transports (branch : Fin 5) (p : Parameter)
    (hp : Presentation branch p) (M : RawMatrix)
    (hwindow : Windows.run (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans = some M)
    (hirred : Irredundant (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
      (model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p))
    (horigin : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep = true ∨
      OriginLens.originAccept (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
        (Windows.fanNeighbors (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans) M = true)
    (hs : (modelRow branch p).ValidAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1))
    {r : ℝ} (x : Realization (networkAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1)
      (modelRow branch p) hs) r) :
    ∃ (index : ℕ) (target : Residual.Forest.RawRecord), Matching.targets[index]? = some target ∧
      ∃ ht : target.ValidAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1),
        Nonempty (Realization (networkAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) target ht) r) := by
  have hm := (surviving_presentation_matches branch p hp M hwindow hirred horigin).2
  exact Matching.transports ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) (modelRow branch p) hs hm x

/-- The surviving parameter has the complete generated face table and a
literal full-network binding to an actual supplied target.  All finite label
and dimension obligations are discharged by the same actual checking gate. -/
theorem surviving_presentation_binding (branch : Fin 5) (p : Parameter)
    (hp : Presentation branch p) (M : RawMatrix)
    (hwindow : Windows.run (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans = some M)
    (hirred : Irredundant (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
      (model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p))
    (horigin : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep = true ∨
      OriginLens.originAccept (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
        (Windows.fanNeighbors (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary p.fans) M = true) :
    rowsComplex (modelRow branch p).faces =
        model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p ∧
    ∃ hs : (modelRow branch p).ValidAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1),
      ∃ (index : ℕ) (target : Residual.Forest.RawRecord), Matching.targets[index]? = some target ∧
        ∃ ht : target.ValidAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1),
          Nonempty (Binding (networkAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) (modelRow branch p) hs)
            (networkAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) target ht)) := by
  obtain ⟨hmodel,hmatch⟩ := surviving_presentation_matches branch p hp M hwindow hirred horigin
  have hs := Matching.valid_of_check ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) (modelRow branch p) hmatch
  exact ⟨modelBinding_sound branch p hmodel,hs,
    Matching.check_sound ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) (modelRow branch p) hs hmatch⟩

/-- The window hypothesis of the finite theorem is discharged from the
actual complete physical model.  Only the independently named irredundancy
and common-origin obligations remain at this interface. -/
theorem realized_presentation_binding (branch : Fin 5) (p : Parameter)
    (hp : Presentation branch p) {n F : ℕ}
    (hB : (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary = n+1)
    {u : Fin n → ℝ} {r : ℝ} (G : Network 20 (n+1) F)
    (x : Realization G r) (hr : 0 ≤ r) (hrU : r ≤ radiusUpper)
    (howner : ∀ i, (G.owner i).val = i.val)
    (hangle : ∀ i, x.anchor i = Geometry.UnitDiskVoronoi.boundaryPoint (fullAngle u i))
    (hu : DiskCovering.N20.Lower.Classification.AngularGeometry.OrderedAngles u)
    (hfaces : model (n+1) (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p ⊆ WindowGeometry.networkFaces G)
    (hirred : Irredundant (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary
      (model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p))
    (horigin : ∀ M, OriginLens.Realizes (n+1) M (WindowGeometry.phase u) →
      OriginLens.MatrixShape (n+1) M → (DiskCovering.N20.Lower.Classification.CoreData.actual branch).deep = true ∨
        OriginLens.originAccept (n+1) (Windows.fanNeighbors (n+1) p.fans) M = true) :
    rowsComplex (modelRow branch p).faces =
        model (DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary (DiskCovering.N20.Lower.Classification.CoreData.actual branch).circle p ∧
    ∃ hs : (modelRow branch p).ValidAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1),
      ∃ (index : ℕ) (target : Residual.Forest.RawRecord), Matching.targets[index]? = some target ∧
        ∃ ht : target.ValidAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1),
          Nonempty (Binding (networkAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) (modelRow branch p) hs)
            (networkAt ((DiskCovering.N20.Lower.Classification.CoreData.actual branch).boundary-1) target ht)) := by
  obtain ⟨M,hwindow,hvalid,_⟩ := WindowGeometry.windows_of_network hp hB G x hr hrU
    howner hangle hu hfaces
  have hmshape := Windows.run_shape _ _ hwindow
  have ho := horigin M (by simpa [hB] using hvalid) (by simpa [hB] using hmshape)
  exact surviving_presentation_binding branch p hp M hwindow hirred (by simpa [hB] using ho)

end DiskCovering.N20.Lower.Classification.NormalForms
