module

public import DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
meta import DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks
public import DiskCovering.N27.Lower.Classification.BoundarySourceRealization
meta import DiskCovering.N27.Lower.Classification.BoundarySourceRealization
public import DiskCovering.N27.Lower.B16.K8.SourceFaces
meta import DiskCovering.N27.Lower.B16.K8.SourceFaces
public import DiskCovering.N27.Lower.B16.K8.BalancedPayments
meta import DiskCovering.N27.Lower.B16.K8.BalancedPayments

@[expose] public section

/-! Symmetric copies of all balanced-layer sources use their original
continuous certificates. A literal check binds one complete permutation,
the corresponding angle frame, and every required rod to the target faces. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Residual Elimination.Residual.B16EightRelabel DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.Classification.BoundarySourceRealization
set_option maxHeartbeats 0
set_option maxRecDepth 65536

def ownerLabel (i : Fin 16) : Fin 27 := i.castAdd 11
def shellLabel (j : Fin 8) : Fin 27 := ⟨16+j.val,by omega⟩
def deepLabel (d : Fin 3) : Fin 27 := ⟨24+d.val,by omega⟩

abbrev entry := DiskCovering.N27.Lower.B16.K8.Classification.B16EightBalancedPayments.entry
abbrev data := DiskCovering.N27.Lower.B16.K8.Classification.B16EightBalancedPayments.data

theorem data_binding (i : Fin 116) : data i = (entry i).certificate.data :=
  DiskCovering.N27.Lower.B16.K8.Classification.B16EightBalancedPayments.binding i

def mapping (i : Fin 116) : Residual.SourceGraphMap.Map 27 where
  center := fun v => sourceVertex i (DiskCovering.N27.Lower.Classification.BoundarySourceRealization.label v)
  image := fun f j =>
    let row := (data i).geometry.faces.getD f []
    sourceVertex i (DiskCovering.N27.Lower.Classification.BoundarySourceRealization.label (row.getD j.val (row.getD 0 0)))

def relativeChecked (i : Fin 116) : Bool :=
  DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.check (mapping i)
    (DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.canonical (owner (sourceRelabel i)) (sourceFaces i)) (data i)

private def rangeIndex (low width : ℕ) (h : low + width ≤ 116) (j : Fin width) : Fin 116 :=
  ⟨low + j.val, by omega⟩

private theorem ofRange {low width : ℕ} (safe : low + width ≤ 116)
    (h : ∀ j : Fin width, relativeChecked (rangeIndex low width safe j) = true)
    (i : Fin 116) (left : low ≤ i.val) (right : i.val < low + width) : relativeChecked i = true := by
  let j : Fin width := ⟨i.val - low, by omega⟩
  have he : rangeIndex low width safe j = i := by
    apply Fin.ext
    change low + (i.val - low) = i.val
    omega
  exact he ▸ h j

private theorem range000 : ∀ j : Fin 24,
    relativeChecked (rangeIndex 0 24 (by decide) j) = true := by native_decide

private theorem range024 : ∀ j : Fin 23,
    relativeChecked (rangeIndex 24 23 (by decide) j) = true := by native_decide

private theorem range047 : ∀ j : Fin 23,
    relativeChecked (rangeIndex 47 23 (by decide) j) = true := by native_decide

private theorem range070 : ∀ j : Fin 23,
    relativeChecked (rangeIndex 70 23 (by decide) j) = true := by native_decide

private theorem range093 : ∀ j : Fin 23,
    relativeChecked (rangeIndex 93 23 (by decide) j) = true := by native_decide

private theorem relative_checked (i : Fin 116) : relativeChecked i = true := by
  by_cases below24 : i.val < 24
  · exact ofRange (by decide) range000 i (by omega) (by omega)
  by_cases below47 : i.val < 47
  · exact ofRange (by decide) range024 i (by omega) (by omega)
  by_cases below70 : i.val < 70
  · exact ofRange (by decide) range047 i (by omega) (by omega)
  by_cases below93 : i.val < 93
  · exact ofRange (by decide) range070 i (by omega) (by omega)
  exact ofRange (by decide) range093 i (by omega) (by omega)

private def dihedral (r : Elimination.Residual.B16EightRelabel.Data) : DiskCovering.N27.Lower.Exact.BoundaryDihedral.Data 16 8 :=
  ⟨r.ownerReverse, r.ownerBase, r.shellReverse, r.shellBase⟩

theorem mapping_checked (i : Fin 116) (r : Elimination.Residual.B16EightRelabel.Data) :
    (mapping i).check
      (faceGraph (ownerEquiv r) (frame (compose r (sourceRelabel i))) (sourceFaces i)) (data i)=true :=
  DiskCovering.N27.Lower.Classification.B15B16FramedMapChecks.check_target (mapping i) (data i) (owner (sourceRelabel i))
    (sourceFaces i) (ownerEquiv r) (toBoundary (compose r (sourceRelabel i)))
    (DiskCovering.N27.Lower.Exact.BoundaryDihedral.owner_compose (by decide) (dihedral r)
      (dihedral (sourceRelabel i))) (relative_checked i)

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (hc : C.ownerCycle.count=16)

theorem excluded (i : Fin 116) (r : Elimination.Residual.B16EightRelabel.Data)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin 16,vertex (ownerLabel j)=Residual.CompetitorGeometry.owner C hc (owner r j))
    (hf : FacesRealized C vertex (sourceFaces i)) : False := by
  apply DiskCovering.N27.Lower.Classification.BoundarySourceRealization.faces_excluded C hc (entry i) (DiskCovering.N27.Lower.B16.K8.Classification.B16EightBalancedPayments.actual_check i)
    (ownerEquiv r) (frame (compose r (sourceRelabel i))) (frame_valid _)
    (sourceFaces i) (mapping i) (by simpa only [data_binding i] using mapping_checked i r)
    vertex ?_ hf
  intro j
  have he : DiskCovering.N27.Lower.Classification.BoundarySourceRealization.ownerLabel j=ownerLabel j := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (by have := j.isLt; omega)
  rw [he]
  exact ho j

end
end DiskCovering.N27.Lower.B16.K8.Classification.B16EightSourceRealization
