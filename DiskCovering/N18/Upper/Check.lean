module

public import DiskCovering.N18.Upper.Data
meta import DiskCovering.N18.Upper.Data

@[expose] public section

namespace DiskCovering.N18.Upper

theorem centralData_size : centralData.size = 22 := by decide +kernel
def central (i : Fin 22) : CenterPatch :=
  actual.central i

def patchFace (i : Fin 46) : Geometry.Rod.MeshCertificate.Face := actual.patchFace i

def Certificate.bodyCheck (c : Certificate) : Bool :=
  (List.finRange 22).all (fun i => (c.central i).check) &&
  c.rewrites.all stepCheck &&
  decide (Geometry.Rod.MeshCertificate.run c.rewrites initialFaces = c.terminal.map Prod.fst) &&
  c.terminal.all (fun row => decide (row.1 = (c.patchFace row.2).normalize)) &&
  (List.finRange 10).all (fun i => decide (0 < (orientBounds 0 (i.val+1) (i.val+2)).lo)) &&
  (List.finRange 12).all arcCheck

def check (c : Certificate) : Bool :=
  decide (c.centerData.size = 22) && c.bodyCheck

/-- Actual 18 insertions, 47 flips, 46 final triangles and all same-root
interval checks. -/
theorem actual_check : check actual = true := by native_decide

theorem check_sound (h : check actual = true) :
    (∀ i : Fin 22, (central i).check = true) ∧
    (∀ s ∈ steps, stepCheck s = true) ∧
    Geometry.Rod.MeshCertificate.run steps initialFaces = finalRows.map Prod.fst ∧
    (∀ row ∈ finalRows, row.1 = (patchFace row.2).normalize) ∧
    (∀ i : Fin 10, 0 < (orientBounds 0 (i.val+1) (i.val+2)).lo) ∧
    (∀ i : Fin 12, arcCheck i = true) := by
  simp only [check,Bool.and_eq_true] at h
  have hb := h.2
  simp only [Certificate.bodyCheck,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,List.mem_finRange,true_implies] at hb
  exact ⟨hb.1.1.1.1.1,hb.1.1.1.1.2,hb.1.1.1.2,hb.1.1.2,hb.1.2,hb.2⟩

theorem source_faces_binding (i : Fin 22) :
    ((List.finRange 3).map (central i).centers).toFinset =
      (let f := Root.centerFaces[i.val]'(by
        have hs : Root.centerFaces.size = 22 := by decide +kernel
        rw [hs]; exact i.isLt)
       [f.1,f.2.1,f.2.2]).toFinset := by
  revert i; native_decide

end DiskCovering.N18.Upper
