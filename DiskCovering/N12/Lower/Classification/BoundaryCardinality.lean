module

public import DiskCovering.N12.Lower.Classification.BoundaryRecovery
public import DiskCovering.N12.Lower.Classification.InteriorCardinality

@[expose] public section

/-! The actual boundary branch of the root-face recurrence. The output
retains the boundary root label, the selected original interior labels,
and both complete child states. A deterministic recovery expression proves
injectivity; no claim of surjectivity of arbitrary gluing is needed. -/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
attribute [local instance] Classical.propDecidable

def transportCounted {B I B' I' : ℕ} (hB : B=B') (hI : I=I')
    (s : CountedState B I) : CountedState B' I' := by
  cases hB
  cases hI
  exact s

@[simp] private theorem transportCounted_faces {B I B' I' : ℕ}
    (hB : B=B') (hI : I=I') (s : CountedState B I) :
    (transportCounted hB hI s).faces=s.faces := by
  cases hB
  cases hI
  rfl

/-- The recovery map is defined on the entire finite output space. Its
inputs contain only labelled finite disk states and a label subset. -/
def restoreFromFaces (B I : ℕ) (k : Fin B) (S : Finset (Fin I))
    (leftFaces rightFaces : List Face) : Finset (Finset ℕ) :=
  insert ({0,k.val,B-1} : Finset ℕ)
    (mappedFaceImage (BoundaryRoot.leftOldLabel B I k.val S k.isLt) leftFaces ∪
      mappedFaceImage (BoundaryRoot.rightOldLabel B I k.val S k.isLt) rightFaces)

def restoreSplit {B I : ℕ} (z : SplitChildren B I) : Finset (Finset ℕ) :=
  let k := z.1.val+1
  let S := z.2.2.1.val
  let hk : k<B := by have h := z.1.isLt; dsimp [k]; omega
  restoreFromFaces B I ⟨k,hk⟩ S z.2.2.2.1.faces z.2.2.2.2.faces

namespace BoundaryRoot
variable {B I : ℕ} {fs : List Face} {D : LegalDisk B I fs} (r : BoundaryRoot D)

def splitChildren : SplitChildren B I :=
  let k : Fin (B-2) := ⟨r.vertex.val-1,by have h := r.boundary; omega⟩
  let j : Fin (I+1) := ⟨r.interiorPartition.card,by
    have h := DiskCovering.N12.Lower.Classification.PartitionLabels.card_le r.interiorPartition
    omega⟩
  let S : LabelSubset I j.val := ⟨r.interiorPartition,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩
  ⟨k,j,S,
    transportCounted (by dsimp [sideBoundaryCount,k]; have h := r.boundary; omega)
      (Eq.refl r.interiorPartition.card) (r.childState false),
    transportCounted (by dsimp [sideBoundaryCount,k]; have h := r.boundary; omega)
      (Eq.refl (I-r.interiorPartition.card)) (r.childState true)⟩

/-- Applying the fixed recovery map to the actual two children gives the
complete original labelled face set, including the removed root triangle. -/
theorem splitChildren_recovery : faceImage fs=restoreSplit r.splitChildren := by
  have hroot : r.vertex.val-1+1=r.vertex.val := Nat.sub_add_cancel r.boundary.1
  have hl : r.splitChildren.2.2.2.1.faces = (r.childState false).faces := by
    dsimp only [splitChildren]
    exact transportCounted_faces _ _ _
  have hr : r.splitChildren.2.2.2.2.faces = (r.childState true).faces := by
    dsimp only [splitChildren]
    exact transportCounted_faces _ _ _
  rw [r.restore_pure_labels]
  change restoreFromFaces B I ⟨r.vertex.val,r.vertex_lt⟩ r.interiorPartition
    (r.childState false).faces (r.childState true).faces = _
  unfold restoreSplit
  rw [hl,hr]
  let recovered (k : Fin B) := restoreFromFaces B I k r.interiorPartition
    (r.childState false).faces (r.childState true).faces
  exact congrArg recovered (show (⟨r.vertex.val,r.vertex_lt⟩ : Fin B) =
    ⟨r.vertex.val-1+1,by have hb := r.boundary; omega⟩ from Fin.ext hroot.symm)

end BoundaryRoot

def LegalState.boundaryRoot {B I : ℕ} (s : LegalState B I) (hs : ¬s.IsInterior) :
    BoundaryRoot s.legal :=
  boundaryRootOfThird s.legal (by
    rcases s.legal.root_third_dichotomy with hb | hi
    · exact hb
    · exact False.elim (hs hi.1))

/-- Actual deletion map in the boundary branch. The lower bound on B is
included to match the uniform finite-count induction interface. -/
def boundaryDelete {B I : ℕ} (_hB : 3 ≤ B) (s : BoundaryStates B I) : SplitChildren B I :=
  (s.val.boundaryRoot s.property).splitChildren

theorem boundaryDelete_recovery {B I : ℕ} (hB : 3 ≤ B) (s : BoundaryStates B I) :
    faceImage s.val.faces=restoreSplit (boundaryDelete hB s) :=
  (s.val.boundaryRoot s.property).splitChildren_recovery

/-- Equal finite children, with the root and subset labels retained, imply
equal original legal states. This closes the boundary root-recurrence
upper bound without imposing any further geometry hypothesis. -/
theorem boundaryDelete_injective {B I : ℕ} (hB : 3 ≤ B) :
    Function.Injective (@boundaryDelete B I hB) := by
  intro s t he
  apply Subtype.ext
  apply LegalState.eq_of_faces_perm
  apply s.val.legal.faces_perm_of_faceImage_eq t.val.legal
  calc
    faceImage s.val.faces = restoreSplit (boundaryDelete hB s) := boundaryDelete_recovery hB s
    _ = restoreSplit (boundaryDelete hB t) := congrArg restoreSplit he
    _ = faceImage t.val.faces := (boundaryDelete_recovery hB t).symm

theorem boundary_states_card_le {B I : ℕ} (hB : 3 ≤ B) :
    Fintype.card (BoundaryStates B I) ≤ Fintype.card (SplitChildren B I) :=
  Fintype.card_le_of_injective (boundaryDelete hB) (boundaryDelete_injective hB)

end
end DiskCovering.N12.Lower.Classification
