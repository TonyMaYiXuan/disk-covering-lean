module

public import DiskCovering.N12.Lower.Classification.Cardinality
public import DiskCovering.N12.Lower.Classification.RootFace
public import DiskCovering.N12.Lower.Classification.InteriorRecovery

@[expose] public section

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.N12.Lower.Energy.Metric
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def HasFacePair (fs : List Face) (u v : ℕ) : Prop :=
  ∃ f ∈ fs, u ∈ faceVertices f ∧ v ∈ faceVertices f

theorem hasFacePair_perm {fs gs : List Face} (hp : fs.Perm gs) (u v : ℕ) :
    HasFacePair fs u v ↔ HasFacePair gs u v := by
  constructor
  · rintro ⟨f,hf,hu,hv⟩
    exact ⟨f,hp.mem_iff.mp hf,hu,hv⟩
  · rintro ⟨f,hf,hu,hv⟩
    exact ⟨f,hp.mem_iff.mpr hf,hu,hv⟩

def LegalState.IsInterior {B I : ℕ} (s : LegalState B I) : Prop :=
  B ≤ s.legal.rootThirdNat

def InteriorStates (B I : ℕ) := {s : LegalState B I // s.IsInterior}
def BoundaryStates (B I : ℕ) := {s : LegalState B I // ¬ s.IsInterior}

noncomputable instance (B I : ℕ) : Fintype (InteriorStates B I) := by
  unfold InteriorStates
  infer_instance

noncomputable instance (B I : ℕ) : Fintype (BoundaryStates B I) := by
  unfold BoundaryStates
  infer_instance

def legalStatePartition (B I : ℕ) :
    LegalState B I ≃ BoundaryStates B I ⊕ InteriorStates B I where
  toFun := fun s => if h : s.IsInterior then .inr ⟨s,h⟩ else .inl ⟨s,h⟩
  invFun := fun s => match s with | .inl t => t.val | .inr t => t.val
  left_inv := by intro s; dsimp only; split_ifs <;> rfl
  right_inv := by
    intro s
    cases s with
    | inl s => simp only [dite_eq_right s.property]; rfl
    | inr s => simp only [dite_eq_left s.property]; rfl

theorem card_legalState_partition (B I : ℕ) :
    Fintype.card (LegalState B I) =
      Fintype.card (BoundaryStates B I)+Fintype.card (InteriorStates B I) := by
  rw [Fintype.card_congr (legalStatePartition B I),Fintype.card_sum]

def LegalState.interiorRoot {B I : ℕ} (s : LegalState B I) (hs : s.IsInterior) :
    InteriorRoot s.legal where
  vertex := s.legal.rootThird
  interior := hs
  face := s.legal.rootFaceIndex
  face_eq := by
    have hb := s.legal.boundary_ge_three
    have hf := s.legal.sorted_faces _ (List.get_mem _ s.legal.rootFaceIndex)
    have hthird : B ≤ s.legal.rootThirdNat := hs
    have hsorted : 0 < B-1 ∧ B-1 < s.legal.rootThird.val := by
      change 0 < B-1 ∧ B-1 < s.legal.rootThirdNat
      omega
    apply sorted_face_eq_of_vertices ⟨hf.1,hf.2.1⟩
      hsorted
    exact s.legal.rootFace_vertices

def BadChild (B I : ℕ) (s : LegalState (B+1) (I-1)) : Prop :=
  HasFacePair s.faces 0 (B-1)

def BadChildStates (B I : ℕ) := {s : LegalState (B+1) (I-1) // BadChild B I s}

noncomputable instance (B I : ℕ) : Fintype (BadChildStates B I) := by
  unfold BadChildStates
  infer_instance

theorem interior_child_good {B I : ℕ} {fs : List Face} {h : LegalDisk B I fs}
    (r : InteriorRoot h) : ¬ BadChild B I (LegalState.ofFaces r.child_legal) := by
  intro hb
  have hp := (hasFacePair_perm (LegalState.faces_perm_ofFaces r.child_legal) 0 (B-1)).mp hb
  obtain ⟨f,hf,h0,h1⟩ := hp
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hf
  apply r.child_forbidden_root_edge
  refine ⟨?_,k,?_,?_⟩
  · intro he
    have hv := congrArg Fin.val he
    have hB := h.boundary_ge_three
    change 0 = B-1 at hv
    omega
  · change r.newLeft.val ∈ faceVertices (r.childFaces.get k)
    simpa only [hk,InteriorRoot.newLeft] using h0
  · change r.newRight.val ∈ faceVertices (r.childFaces.get k)
    simpa only [hk,InteriorRoot.newRight] using h1

def interiorDelete {B I : ℕ} (s : InteriorStates B I) :
    InteriorChildren I (LegalState (B+1) (I-1)) (BadChild B I) :=
  let r := s.val.interiorRoot s.property
  (⟨r.vertex.val-B,by have hl := r.interior; have hu := r.vertex.isLt; omega⟩,
    ⟨LegalState.ofFaces r.child_legal,interior_child_good r⟩)

theorem interiorDelete_injective {B I : ℕ} :
    Function.Injective (@interiorDelete B I) := by
  intro s t he
  let rs := s.val.interiorRoot s.property
  let rt := t.val.interiorRoot t.property
  have hv : rs.vertex.val = rt.vertex.val := by
    have hh := congrArg (fun z => z.1.val) he
    change rs.vertex.val-B = rt.vertex.val-B at hh
    have hs := rs.interior
    have ht := rt.interior
    omega
  have hc : LegalState.ofFaces rs.child_legal = LegalState.ofFaces rt.child_legal :=
    congrArg (fun z => z.2.val) he
  have hp := (LegalState.ofFaces_eq_iff rs.child_legal rt.child_legal).mp hc
  have hparents := interior_recovery rs rt hv hp
  apply Subtype.ext
  exact LegalState.eq_of_faces_perm hparents

theorem interior_states_card_le (B I : ℕ) :
    Fintype.card (InteriorStates B I) ≤
      I*(Fintype.card (LegalState (B+1) (I-1))-Fintype.card (BadChildStates B I)) := by
  have h := Fintype.card_le_of_injective (@interiorDelete B I) interiorDelete_injective
  simpa only [card_InteriorChildren,BadChildStates] using h

/-- Boundary and interior injections combine before any numerical count
is substituted.  This isolates the only remaining boundary-map obligation. -/
theorem legal_card_le_of_boundary_injection {B I : ℕ}
    (boundaryDelete : BoundaryStates B I → SplitChildren B I)
    (hb : Function.Injective boundaryDelete) :
    Fintype.card (LegalState B I) ≤ Fintype.card (SplitChildren B I)+
      I*(Fintype.card (LegalState (B+1) (I-1))-Fintype.card (BadChildStates B I)) := by
  rw [card_legalState_partition]
  exact Nat.add_le_add (Fintype.card_le_of_injective boundaryDelete hb)
    (interior_states_card_le B I)

end
end DiskCovering.N12.Lower.Classification
