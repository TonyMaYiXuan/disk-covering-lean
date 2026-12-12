module

public import DiskCovering.N12.Lower.Classification.BadGlue
public import DiskCovering.N12.Lower.Classification.ComplexRecovery

@[expose] public section

/-!
# Injectivity of the actual bad-child construction

The interior-label subset is recovered from the component containing
outer boundary vertex `B` after deleting `0` and `B-1`.  The complete
left and right face sets are then recovered, and the injective source
label maps are undone.  No vertex partition is supplied as an additional
output witness.
-/

namespace DiskCovering.N12.Lower.Classification.FiniteComplexGlue
open DiskCovering.N12.Lower.Geometry.FiniteComplexGlue (SameFaces mappedFaces mapped_mem_apply)

open scoped Classical
noncomputable section

theorem sameFaces_unmap {V W F G : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ↪ W) (s : F → Finset V) (t : G → Finset V)
    (h : SameFaces (mappedFaces e s) (mappedFaces e t)) : SameFaces s t := by
  have undo (f : F) (g : G) (he : mappedFaces e s f = mappedFaces e t g) : s f = t g := by
    ext v
    have hm : e v ∈ mappedFaces e s f ↔ e v ∈ mappedFaces e t g := by rw [he]
    simpa only [mapped_mem_apply] using hm
  constructor
  · intro f
    obtain ⟨g,hg⟩ := h.1 f
    exact ⟨g,undo f g hg⟩
  · intro g
    obtain ⟨f,hf⟩ := h.2 g
    exact ⟨f,undo f g hf⟩

end
end DiskCovering.N12.Lower.Classification.FiniteComplexGlue

namespace DiskCovering.N12.Lower.Classification

open DiskCovering.N12.Lower.Classification.FiniteComplexGlue DiskCovering.N12.Lower.Geometry.FiniteComplexGlue
open scoped Classical

noncomputable section

namespace BadChildren

variable {B I : ℕ} (hB : 3 ≤ B) (x y : BadChildren B I)

theorem systems_same_of_glued_perm (hp : (x.gluedFaces hB).Perm (y.gluedFaces hB)) :
    SameFaces (x.gluedSystem hB) (y.gluedSystem hB) :=
  DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.SameFaces.of_image_eq (DiskCovering.N12.Lower.Classification.ComplexRecovery.face_image_eq_of_rows_perm
    (x.gluedSystem hB) (x.gluedCard hB) (y.gluedSystem hB) (y.gluedCard hB) hp)

theorem recover_left_occurs (hs : SameFaces (x.gluedSystem hB) (y.gluedSystem hB)) :
    ∀ v, Occurs (x.leftSystem hB) v ↔ Occurs (y.leftSystem hB) v := by
  obtain ⟨xf,hxa,hxb⟩ := DiskCovering.N12.Lower.Classification.BadPartitionGlue.left_common_edge x.labelSet x.labelSet_card hB x.leftLegal
  obtain ⟨yf,hya,hyb⟩ := DiskCovering.N12.Lower.Classification.BadPartitionGlue.left_common_edge y.labelSet y.labelSet_card hB y.leftLegal
  exact left_occurs_recovered (x.leftSystem hB) (x.rightSystem hB)
    (y.leftSystem hB) (y.rightSystem hB)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.commonLeft B (I-1)) (DiskCovering.N12.Lower.Classification.BadPartitionGlue.commonRight B (I-1) hB)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.marker B (I-1)) hs
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.only_common_vertices x.labelSet x.labelSet_card hB x.leftLegal (x.rightLegal hB))
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.only_common_vertices y.labelSet y.labelSet_card hB y.leftLegal (y.rightLegal hB))
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.left_away_connected x.labelSet x.labelSet_card hB x.leftLegal)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.left_away_connected y.labelSet y.labelSet_card hB y.leftLegal)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.marker_ne_left hB) (DiskCovering.N12.Lower.Classification.BadPartitionGlue.marker_ne_right hB)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.marker_occurs x.labelSet x.labelSet_card hB x.leftLegal)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.marker_occurs y.labelSet y.labelSet_card hB y.leftLegal)
    ⟨xf,hxa⟩ ⟨xf,hxb⟩ ⟨yf,hya⟩ ⟨yf,hyb⟩

theorem recover_labelSet (hs : SameFaces (x.gluedSystem hB) (y.gluedSystem hB)) :
    x.labelSet = y.labelSet := by
  ext v
  have hx := DiskCovering.N12.Lower.Classification.BadPartitionGlue.left_occurs_interior x.labelSet x.labelSet_card hB x.leftLegal v
  have hy := DiskCovering.N12.Lower.Classification.BadPartitionGlue.left_occurs_interior y.labelSet y.labelSet_card hB y.leftLegal v
  exact hx.symm.trans ((recover_left_occurs hB x y hs _).trans hy)

theorem recover_right_occurs (hs : SameFaces (x.gluedSystem hB) (y.gluedSystem hB)) :
    ∀ v, Occurs (x.rightSystem hB) v ↔ Occurs (y.rightSystem hB) v := by
  obtain ⟨xf,hxa,hxb⟩ := DiskCovering.N12.Lower.Classification.BadPartitionGlue.right_common_edge x.labelSet x.labelSet_card hB (x.rightLegal hB)
  obtain ⟨yf,hya,hyb⟩ := DiskCovering.N12.Lower.Classification.BadPartitionGlue.right_common_edge y.labelSet y.labelSet_card hB (y.rightLegal hB)
  exact right_occurs_recovered (x.leftSystem hB) (x.rightSystem hB)
    (y.leftSystem hB) (y.rightSystem hB)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.commonLeft B (I-1)) (DiskCovering.N12.Lower.Classification.BadPartitionGlue.commonRight B (I-1) hB)
    (recover_left_occurs hB x y hs)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.only_common_vertices x.labelSet x.labelSet_card hB x.leftLegal (x.rightLegal hB))
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.only_common_vertices y.labelSet y.labelSet_card hB y.leftLegal (y.rightLegal hB))
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.covers_sites x.labelSet x.labelSet_card hB x.leftLegal (x.rightLegal hB))
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.covers_sites y.labelSet y.labelSet_card hB y.leftLegal (y.rightLegal hB))
    ⟨xf,hxa⟩ ⟨xf,hxb⟩ ⟨yf,hya⟩ ⟨yf,hyb⟩

theorem recover_left_faces (hs : SameFaces (x.gluedSystem hB) (y.gluedSystem hB)) :
    SameFaces (x.leftSystem hB) (y.leftSystem hB) :=
  side_faces_recovered (x.leftSystem hB) (x.rightSystem hB)
    (y.leftSystem hB) (y.rightSystem hB)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.commonLeft B (I-1)) (DiskCovering.N12.Lower.Classification.BadPartitionGlue.commonRight B (I-1) hB)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.common_ne hB) hs (recover_left_occurs hB x y hs)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.only_common_vertices x.labelSet x.labelSet_card hB x.leftLegal (x.rightLegal hB))
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.only_common_vertices y.labelSet y.labelSet_card hB y.leftLegal (y.rightLegal hB))
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.right_card x.labelSet x.labelSet_card (x.rightLegal hB))
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.right_card y.labelSet y.labelSet_card (y.rightLegal hB))

theorem recover_right_faces (hs : SameFaces (x.gluedSystem hB) (y.gluedSystem hB)) :
    SameFaces (x.rightSystem hB) (y.rightSystem hB) :=
  side_faces_recovered (x.rightSystem hB) (x.leftSystem hB)
    (y.rightSystem hB) (y.leftSystem hB)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.commonLeft B (I-1)) (DiskCovering.N12.Lower.Classification.BadPartitionGlue.commonRight B (I-1) hB)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.common_ne hB) hs.union_swap (recover_right_occurs hB x y hs)
    (fun f g v hf hg => DiskCovering.N12.Lower.Classification.BadPartitionGlue.only_common_vertices
      x.labelSet x.labelSet_card hB x.leftLegal (x.rightLegal hB) g f v hg hf)
    (fun f g v hf hg => DiskCovering.N12.Lower.Classification.BadPartitionGlue.only_common_vertices
      y.labelSet y.labelSet_card hB y.leftLegal (y.rightLegal hB) g f v hg hf)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.left_card x.labelSet x.labelSet_card hB x.leftLegal)
    (DiskCovering.N12.Lower.Classification.BadPartitionGlue.left_card y.labelSet y.labelSet_card hB y.leftLegal)

end BadChildren

/-- All source data, including the chosen subset of the actual interior
labels, is recovered from the bad child's state. -/
theorem badGlue_injective {B I : ℕ} (hB : 3 ≤ B) (hI : 0 < I) :
    Function.Injective (badGlue hB hI) := by
  intro x y he
  have hs : LegalState.ofFaces (x.gluedLegal hB) = LegalState.ofFaces (y.gluedLegal hB) :=
    congrArg Subtype.val he
  have hp := (LegalState.ofFaces_eq_iff (x.gluedLegal hB) (y.gluedLegal hB)).1 hs
  have hf := BadChildren.systems_same_of_glued_perm hB x y hp
  have hset := BadChildren.recover_labelSet hB x y hf
  have hleft := BadChildren.recover_left_faces hB x y hf
  have hright := BadChildren.recover_right_faces hB x y hf
  have hindex : x.1 = y.1 := by
    apply Fin.ext
    have hx := x.labelSet_card
    have hy := y.labelSet_card
    rw [hset] at hx
    exact hx.symm.trans hy
  rcases x with ⟨ix,sx,lx,rx⟩
  rcases y with ⟨iy,sy,ly,ry⟩
  change ix = iy at hindex
  cases hindex
  change sx.val = sy.val at hset
  have hsxy : sx = sy := Subtype.ext hset
  cases hsxy
  let hcard : sx.val.card = ix.val := (Finset.mem_powersetCard.mp sx.property).2
  have hleft' : SameFaces (CountedState.faces_legal (by decide) lx).faceSystem
      (CountedState.faces_legal (by decide) ly).faceSystem :=
    sameFaces_unmap (PartitionGlueLabels.left sx.val hcard hB) _ _ hleft
  have hright' : SameFaces (CountedState.faces_legal hB rx).faceSystem
      (CountedState.faces_legal hB ry).faceSystem :=
    sameFaces_unmap (PartitionGlueLabels.right (B:=B) sx.val hcard) _ _ hright
  have hlp : lx.faces.Perm ly.faces :=
    (CountedState.faces_legal (by decide) lx).faces_perm_of_faceSystem_image_eq
      (CountedState.faces_legal (by decide) ly) hleft'.image_eq
  have hrp : rx.faces.Perm ry.faces :=
    (CountedState.faces_legal hB rx).faces_perm_of_faceSystem_image_eq
      (CountedState.faces_legal hB ry) hright'.image_eq
  have hleq := CountedState.eq_of_faces_perm_general hlp
  have hreq := CountedState.eq_of_faces_perm_general hrp
  cases hleq
  cases hreq
  rfl


end
end DiskCovering.N12.Lower.Classification
