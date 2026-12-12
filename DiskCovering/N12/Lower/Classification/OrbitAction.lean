module

public import DiskCovering.N12.Lower.Classification.LegalRelabel
public import DiskCovering.N12.Lower.Classification.InteriorRecovery
public import DiskCovering.N12.Lower.Classification.Cardinality

@[expose] public section

/-!
# Legality follows the actual finite relabeling action

The group gate checks only the complete map on the at most twelve sites:
its range, bijectivity, and preservation of the fixed boundary cycle.
`LegalDisk.permutedLegal` transports all incidences, links, connectivity,
and Euler's equation mathematically.  The bridge below proves equality of
the original serialized orbit code, rather than counting an unrelated
list of legal objects.

No face, center, owner, or boundary label is identified by this transport.
`permutedSlot` is a bijection of the complete source face index set, so a
common face witness can follow that same index.
-/

namespace DiskCovering.N12.Lower.Classification
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N12.Lower.Energy.Metric
open DiskCovering.N12.Lower.Geometry.FiniteComplexGlue

/-- A total finite map.  The fallback is ruled out by `relabelActionValid`;
it merely avoids adding a positivity assumption to the finite checker. -/
def relabelSite (B I shift : ℕ) (reflected : Bool) (perm : List ℕ)
    (v : Fin (B+I)) : Fin (B+I) :=
  if h : relabel B shift reflected perm v.val < B+I then
    ⟨relabel B shift reflected perm v.val,h⟩ else v

def relabelActionValid (B I shift : ℕ) (reflected : Bool) (perm : List ℕ) : Prop :=
  (∀ v : Fin (B+I), relabel B shift reflected perm v.val < B+I) ∧
  Function.Bijective (relabelSite B I shift reflected perm) ∧
  (∀ u v : Fin (B+I),
    boundaryPair B (relabelSite B I shift reflected perm u).val
      (relabelSite B I shift reflected perm v).val ↔ boundaryPair B u.val v.val)

instance (B I shift : ℕ) (reflected : Bool) (perm : List ℕ) :
    Decidable (relabelActionValid B I shift reflected perm) := by
  unfold relabelActionValid Function.Bijective Function.Injective Function.Surjective
  infer_instance

def relabelActionCheck (B I shift : ℕ) (reflected : Bool) (perm : List ℕ) : Bool :=
  decide (relabelActionValid B I shift reflected perm)

/-- This is the same full dihedral/interior-permutation action used in
`orbitCodes`, including stabilizers.  It is independent of the face table. -/
def orbitActionCheck (B I : ℕ) : Bool :=
  [false,true].all fun refl => (List.range B).all fun shift =>
    (List.range I).permutations.all fun perm =>
      relabelActionCheck B I shift refl perm

noncomputable section
open scoped Classical

namespace LegalDisk
open DiskCovering.Geometry.Basic (length)
variable {B I : ℕ} {fs : List Face} (h : LegalDisk B I fs)

/-- The abstract finite-complex enumerator and the literal sorted-label
renaming have exactly the same face, for the same source index. -/
theorem permuted_row_eq_rename (e : Equiv.Perm (Fin (B+I))) (k : Fin fs.length) :
    DiskCovering.N12.Lower.Classification.ComplexTable.row (h.permutedSystem e) (h.permutedCard e) k =
      renameFace e (fs.get k) := by
  have hf := h.sorted_faces (fs.get k) (List.get_mem fs k)
  have hl := DiskCovering.N12.Lower.Classification.ComplexTable.row_sorted (h.permutedSystem e) (h.permutedCard e) k
  have hr := renameFace_sorted e (fs.get k) hf
  apply sorted_face_eq_of_vertices ⟨hl.1,hl.2.1⟩ ⟨hr.1,hr.2.1⟩
  ext v
  by_cases hv : v < B+I
  · let x : Fin (B+I) := ⟨v,hv⟩
    have hm : x ∈ h.permutedSystem e k ↔ e.symm x ∈ h.faceSystem k := by
      simpa only [permutedSystem,Equiv.toEmbedding_apply,Equiv.apply_symm_apply]
        using mapped_mem_apply e.toEmbedding h.faceSystem k (e.symm x)
    calc
      v ∈ faceVertices (DiskCovering.N12.Lower.Classification.ComplexTable.row (h.permutedSystem e) (h.permutedCard e) k)
          ↔ x ∈ h.permutedSystem e k :=
        DiskCovering.N12.Lower.Classification.ComplexTable.row_contains (h.permutedSystem e) (h.permutedCard e) k x
      _ ↔ (e.symm x).val ∈ faceVertices (fs.get k) :=
        hm.trans (h.faceSystem_mem k (e.symm x))
      _ ↔ v ∈ faceVertices (renameFace e (fs.get k)) :=
        (renameFace_members e (fs.get k)
          ⟨hf.1.trans (hf.2.1.trans hf.2.2),hf.2.1.trans hf.2.2,hf.2.2⟩ x).symm
  · have hleft : v ∉ faceVertices
        (DiskCovering.N12.Lower.Classification.ComplexTable.row (h.permutedSystem e) (h.permutedCard e) k) := by
      simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton]
      omega
    have hright : v ∉ faceVertices (renameFace e (fs.get k)) := by
      simp only [faceVertices,Finset.mem_insert,Finset.mem_singleton]
      omega
    simp only [hleft,hright]

/-- The finite-complex enumeration can reorder faces, but it neither
omits nor duplicates one.  This is stronger than equality of table sizes. -/
theorem permutedFaces_perm_rename (e : Equiv.Perm (Fin (B+I))) :
    (h.permutedFaces e).Perm (fs.map (renameFace e)) := by
  have hn : (fs.map (renameFace e)).Nodup := h.nodup.map_on (by
    intro f hf g hg he
    have hi := congrArg (renameFace e.symm) he
    simpa only [renameFace_inverse e f (h.sorted_faces f hf),
      renameFace_inverse e g (h.sorted_faces g hg)] using hi)
  apply (List.perm_ext_iff_of_nodup
    (DiskCovering.N12.Lower.Classification.ComplexTable.rows_nodup (h.permutedSystem e) (h.permutedCard e)
      (mapped_injective e.toEmbedding h.faceSystem h.faceSystem_injective)) hn).mpr
  intro f
  constructor
  · intro hf
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hf
    refine List.mem_map.mpr ⟨fs.get (h.permutedSlot e k),List.get_mem _ _,?_⟩
    rw [DiskCovering.N12.Lower.Classification.ComplexTable.rows_get]
    exact (h.permuted_row_eq_rename e (h.permutedSlot e k)).symm
  · intro hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hg
    apply List.mem_iff_get.mpr
    refine ⟨(h.permutedSlot e).symm k,?_⟩
    exact (DiskCovering.N12.Lower.Classification.ComplexTable.rows_get (h.permutedSystem e) (h.permutedCard e)
      ((h.permutedSlot e).symm k)).trans (by
        change DiskCovering.N12.Lower.Classification.ComplexTable.row (h.permutedSystem e) (h.permutedCard e)
          (h.permutedSlot e ((h.permutedSlot e).symm k)) = _
        rw [Equiv.apply_symm_apply]
        exact h.permuted_row_eq_rename e k)

end LegalDisk

/-- One small accepted site-action gate transports a complete legal disk
to a legal representative of precisely its original `transformedFaces`
code.  The target code is not replaced by a newly chosen canonical code. -/
theorem relabelActionCheck_sound {B I shift : ℕ} {reflected : Bool} {perm : List ℕ}
    (hc : relabelActionCheck B I shift reflected perm = true)
    {fs : List Face} (h : LegalDisk B I fs) :
    ∃ gs, LegalDisk B I gs ∧
      stateCode B I gs = stateCode B I (transformedFaces B shift reflected perm fs) := by
  have ha : relabelActionValid B I shift reflected perm := of_decide_eq_true hc
  let e : Equiv.Perm (Fin (B+I)) :=
    Equiv.ofBijective (relabelSite B I shift reflected perm) ha.2.1
  have he (v : Fin (B+I)) : (e v).val = relabel B shift reflected perm v.val := by
    change (relabelSite B I shift reflected perm v).val = _
    simp only [relabelSite,dite_eq_left (ha.1 v)]
  have hb : ∀ u v, boundaryPair B (e u).val (e v).val ↔ boundaryPair B u.val v.val :=
    ha.2.2
  have hm : fs.map (renameFace e) = transformedFaces B shift reflected perm fs := by
    apply List.map_congr_left
    intro f hf
    have hs := h.sorted_faces f hf
    have hlabel (v : ℕ) (hv : v < B+I) :
        renameLabel e v = relabel B shift reflected perm v := by
      rw [show renameLabel e v = (e ⟨v,hv⟩).val from renameLabel_of_lt e ⟨v,hv⟩]
      exact he ⟨v,hv⟩
    simp only [renameFace,hlabel f.a (hs.1.trans (hs.2.1.trans hs.2.2)),
      hlabel f.b (hs.2.1.trans hs.2.2),hlabel f.c hs.2.2]
  refine ⟨h.permutedFaces e,h.permutedLegal e hb,?_⟩
  exact (stateCode_perm (h.permutedFaces_perm_rename e)).trans (congrArg (stateCode B I) hm)

/-- Every code in the actual group orbit denotes a transported complete
legal disk.  Only the site-action checker is used for the whole orbit. -/
theorem orbitActionCheck_sound {B I z : ℕ}
    (hc : orbitActionCheck B I = true) {fs : List Face}
    (h : LegalDisk B I fs) (hz : z ∈ orbitCodes B I fs) :
    ∃ gs, LegalDisk B I gs ∧ stateCode B I gs = z := by
  simp only [orbitCodes,List.mem_eraseDups,List.mem_flatMap,List.mem_map] at hz
  obtain ⟨refl,hrefl,shift,hshift,perm,hperm,he⟩ := hz
  have h1 := List.all_eq_true.mp hc refl hrefl
  have h2 := List.all_eq_true.mp h1 shift hshift
  have h3 := List.all_eq_true.mp h2 perm hperm
  obtain ⟨gs,hg,hcode⟩ := relabelActionCheck_sound h3 h
  exact ⟨gs,hg,hcode.trans he⟩


end
end DiskCovering.N12.Lower.Classification
