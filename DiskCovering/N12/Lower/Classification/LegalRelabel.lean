module

public import DiskCovering.N12.Lower.Classification.LegalComplex
public import DiskCovering.N12.Lower.Classification.ComplexTable

@[expose] public section

/-! A permutation preserving the fixed boundary cycle transports a
complete legal disk, including all its actual faces and links. -/

namespace DiskCovering.N12.Lower.Classification.LegalDisk
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N12.Lower.Geometry.FiniteComplexGlue
open scoped Classical

noncomputable section

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} (h : LegalDisk B I fs)

def permutedSystem (e : Equiv.Perm (Fin (B+I))) :
    Fin fs.length → Finset (Fin (B+I)) := mappedFaces e.toEmbedding h.faceSystem

theorem permutedCard (e : Equiv.Perm (Fin (B+I))) (f : Fin fs.length) :
    (h.permutedSystem e f).card = 3 := by
  exact (mapped_card e.toEmbedding h.faceSystem f).trans (h.faceSystem_card f)

def permutedFaces (e : Equiv.Perm (Fin (B+I))) : List DiskCovering.N12.Lower.Energy.Metric.Face :=
  DiskCovering.N12.Lower.Classification.ComplexTable.rows (h.permutedSystem e) (h.permutedCard e)

def permutedSlot (e : Equiv.Perm (Fin (B+I))) :
    Fin (h.permutedFaces e).length ≃ Fin fs.length :=
  DiskCovering.N12.Lower.Classification.ComplexTable.slot (h.permutedSystem e) (h.permutedCard e)

theorem permuted_contains_iff (e : Equiv.Perm (Fin (B+I)))
    (k : Fin (h.permutedFaces e).length) (v : Fin (B+I)) :
    containsVertex (h.permutedFaces e) k v.val ↔
      containsVertex fs (h.permutedSlot e k) (e.symm v).val := by
  have hc := DiskCovering.N12.Lower.Classification.ComplexTable.contains_iff (h.permutedSystem e) (h.permutedCard e) k v
  have hm : v ∈ h.permutedSystem e (h.permutedSlot e k) ↔
      e.symm v ∈ h.faceSystem (h.permutedSlot e k) := by
    have hm := mapped_mem_apply e.toEmbedding h.faceSystem (h.permutedSlot e k) (e.symm v)
    simpa only [permutedSystem,Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using hm
  exact hc.trans (hm.trans (h.faceSystem_mem (h.permutedSlot e k) (e.symm v)))

theorem permutedSiteAdj (e : Equiv.Perm (Fin (B+I))) (u v : Fin (B+I)) :
    siteAdj (B+I) (h.permutedFaces e) (e u) (e v) ↔ siteAdj (B+I) fs u v := by
  exact (DiskCovering.N12.Lower.Classification.ComplexTable.rows_siteAdj (h.permutedSystem e) (h.permutedCard e) (e u) (e v)).trans
    ((mapped_siteAdj e.toEmbedding h.faceSystem u v).trans (h.faceSystem_siteAdj u v))

theorem permutedLegal (e : Equiv.Perm (Fin (B+I)))
    (hboundary : ∀ u v, boundaryPair B (e u).val (e v).val ↔ boundaryPair B u.val v.val) :
    LegalDisk B I (h.permutedFaces e) := by
  apply DiskCovering.N12.Lower.Classification.ComplexTable.legal (h.permutedSystem e) (h.permutedCard e)
    h.boundary_ge_three (mapped_injective _ _ h.faceSystem_injective)
  · intro v
    exact (mapped_occurs e.toEmbedding h.faceSystem v).2
      ⟨e.symm v,Equiv.apply_symm_apply e v,h.faceSystem_all (e.symm v)⟩
  · intro u v hne
    obtain ⟨a,rfl⟩ := e.surjective u
    obtain ⟨b,rfl⟩ := e.surjective v
    have hp := mapped_pairCount e.toEmbedding h.faceSystem a b
    have ha := mapped_siteAdj e.toEmbedding h.faceSystem a b
    change pairCount (mappedFaces e.toEmbedding h.faceSystem)
      (e.toEmbedding a) (e.toEmbedding b) = _
    simp only [Equiv.toEmbedding_apply] at hp ha
    change pairCount (mappedFaces e.toEmbedding h.faceSystem) (e a) (e b) = _
    rw [hp,h.faceSystem_pair_incidence a b (fun hab => hne (congrArg e hab))]
    simp only [hboundary,permutedSystem,ha]
  · exact mapped_faces_connected _ _ h.faceSystem_faces_connected
  · intro v
    obtain ⟨u,rfl⟩ := e.surjective v
    exact mapped_link_connected _ _ u (h.faceSystem_links_connected u)
  · simpa only [Fintype.card_fin] using h.euler_faces

/-- Every source face is represented once after relabeling; a shared
witness can follow this index without selecting a second face. -/
theorem permuted_source_face (e : Equiv.Perm (Fin (B+I))) (k : Fin fs.length)
    (v : Fin (B+I)) :
    containsVertex (h.permutedFaces e) ((h.permutedSlot e).symm k) (e v).val ↔
      containsVertex fs k v.val := by
  rw [h.permuted_contains_iff]
  simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply]


end
end DiskCovering.N12.Lower.Classification.LegalDisk
