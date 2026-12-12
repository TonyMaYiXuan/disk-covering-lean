module

public import DiskCovering.N27.Lower.B15.SourceFaces
public import DiskCovering.N27.Lower.B15.Bundle00
public import DiskCovering.N27.Lower.B15.Elimination.Bundle01

@[expose] public section

/-! One physical center map realizes any ordinary source face set.
The graph and identity map are finite objects. The actual proof supplies
only owner identities and actual equalities/adjacencies on each whole
source face. The common-cell and continuous energy proofs are reused. -/
namespace DiskCovering.N27.Lower.B15.Classification.B15SourceRealization
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.N27.Lower.Residual Residual.SourceGraphMap Elimination.Residual.B15SupportRelabel DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

theorem mapping_checked (i : Fin 574) (r : Elimination.Residual.B15SupportRelabel.Data) :
    (mapping (Elimination.Ordinary.Residual.B15Ordinary.allData i)).check (graph r (Elimination.Ordinary.Residual.B15Ordinary.allData i))
      (Elimination.Ordinary.Residual.B15Ordinary.allData i)=true := by
  obtain ⟨hd, hB⟩ := checked_data_fields (Elimination.Ordinary.Residual.B15Ordinary.allEntries i) (Elimination.Ordinary.Residual.B15Ordinary.all_actual_check i)
  apply check_of_wellFormed
  · rw [Elimination.Ordinary.Residual.B15Ordinary.all_data_binding i]
    exact hd
  · rw [Elimination.Ordinary.Residual.B15Ordinary.all_data_binding i]
    exact hB

noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (hc : C.ownerCycle.count=15)

theorem face_of_actual (vertex : Fin 27 → Fin C.siteCount) (F : Finset ℕ)
    (f : C.Face) (h : ∀ a : Fin 27, a.val∈F → vertex a∈f.val) :
    FaceRealized C vertex F := by
  intro a b ha hb
  by_cases he : vertex a=vertex b
  · exact Or.inl he
  · exact Or.inr (C.face_adjacency f (h a ha) (h b hb) he)

theorem face_of_pair (vertex : Fin 27 → Fin C.siteCount) (a b : Fin 27)
    (h : Residual.SourceIncidence.Related C (vertex a) (vertex b)) :
    FaceRealized C vertex {a.val,b.val} := by
  intro x y hx hy
  have hx' : x=a ∨ x=b := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff] using hx
  have hy' : y=a ∨ y=b := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,Fin.ext_iff] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact Residual.SourceIncidence.related_self C _
  · exact h
  · exact Residual.SourceIncidence.related_symm C h
  · exact Residual.SourceIncidence.related_self C _

def realization (i : Fin 574) (r : Elimination.Residual.B15SupportRelabel.Data)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin 15, vertex (ownerLabel j)=
      Residual.CompetitorGeometry.owner C hc (owner r j))
    (hf : FacesRealized C vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.source i)) :
    Residual.SourceGraphMap.FramedRealization C hc (frame r) (graph r (Elimination.Ordinary.Residual.B15Ordinary.allData i)) where
  vertex := vertex
  owner := by
    intro j
    constructor
    · change vertex (ownerLabel (ownerInv r (anchor r j)))=_
      rw [ho,owner_right]
      rfl
    · change vertex (ownerLabel (ownerInv r (nextOwner (anchor r j))))=_
      rw [ho,owner_right]
      rfl
  adjacency := by
    intro a b hab
    obtain ⟨f,hfmem,habf⟩ := List.any_eq_true.mp hab
    obtain ⟨ha,hb⟩ := of_decide_eq_true habf
    apply hf f.toFinset
    · exact Finset.mem_image.mpr ⟨f,List.mem_toFinset.mpr hfmem,rfl⟩
    · exact List.mem_toFinset.mpr ha
    · exact List.mem_toFinset.mpr hb

theorem excluded (i : Fin 574) (r : Elimination.Residual.B15SupportRelabel.Data)
    (vertex : Fin 27 → Fin C.siteCount)
    (ho : ∀ j : Fin 15, vertex (ownerLabel j)=
      Residual.CompetitorGeometry.owner C hc (owner r j))
    (hf : FacesRealized C vertex (DiskCovering.N27.Lower.B15.Classification.B15SourceFaces.source i)) : False := by
  let actual := realization C hc i r vertex ho hf
  exact Elimination.Residual.OrdinaryActual.excluded C hc i (frame r) (frame_valid r)
    (actual.incidence (mapping (Elimination.Ordinary.Residual.B15Ordinary.allData i)) (Elimination.Ordinary.Residual.B15Ordinary.allData i)
      (mapping_checked i r))

end
end DiskCovering.N27.Lower.B15.Classification.B15SourceRealization
