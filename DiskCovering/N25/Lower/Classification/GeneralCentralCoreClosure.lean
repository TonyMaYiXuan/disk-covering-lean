module

public import DiskCovering.N25.Lower.Classification.CentralCountAlternatives
public import DiskCovering.Combinatorics.RootBlockClosure

@[expose] public section

/-!
The possible single interior site outside the central block does not create
an additional all-interior face.  This is weaker than (and does not assert)
that the central block contains every interior site.  It is exactly the
global face-completeness fact needed by the one-deep star consumers.
-/

namespace DiskCovering.N25.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical
noncomputable section

theorem Prepared25.internal_face_subset_of_outside_le_one {ρ : ℝ}
    (C : Prepared25 ρ)
    (hp : (interiorSites C.center\C.centralBlock).card≤1)
    (f : VoronoiFace C.center)
    (hf : ∀ v∈f.val,v∉unitBoundaryCells C.center) : f.val⊆C.centralBlock := by
  intro v hv
  by_contra hvQ
  have hvI : v∈interiorSites C.center := mem_interiorSites.mpr (hf v hv)
  have hvO : v∈interiorSites C.center\C.centralBlock :=
    Finset.mem_sdiff.mpr ⟨hvI,hvQ⟩
  have hother : ∀ a∈f.val.erase v,a∈C.centralBlock := by
    intro a ha
    have hav := (Finset.mem_erase.mp ha).1
    have haf := (Finset.mem_erase.mp ha).2
    by_contra haQ
    have haO : a∈interiorSites C.center\C.centralBlock :=
      Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr (hf a haf),haQ⟩
    exact hav (Finset.card_le_one.mp hp a haO v hvO)
  have hcard : (f.val.erase v).card=2 := by
    rw [Finset.card_erase_of_mem hv]
    have hh := f.card
    omega
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hcard
  have ha : a∈f.val.erase v := by rw [he]; simp
  have hb : b∈f.val.erase v := by rw [he]; simp
  let vi : InteriorVertex C.center := ⟨v,hvI⟩
  let ai : InteriorVertex C.center := ⟨a,C.centralCutData.interior (hother a ha)⟩
  let bi : InteriorVertex C.center := ⟨b,C.centralCutData.interior (hother b hb)⟩
  have va : adj C.center vi ai := by
    refine ⟨(Finset.mem_erase.mp ha).1.symm,f.witness,?_,?_⟩
    · exact f.witness_mem C.normalizedCover.no_three_collinear v hv
    · exact f.witness_mem C.normalizedCover.no_three_collinear a (Finset.mem_erase.mp ha).2
  have vb : adj C.center vi bi := by
    refine ⟨(Finset.mem_erase.mp hb).1.symm,f.witness,?_,?_⟩
    · exact f.witness_mem C.normalizedCover.no_three_collinear v hv
    · exact f.witness_mem C.normalizedCover.no_three_collinear b (Finset.mem_erase.mp hb).2
  have hm := Combinatorics.RootBlock.mem_of_two_neighbors (adj C.center) (adj_symm C.center)
    ((mem_originalBlock C.originSite ai).mp (hother a ha))
    ((mem_originalBlock C.originSite bi).mp (hother b hb))
    (fun he => hab (congrArg Subtype.val he)) va vb
  exact hvQ ((mem_originalBlock C.originSite vi).mpr hm)

/-- This conclusion holds in BOTH B15 eight-shell/single-deep count
branches, including 24 original sites and the possible one outside site. -/
theorem Prepared25.b15_internal_face_subset {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=15) (f : VoronoiFace C.center)
    (hf : ∀ v∈f.val,v∉unitBoundaryCells C.center) : f.val⊆C.centralBlock :=
  C.internal_face_subset_of_outside_le_one (C.b15_parameter_bounds hB).2.2.2.2.1 f hf

/-- The same minimal global fact covers every B14 count branch after the
proved nine-shell lower bound. -/
theorem Prepared25.b14_internal_face_subset_of_nine {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=14) (hs : 9≤C.centralShell.card)
    (f : VoronoiFace C.center) (hf : ∀ v∈f.val,v∉unitBoundaryCells C.center) :
    f.val⊆C.centralBlock := by
  have h := C.b14_count_alternatives_of_nine hB hs
  dsimp at h
  have hp : (interiorSites C.center\C.centralBlock).card≤1 := by omega
  exact C.internal_face_subset_of_outside_le_one hp f hf


end
end DiskCovering.N25.Lower.Classification
