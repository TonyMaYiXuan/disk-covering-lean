module

public import DiskCovering.N27.Lower.B15.Residual.AttachmentB15Star
public import DiskCovering.N27.Lower.Residual.AttachmentDiagram

@[expose] public section

/-! Complete B15 single-attachment outer-face provider.  The local
actual-link classification proves the one outside label has a genuine
shell root; this supplies mixed connectivity and removes that hypothesis
from the public arbitrary-frame collar theorem. -/
namespace DiskCovering.N27.Residual.AttachmentB15Star

open Classification UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card=15)
variable (ha : C.outsideBlock.card=1)

include hB ha in
theorem mixed_connected : (MixedIncidence.system C).graph.Connected := by
  apply AttachmentBoundary.system_connected_of_attachment_neighbor C ha
  exact ⟨rootSite C ha,(Finset.mem_inter.mp (C.actualBoundary.vertex_mem _)).1,
    root_adjacent C hB ha⟩

include hB ha in
theorem active_eq_global : AttachmentBoundary.active C=MixedIncidence.active C :=
  AttachmentBoundary.active_eq_global C (mixed_connected C hB ha)

end
end DiskCovering.N27.Residual.AttachmentB15Star

namespace DiskCovering.N27.Residual.AttachmentB15Outer

open Classification UnitDiskVoronoi FiniteDirectedCycles
open scoped Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} {k : ℕ} {C : ActualCompetitor R} {u : Fin k → Fin 15}
variable (D : ActualBoundaryDiagram C u)
variable (ha : C.outsideBlock.card=1) (hused : 6≤(Finset.univ.image u).card)

section
include ha hused

theorem outer_face (color : Fin (ActiveDiagram.activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (ActiveDiagram.support D) color=true)
    (i : Fin (ActiveDiagram.activeSet D).card) :
    ∃ f : C.Face,
      f.val={D.owner (ActiveDiagram.embed D i),
        D.owner (ActiveDiagram.embed D (finRotate (ActiveDiagram.activeSet D).card i)),
        D.shell (color i)} ∨
      (f.val={D.owner (ActiveDiagram.embed D i),
        D.owner (ActiveDiagram.embed D (finRotate (ActiveDiagram.activeSet D).card i)),
        AttachmentBoundary.outside C ha} ∧ color i=AttachmentDiagram.root D ha) :=
  AttachmentDiagram.outer_face D (AttachmentB15Star.mixed_connected C D.owner_count ha)
    (by decide : 15≤17) hused ha color hc i

end

theorem root_adjacent : VoronoiAdjacent C.centers (AttachmentBoundary.outside C ha)
    (D.shell (AttachmentDiagram.root D ha)) := by
  rw [NoChordDiagram.shell_binding,AttachmentDiagram.root,Equiv.apply_symm_apply]
  exact AttachmentB15Star.root_adjacent C D.owner_count ha

include ha hused

/-- A literal OOX face on an active-owner edge forces its collapsed
color to be the one shell root.  This is the bridge used to locate the
complete X star inside one finite gap-chain state. -/
theorem color_of_attachment_face (color : Fin (ActiveDiagram.activeSet D).card → Fin k)
    (hc : collarBoundaryCheck (ActiveDiagram.support D) color=true)
    (i : Fin (ActiveDiagram.activeSet D).card) (f : C.Face)
    (hf : f.val={D.owner (ActiveDiagram.embed D i),
      D.owner (ActiveDiagram.embed D (finRotate (ActiveDiagram.activeSet D).card i)),
      AttachmentBoundary.outside C ha}) : color i=AttachmentDiagram.root D ha := by
  obtain ⟨g,hg⟩ := outer_face D ha hused color hc i
  rcases hg with hS|⟨hX,hroot⟩
  · let a := ActiveDiagram.embed D i
    let b := ActiveDiagram.embed D (finRotate (ActiveDiagram.activeSet D).card i)
    let u := (NoChordDiagram.ownerRing D).vertex a
    let v := (NoChordDiagram.ownerRing D).vertex b
    have hu : C.ownerCycle.owner u=D.owner a := (NoChordDiagram.owner_binding D a).symm
    have hv : C.ownerCycle.owner v=D.owner b := (NoChordDiagram.owner_binding D b).symm
    have huv : u≠v := by
      intro he
      have hi := (ActiveDiagram.embed D).injective ((NoChordDiagram.ownerRing D).vertex.injective he)
      exact FiniteCyclicList.rotate_ne (by have := ActiveDiagram.active_ge_six D hused;omega) i hi.symm
    have hfa : D.owner a∈f.val := by rw [hf];simp [a]
    have hfb : D.owner b∈f.val := by rw [hf];simp [b]
    have hfX : AttachmentBoundary.outside C ha∈f.val := by rw [hf];simp
    have hga : D.owner a∈g.val := by rw [hS];simp [a]
    have hgb : D.owner b∈g.val := by rw [hS];simp [b]
    have hgS : D.shell (color i)∈g.val := by rw [hS];simp
    have hSblock : D.shell (color i)∈C.block := (Finset.mem_inter.mp (D.shell_mem _)).1
    have hSnon : D.shell (color i)∉C.owners :=
      TwoLayerBoundaryCount.mem_interiorSites.mp (C.block_subset_nonowners hSblock)
    let F : MixedIncidence.Face C := ⟨f,
      ⟨D.owner a,Finset.mem_inter.mpr ⟨hfa,D.owner_mem a⟩⟩,
      ⟨AttachmentBoundary.outside C ha,Finset.mem_sdiff.mpr
        ⟨hfX,AttachmentBoundary.outside_nonowner C ha⟩⟩⟩
    let G : MixedIncidence.Face C := ⟨g,
      ⟨D.owner a,Finset.mem_inter.mpr ⟨hga,D.owner_mem a⟩⟩,
      ⟨D.shell (color i),Finset.mem_sdiff.mpr ⟨hgS,hSnon⟩⟩⟩
    have he := AttachmentBoundary.whole_owner_pair_unique C ha
      (ActiveDiagram.original_owner_bound D (by decide : 15≤17))
      (ActiveDiagram.original_support_bound D hused)
      (AttachmentB15Star.mixed_connected C D.owner_count ha) u v huv F G
      (hu.symm ▸ hfa) (hv.symm ▸ hfb) (hu.symm ▸ hga) (hv.symm ▸ hgb)
    have hfg : f=g := congrArg Subtype.val he
    rw [hfg,hS] at hfX
    simp only [Finset.mem_insert,Finset.mem_singleton] at hfX
    rcases hfX with h|h|h
    · exact False.elim (AttachmentBoundary.outside_nonowner C ha (h.symm ▸ D.owner_mem _))
    · exact False.elim (AttachmentBoundary.outside_nonowner C ha (h.symm ▸ D.owner_mem _))
    · exact False.elim (AttachmentBoundary.outside_not_block C ha (h.symm ▸ hSblock))
  · exact hroot



end
end DiskCovering.N27.Residual.AttachmentB15Outer
