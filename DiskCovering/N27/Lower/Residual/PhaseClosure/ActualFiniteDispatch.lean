module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork
public import DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate

@[expose] public section

/-!
The final actual consumer for the common finite graph interface.  A
checked finite exit is transported through the one canonical physical
map, then interpreted in the original actual competitor.  This module
does not take an ActualHit, a path premise or an angle-domain premise.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteDispatch

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
open DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork

variable {n I : ℕ}

/-- A mask's 729 label-pair checks bind it to the original finite graph.
Bits outside this bounded edge domain never create graph edges. -/
theorem mask_included (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (F : Finset (Finset (Fin 27))) (mask : ℕ)
    (hb : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding mask (graph hs E F).edge=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Included (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target (ownerLabel hs) mask) (graph hs E F) := by
  refine ⟨rfl,?_⟩
  intro a b hab
  exact (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound hb a b) ▸ hab

theorem inner_label_of_nonowner (hs : (n+1)+I=27) (a : Fin 27) (ha : n+1 ≤ a.val) :
    ∃ i : Fin I, innerLabel hs i=a := by
  refine ⟨⟨a.val-(n+1),by have := a.isLt; omega⟩,?_⟩
  apply Fin.ext
  change (n+1)+(a.val-(n+1))=a.val
  omega

theorem mask_neighbors (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (F : Finset (Finset (Fin 27))) (mask : ℕ)
    (hb : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding mask (graph hs E F).edge=true) (a : Fin 27) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.neighbors mask a=DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork.neighbors hs E F a := by
  ext b
  simp only [DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.neighbors,DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork.neighbors,
    Finset.mem_filter,Finset.mem_univ,true_and,DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound hb]

theorem mask_degree (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (F : Finset (Finset (Fin 27))) (mask : ℕ)
    (hb : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding mask (graph hs E F).edge=true) (a : Fin 27) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.degree mask a=(DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork.neighbors hs E F a).card := by
  rw [DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.degree,mask_neighbors hs E F mask hb]

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent.Data C)
  (hc : C.ownerCycle.count=n+1) (hs : (n+1)+I=27) (flip : Bool)
  (E : Fin I → Fin I → Bool) (F : Finset (Finset (Fin 27)))
  (hcore : ∀ a b, E a b=true ↔ VoronoiAdjacent C.centers
    (physical P flip (innerLabel hs a)) (physical P flip (innerLabel hs b)))
  (houter : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces (physical P flip) F =
    (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val)

include P hc flip hcore houter in
theorem excludes (hexcluded : DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (graph hs E F)) : False :=
  hexcluded C hc (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C P.D hc P.hsize)
    (Fin.cast hc P.A.base) P.A.reverse
    (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork.relabel P hc hs flip E F hcore houter)
    (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.realization C P.D hc P.hsize)

def maskRelabel (mask : ℕ)
    (hb : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding mask (graph hs E F).edge=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.FrameGraphTransport.Relabel (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target (ownerLabel hs) mask)
      (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualPhaseTarget.target C P.D hc P.hsize)
      (Fin.cast hc P.A.base) P.A.reverse :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.restrict (mask_included hs E F mask hb)
    (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork.relabel P hc hs flip E F hcore houter)

theorem maskRelabel_same_physical (mask : ℕ)
    (hb : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding mask (graph hs E F).edge=true) (v : Fin 27) :
    Classification.ActualPhaseNetwork.site27 C P.D P.hsize
      ((maskRelabel P hc hs flip E F hcore houter mask hb).label v)=physical P flip v :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteNetwork.relabel_same_physical P hc hs flip E F hcore houter v

include P hc flip hcore houter in
/-- This is the direct terminal consumer of a compact graph-mask exit.
The actual original faces, rods, anchors and routes are derived by its
finite source/path soundness through this same relabel. -/
theorem mask_excludes (mask : ℕ)
    (hb : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding mask (graph hs E F).edge=true)
    (hexcluded : DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.Excluded (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.target (ownerLabel hs) mask)) : False :=
  excludes P hc hs flip E F hcore houter
    (DiskCovering.N27.Lower.Residual.PhaseClosure.FiniteDispatch.mono (mask_included hs E F mask hb) hexcluded)

include P hc flip hcore houter in
/-- Every geometric rejection of the shared product checker is derived
from this one actual network.  Degree rules use the complete nonowner
neighborhoods, not the necessary lower graph of an internal DAG node. -/
theorem actual_admissible (mask : ℕ)
    (hb : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding mask (graph hs E F).edge=true) :
    DiskCovering.N27.Lower.Residual.PhaseClosure.ProductCertificate.Admissible (n+1) mask (faces hs E F) where
  short_owner := by
    intro a b hab
    apply owner_edge_span P hc hs flip E F hcore houter a b
    rw [ownerLabel_canonical,ownerLabel_canonical]
    exact (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound hb _ _) ▸ hab
  clique_face := by
    intro a b c hab hac hbc
    apply clique_mem_faces P hc hs flip E F hcore houter
    · exact (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound hb _ _) ▸ hab
    · exact (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound hb _ _) ▸ hbc
    · have hca : DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge mask c a=true := by
        rw [DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.edge_comm]
        exact hac
      exact (DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound hb _ _) ▸ hca
  degree_four := by
    intro a ha
    obtain ⟨i,rfl⟩ := inner_label_of_nonowner hs a ha
    rw [mask_degree hs E F mask hb]
    exact degree_ge_four P hc hs flip E F hcore houter i
  no_four_four := by
    intro a b ha hbnd hab hda hdb
    obtain ⟨i,rfl⟩ := inner_label_of_nonowner hs a ha
    obtain ⟨j,rfl⟩ := inner_label_of_nonowner hs b hbnd
    rw [mask_degree hs E F mask hb] at hda hdb
    exact no_adjacent_four_four P hc hs flip E F hcore houter i j
      ((DiskCovering.N27.Lower.Residual.PhaseClosure.GraphBitset.checkBinding_sound hb _ _) ▸ hab) hda hdb

end






end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualFiniteDispatch
