module

public import DiskCovering.N27.Lower.PhaseClosure.ActualFiniteNetwork
public import DiskCovering.N27.Lower.PhaseClosure.GraphBitset
public import DiskCovering.N27.Lower.PhaseClosure.ProductCertificate

@[expose] public section

/-!
The final actual consumer for the common finite graph interface.  A
checked finite exit is transported through the one canonical physical
map, then interpreted in the original actual competitor.  This module
does not take an ActualHit, a path premise or an angle-domain premise.
-/
namespace DiskCovering.N27.PhaseClosure.ActualFiniteDispatch

open Classification UnitDiskVoronoi Residual Residual.SourceGraphTransport
open ActualFiniteNetwork

variable {n I : ℕ}

/-- A mask's 729 label-pair checks bind it to the original finite graph.
Bits outside this bounded edge domain never create graph edges. -/
theorem mask_included (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (F : Finset (Finset (Fin 27))) (mask : ℕ)
    (hb : GraphBitset.checkBinding mask (graph hs E F).edge=true) :
    FiniteDispatch.Included (GraphBitset.target (ownerLabel hs) mask) (graph hs E F) := by
  refine ⟨rfl,?_⟩
  intro a b hab
  exact (GraphBitset.checkBinding_sound hb a b) ▸ hab

theorem inner_label_of_nonowner (hs : (n+1)+I=27) (a : Fin 27) (ha : n+1 ≤ a.val) :
    ∃ i : Fin I, innerLabel hs i=a := by
  refine ⟨⟨a.val-(n+1),by have := a.isLt; omega⟩,?_⟩
  apply Fin.ext
  change (n+1)+(a.val-(n+1))=a.val
  omega

theorem mask_neighbors (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (F : Finset (Finset (Fin 27))) (mask : ℕ)
    (hb : GraphBitset.checkBinding mask (graph hs E F).edge=true) (a : Fin 27) :
    ProductCertificate.neighbors mask a=ActualFiniteNetwork.neighbors hs E F a := by
  ext b
  simp only [ProductCertificate.neighbors,ActualFiniteNetwork.neighbors,
    Finset.mem_filter,Finset.mem_univ,true_and,GraphBitset.checkBinding_sound hb]

theorem mask_degree (hs : (n+1)+I=27) (E : Fin I → Fin I → Bool)
    (F : Finset (Finset (Fin 27))) (mask : ℕ)
    (hb : GraphBitset.checkBinding mask (graph hs E F).edge=true) (a : Fin 27) :
    ProductCertificate.degree mask a=(ActualFiniteNetwork.neighbors hs E F a).card := by
  rw [ProductCertificate.degree,mask_neighbors hs E F mask hb]

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
  (hc : C.ownerCycle.count=n+1) (hs : (n+1)+I=27) (flip : Bool)
  (E : Fin I → Fin I → Bool) (F : Finset (Finset (Fin 27)))
  (hcore : ∀ a b, E a b=true ↔ VoronoiAdjacent C.centers
    (physical P flip (innerLabel hs a)) (physical P flip (innerLabel hs b)))
  (houter : ActualCanonicalOuter.mapFaces (physical P flip) F =
    (ActualOuterData.outerFaces C P.D P.L).image Subtype.val)

include P hc flip hcore houter in
theorem excludes (hexcluded : FiniteDispatch.Excluded (graph hs E F)) : False :=
  hexcluded C hc (ActualPhaseTarget.target C P.D hc P.hsize)
    (Fin.cast hc P.A.base) P.A.reverse
    (ActualFiniteNetwork.relabel P hc hs flip E F hcore houter)
    (ActualPhaseTarget.realization C P.D hc P.hsize)

def maskRelabel (mask : ℕ)
    (hb : GraphBitset.checkBinding mask (graph hs E F).edge=true) :
    FrameGraphTransport.Relabel (GraphBitset.target (ownerLabel hs) mask)
      (ActualPhaseTarget.target C P.D hc P.hsize)
      (Fin.cast hc P.A.base) P.A.reverse :=
  FiniteDispatch.restrict (mask_included hs E F mask hb)
    (ActualFiniteNetwork.relabel P hc hs flip E F hcore houter)

theorem maskRelabel_same_physical (mask : ℕ)
    (hb : GraphBitset.checkBinding mask (graph hs E F).edge=true) (v : Fin 27) :
    ActualPhaseNetwork.site27 C P.D P.hsize
      ((maskRelabel P hc hs flip E F hcore houter mask hb).label v)=physical P flip v :=
  ActualFiniteNetwork.relabel_same_physical P hc hs flip E F hcore houter v

include P hc flip hcore houter in
/-- This is the direct terminal consumer of a compact graph-mask exit.
The actual original faces, rods, anchors and routes are derived by its
finite source/path soundness through this same relabel. -/
theorem mask_excludes (mask : ℕ)
    (hb : GraphBitset.checkBinding mask (graph hs E F).edge=true)
    (hexcluded : FiniteDispatch.Excluded (GraphBitset.target (ownerLabel hs) mask)) : False :=
  excludes P hc hs flip E F hcore houter
    (FiniteDispatch.mono (mask_included hs E F mask hb) hexcluded)

include P hc flip hcore houter in
/-- Every geometric rejection of the shared product checker is derived
from this one actual network.  Degree rules use the complete nonowner
neighborhoods, not the necessary lower graph of an internal DAG node. -/
theorem actual_admissible (mask : ℕ)
    (hb : GraphBitset.checkBinding mask (graph hs E F).edge=true) :
    ProductCertificate.Admissible (n+1) mask (faces hs E F) where
  short_owner := by
    intro a b hab
    apply owner_edge_span P hc hs flip E F hcore houter a b
    rw [ownerLabel_canonical,ownerLabel_canonical]
    exact (GraphBitset.checkBinding_sound hb _ _) ▸ hab
  clique_face := by
    intro a b c hab hac hbc
    apply clique_mem_faces P hc hs flip E F hcore houter
    · exact (GraphBitset.checkBinding_sound hb _ _) ▸ hab
    · exact (GraphBitset.checkBinding_sound hb _ _) ▸ hbc
    · have hca : GraphBitset.edge mask c a=true := by
        rw [GraphBitset.edge_comm]
        exact hac
      exact (GraphBitset.checkBinding_sound hb _ _) ▸ hca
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
      ((GraphBitset.checkBinding_sound hb _ _) ▸ hab) hda hdb

end






end DiskCovering.N27.PhaseClosure.ActualFiniteDispatch
