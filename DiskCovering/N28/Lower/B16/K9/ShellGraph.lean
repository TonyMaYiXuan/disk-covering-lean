module

public import DiskCovering.N28.Lower.B16.CentralCandidate
public import DiskCovering.N28.Lower.B16.OuterBand

@[expose] public section

namespace DiskCovering.N28.Lower.B16.K9.NineShellGraph
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open DiskCovering.N28.Lower.B16.CandidateEdges DiskCovering.N28.Lower.B16.CentralRuns
open scoped Classical

def pair (a b x y : Fin 28) : Prop := a=x ∧ b=y ∨ a=y ∧ b=x
instance (a b x y : Fin 28) : Decidable (pair a b x y) := by unfold pair; infer_instance

def Common (a b : Fin 28) : Prop :=
  (∃ i : Fin 16, pair a b (outer i) (outer (i+1))) ∨
  (∃ i : Fin 9, pair a b (shell i) (shell (finRotate 9 i))) ∨
  (∃ (i : Fin 9) (c : Fin 3), i∈ends c ∧ pair a b (deep c) (shell i)) ∨
  ∃ c t : Fin 3,c≠t ∧ pair a b (deep c) (deep t)
instance (a b : Fin 28) : Decidable (Common a b) := by unfold Common; infer_instance

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

theorem of_pair {L : Fin 28 → Fin 28} {a b x y : Fin 28} (h : pair a b x y)
    (had : VoronoiAdjacent d (L x) (L y)) : VoronoiAdjacent d (L a) (L b) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact had
  · exact had.symm

theorem at_slot (hQ : originalBlock A.root=Geometry.Rod.TwoLayerBoundaryCount.interiorSites d)
    (i : Fin A.rim.size) (j : Fin (A.advance i+1)) :
    VoronoiAdjacent d (A.rim.vertex i) (C.owner (A.ownerAt hQ i j)) := by
  have hm : C.owner (A.ownerAt hQ i j) ∈
      Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d (A.rim.vertex i) ∩ unitBoundaryCells d := by
    rw [(DiskCovering.N28.Lower.B16.Classification.ActualCentral.Frame.owner_neighbors A) hQ i]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  exact Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp (Finset.mem_inter.mp hm).1

/-- The genuine rings and the three deep runs determine all edges shared
by the ear and excess cases. The original chronological owner labels are
preserved by the same reading used for the exterior slots. -/
theorem common_labels (R : Run A) (H : DiskCovering.N28.Lower.B16.K9.DeepCount.Shape A) (h16 : C.count=16)
    (h9 : A.rim.size=9) (h3 : (deepSites d).card=3)
    (owner : Fin 16 ≃ Fin C.count) (owner_next : ∀ i,owner (i+1)=C.next (owner i)) :
    ∃ L : Fin 28 → Fin 28, (∀ i,L (outer i)=C.owner (owner i)) ∧
      (∀ i,L (shell i)=A.rim.vertex (R.read i)) ∧
      ∀ a b,Common a b → VoronoiAdjacent d (L a) (L b) := by
  let L := DiskCovering.N28.Lower.B16.CentralCandidate.site R.read R.deep owner
  have own (i : Fin 16) : L (outer i)=C.owner (owner i) := by
    simp [L,DiskCovering.N28.Lower.B16.CentralCandidate.site,outer,i.isLt]
  have sh (i : Fin 9) : L (shell i)=A.rim.vertex (R.read i) := by
    simp [L,DiskCovering.N28.Lower.B16.CentralCandidate.site,shell,show ¬16+i.val<16 by omega,show 16+i.val<25 by omega]
  have dp (c : Fin 3) : L (deep c)=R.deep c := by
    simp [L,DiskCovering.N28.Lower.B16.CentralCandidate.site,deep,show ¬25+c.val<16 by omega,show ¬25+c.val<25 by omega]
  refine ⟨L,own,sh,fun a b h => ?_⟩
  rcases h with ⟨i,h⟩|⟨i,h⟩|⟨i,c,hc,h⟩|⟨c,t,ht,h⟩
  · apply of_pair h
    rw [own,own,owner_next]
    exact (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge_adjacent C) (by omega) _
  · apply of_pair h
    rw [sh,sh,←R.next]
    let f := A.rim.insideFace (R.read i)
    have hface := R.inside i
    rw [←R.next] at hface
    refine ⟨A.rim.consecutive_ne A.diagram.normalized _,f.witness,?_,?_⟩
    all_goals apply f.witness_mem A.diagram.normalized.no_three_collinear; rw [hface]; simp
  · apply of_pair h
    rw [dp,sh]
    exact (R.adjacent_iff H h9 h3 i c).mpr hc
  · apply of_pair h
    rw [dp,dp]
    exact (H.deep_edges h9 h3).1 _ (R.deep_mem c) _ (R.deep_mem t) (R.deep.injective.ne ht)

end
end DiskCovering.N28.Lower.B16.K9.NineShellGraph
