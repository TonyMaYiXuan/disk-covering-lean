module

public import DiskCovering.N28.Lower.B16.K10.Core
public import DiskCovering.N28.Lower.Minimality.FanArea16
public import DiskCovering.N28.Lower.B16.LowDegree.DeepPayment

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.InsideDegree
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def inside (i : Fin 28) := ((neighbors d i)∩originalBlock A.root).card
theorem fan_count (Q : originalBlock A.root=interiorSites d) (i : Fin A.rim.size) :
    inside A (A.rim.vertex i)+(A.advance i+1)=(neighbors d (A.rim.vertex i)).card := by
  simpa only [inside,Nat.add_assoc] using ((DiskCovering.N28.Lower.B16.Classification.ActualCentral.Frame.shell_degree A) Q i).symm
include A in
theorem in_face (f : VoronoiFace d) {a b : Fin 28} (ha : a∈f.val) (hb : b∈f.val) (hne : a≠b) :
    VoronoiAdjacent d a b :=
  ⟨hne,f.witness,f.witness_mem A.diagram.normalized.no_three_collinear _ ha,
    f.witness_mem A.diagram.normalized.no_three_collinear _ hb⟩

theorem symm {a b : Fin 28} (h : VoronoiAdjacent d a b) : VoronoiAdjacent d b a := h.symm

theorem common_card (hp : PrivateWitnesses d σ) (a b : Fin 28)
    (ha : a∈originalBlock A.root) (hb : b∈originalBlock A.root) (had : VoronoiAdjacent d a b) :
    ((originalBlock A.root).filter (fun x => VoronoiAdjacent d a x ∧ VoronoiAdjacent d b x)).card =
      if ({a,b}:Finset _)∈boundaryPairs d (originalBlock A.root) then 1 else 2 :=
  K10.TenCore.common_count A hp ha hb had

theorem deep_count (z : Fin 28) (hz : z∈deepSites d) : inside A z=(neighbors d z).card := by
  have eq : neighbors d z⊆originalBlock A.root := by
    intro v hv
    exact block_deep_neighbors A.root (deep_bypass A.diagram.normalized) (A.deep hz)
      (Finset.mem_sdiff.mp hz).2 (mem_neighbors.mp hv)
  simp only [inside,Finset.inter_eq_left.mpr eq]

theorem split_block (f : Fin 28 → ℕ) :
    (∑ z∈originalBlock A.root,f z)=(∑ i,f (A.rim.vertex i))+∑ z∈deepSites d,f z := by
  let B := (Finset.univ : Finset (Fin A.rim.size)).image A.rim.vertex
  have eq : B∪deepSites d=originalBlock A.root := by
    ext z
    change z∈Finset.univ.image A.rim.vertex∪deepSites d ↔ _
    rw [A.rim.vertex_image]
    simp only [Finset.mem_union,Finset.mem_inter,deepSites,Finset.mem_sdiff]
    exact ⟨fun h => h.elim And.left (fun hs => A.deep (Finset.mem_sdiff.mpr hs)),
      fun hz => by by_cases hs : z∈shellSites d
                   · exact Or.inl ⟨hz,hs⟩
                   · exact Or.inr ⟨originalBlock_subset A.root hz,hs⟩⟩
  have hdis : Disjoint B (deepSites d) := by
    apply Finset.disjoint_left.mpr
    intro z hz hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_inter.mp (A.rim.vertex_mem i)).2
  calc
    (∑ z∈originalBlock A.root,f z) = ∑ z∈B ∪ deepSites d,f z :=
      congrArg (fun S : Finset (Fin 28) => S.sum f) eq.symm
    _ = (∑ i,f (A.rim.vertex i))+∑ z∈deepSites d,f z := by
      rw [Finset.sum_union hdis]
      unfold B
      rw [Finset.sum_image (fun a _ b _ he => A.rim.vertex.injective he)]

end
end DiskCovering.N28.Lower.B16.LowDegree.InsideDegree
