module

public import DiskCovering.N29.Lower.B16.ThreeCore

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r}
theorem deep_pair (P : ShellPatch (positiveOwners d) Q D.labels.1)
    {x y : Fin n} (dx : x∈deep D Q) (dy : y∈deep D Q) (ne : x≠y) :
    (DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces (onBlock D.labels.1 Q) x y).card=
      if y∈neighbors D.labels.1 x then 2 else 0 := by
  let C:=onBlock D.labels.1 Q
  by_cases edge : y∈neighbors D.labels.1 x
  · have e : ({x,y}:Finset (Fin n))∈onBlock (diskEdges D.labels.1) Q :=
      Finset.mem_filter.mpr ⟨mem_neighbors.mp edge,by exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp dx).1, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp dy).1⟩⟩
    have missing : ({x,y}:Finset (Fin n))∉cyclicEdges P.vertices := by
      intro hit
      obtain ⟨k,_,same⟩:=Finset.mem_image.mp hit
      have mem : x∈({P.vertices k,P.vertices (finRotate P.size k)}:Finset (Fin n)) := same.symm ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp mem with yes|yes
      · exact (Finset.mem_sdiff.mp dx).2 (yes.symm ▸ (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      · have eq:=Finset.mem_singleton.mp yes
        exact (Finset.mem_sdiff.mp dx).2 (eq.symm ▸ (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have count:=P.incidence _ e
    rw [ite_eq_right missing] at count
    rw [ite_eq_left edge]
    simpa only [DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces,Finset.insert_subset_iff,Finset.singleton_subset_iff] using count
  · rw [ite_eq_right edge,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f h
    obtain ⟨fm,xf,yf⟩:=Finset.mem_filter.mp h
    exact edge (adjacent_of_face (Finset.mem_filter.mp fm).1 ne xf yf)

end
end DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar.Ten
