module

public import DiskCovering.N17.Lower.Classification.OuterChords

@[expose] public section

/-! With eleven boundary owners every original face touches an inner site. -/
namespace DiskCovering.N17.Lower.Classification.PreparedCover
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

variable {ρ : ℝ} (G : PreparedCover ρ)

private theorem no_triangle_eleven : ∀ i j k : Fin 11,
    i ≠ j → j ≠ k → i ≠ k →
    OneNear 11 i.val j.val → OneNear 11 j.val k.val → OneNear 11 i.val k.val → False := by
  unfold OneNear
  decide +kernel

/-- B11 has no all-outer face: three pairwise-neighboring vertices cannot
occur in its actual eleven-cycle. -/
theorem eleven_face_has_inner (hB : G.boundary.count = 11) (f : G.Face) :
    ∃ v ∈ f.val, G.InnerSite v := by
  by_contra hn
  have hout (k : Fin 3) : f.labels k ∈ unitBoundaryCells G.centers := by
    by_contra hk
    exact hn ⟨f.labels k, f.labels_mem k, hk⟩
  choose owner howner using fun k : Fin 3 => (G.boundary.owner_range _).mp (hout k)
  have hinj : Function.Injective owner := by
    intro i j he
    apply f.labels.injective
    rw [← howner i, ← howner j, he]
  have adj (i j : Fin 3) (hne : i ≠ j) :
      VoronoiAdjacent G.centers (G.boundary.owner (owner i)) (G.boundary.owner (owner j)) := by
    rw [howner i, howner j]
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton G.centers)
      (f.linkTriangle_valid G.normalized.no_three_collinear) (f.labels.injective.ne hne)
    · simpa only [f.linkTriangle_vertices] using f.labels_mem i
    · simpa only [f.linkTriangle_vertices] using f.labels_mem j
  let a : Fin 11 := ⟨(owner 0).val, by simpa only [hB] using (owner 0).isLt⟩
  let b : Fin 11 := ⟨(owner 1).val, by simpa only [hB] using (owner 1).isLt⟩
  let c : Fin 11 := ⟨(owner 2).val, by simpa only [hB] using (owner 2).isLt⟩
  apply no_triangle_eleven a b c
  · intro h
    exact hinj.ne (by decide : (0 : Fin 3) ≠ 1) (Fin.ext (congrArg (fun x : Fin 11 => x.val) h))
  · intro h
    exact hinj.ne (by decide : (1 : Fin 3) ≠ 2) (Fin.ext (congrArg (fun x : Fin 11 => x.val) h))
  · intro h
    exact hinj.ne (by decide : (0 : Fin 3) ≠ 2) (Fin.ext (congrArg (fun x : Fin 11 => x.val) h))
  · simpa only [hB, a, b] using G.outer_edge_oneNear hB (owner 0) (owner 1) (adj 0 1 (by decide))
  · simpa only [hB, b, c] using G.outer_edge_oneNear hB (owner 1) (owner 2) (adj 1 2 (by decide))
  · simpa only [hB, a, c] using G.outer_edge_oneNear hB (owner 0) (owner 2) (adj 0 2 (by decide))

end
end DiskCovering.N17.Lower.Classification.PreparedCover
