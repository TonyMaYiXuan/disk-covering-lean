module

public import DiskCovering.N18.Lower.Classification.ActualDiskLinks
public import DiskCovering.N18.Lower.Classification.CensusIrredundant

@[expose] public section

/-! The geometric maximum principle at every actual inner site.  A ray
leaving its own site first meets a genuine neighbor before the unit circle.
The equal-distance identity gives a strictly increasing neighbor for every
nonzero linear height.  This supplies finite convex-hull barriers without a
Jordan-curve or abstract manifold premise. -/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (PreparedCover dot sqDist_pos vadd vsmul vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open scoped Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.CensusIrredundant
noncomputable section
set_option maxHeartbeats 0

private abbrev rayAt (u x : Point) (t : ℝ) : Point :=
  Geometry.CentralPatch.StarBoundaryCover.ray u x t

variable {R : ℝ} (P : StrictInput R)

/-- Strict discrete maximum principle, derived from the actual restricted
Voronoi cell.  In particular, it applies to arbitrary filled subcomplexes
once their complete inner stars have been retained. -/
theorem inner_neighbor_increasing (v : Vertex P)
    (hv : v ∉ P.diagram.toPreparedCover.boundaryOwners) (d : Point) (hd : d ≠ (0,0)) :
    ∃ a : Vertex P, (graph P).Adj v a ∧
      dot d (P.diagram.center v) < dot d (P.diagram.center a) := by
  have : NeZero P.diagram.m := ⟨Nat.ne_of_gt P.diagram.positive⟩
  let c := P.diagram.center
  let K := cellRegion c {v}
  let u := vsub (c v) d
  have hcv : VoronoiCell c v (c v) := by
    refine ⟨P.diagram.normalized v, ?_⟩
    intro j
    dsimp [sqDist]
    nlinarith [sq_nonneg ((c v).1 - (c j).1), sq_nonneg ((c v).2 - (c j).2)]
  have hx : c v ∈ K := (mem_cellRegion c {v} (c v)).2 ⟨v, by simp, hcv⟩
  have hxu : c v ≠ u := by
    intro h
    apply hd
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    apply Prod.ext <;> dsimp [u, vsub] at hx hy ⊢ <;> linarith
  obtain ⟨t, ht, hfront⟩ := Geometry.CentralPatch.StarBoundaryCover.ray_frontier
    (Geometry.CentralPatch.StarBoundaryCover.cellUnion_isCompact c {v}) u (c v) hx hxu
  obtain ⟨i, hi, a, ha, hiq, haq⟩ := frontier_shared
    (s := ({v} : Finset (Vertex P))) (fun i hi => by
      have hiv : i = v := by simpa using hi
      simpa only [hiv, Geometry.Basic.PreparedCover.boundaryOwners, c] using hv) hfront
  have hiv : i = v := by simpa using hi
  subst i
  have hav : a ≠ v := by simpa using ha
  have hadj : (graph P).Adj v a := ⟨hav.symm, rayAt u (c v) t, hiq, haq⟩
  have heq : sqDist (rayAt u (c v) t) (c v) =
      sqDist (rayAt u (c v) t) (c a) := le_antisymm (hiq.2 a) (haq.2 v)
  have hid : 2 * (t-1) * (dot d (c a) - dot d (c v)) = sqDist (c v) (c a) := by
    dsimp [rayAt, Geometry.CentralPatch.StarBoundaryCover.ray, vadd, vsmul, u, vsub, sqDist, dot] at heq ⊢
    nlinarith
  have hdist : 0 < sqDist (c v) (c a) :=
    sqDist_pos (P.diagram.general_position.injective.ne hav.symm)
  refine ⟨a, hadj, ?_⟩
  by_contra hnot
  have hdiff : dot d (c a) - dot d (c v) ≤ 0 := sub_nonpos.mpr (le_of_not_gt hnot)
  have hprod : 2 * (t-1) * (dot d (c a) - dot d (c v)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hdiff
  linarith

end
end DiskCovering.N18.Lower.Classification.ActualDisk
