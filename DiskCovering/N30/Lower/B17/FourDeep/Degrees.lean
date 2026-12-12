module

public import DiskCovering.N30.Lower.B17.FourDeep.Seven
public import DiskCovering.N30.Lower.B15.PositiveCells.FourCliques
meta import DiskCovering.N30.Lower.B17.FourDeep.Seven
meta import DiskCovering.N30.Lower.B15.PositiveCells.FourCliques

@[expose] public section

namespace DiskCovering.N30.Lower.B17.FourDeep
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry B16.TwoFiveStars DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree OneDeep.Nine
open B15.PositiveCells.FourCensus (graphAt graph edgeNumber edges triangleNumber count)
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem isolated : ∀ b : Fin 6→Bool,∀ i : Fin 4,(∀j : Fin 4,graphAt b i j=false) → edgeNumber b≤3:=by
  native_decide

private theorem four_tax {z : Fin D.m} (deep : z∈deepSites D.center) (four : (neighbors D.center z).card=4) :
    (1/3:ℝ)<Classification.B17Profile.Outer.SeventeenProfile.coreTax D:=by
  have h:=Classification.B17Profile.Outer.SeventeenProfile.star_le_core D deep
  rw [four] at h
  norm_num [Classification.B16.Individual.StarPayments.credit] at h
  linarith only [h]

/-- A lone five-star among four deep sites of total degree at least 23
cannot be isolated from the other three.  When there are two five-stars,
their actual union in the core pays the tax directly. -/
theorem patch (v : Fin 4 ↪ Fin D.m) (deep : ∀ j,v j∈deepSites D.center)
    (fc : (B15.PositiveCells.FourCensus.core D).card=15) (i : Fin 4)
    (degree : (neighbors D.center (v i)).card=4 ∨ (neighbors D.center (v i)).card=5) :
    (1/3:ℝ)<Classification.B17Profile.Outer.SeventeenProfile.coreTax D:=by
  rcases degree with d|d
  · exact four_tax D (deep i) d
  let m (j : Fin 4):=(neighbors D.center (v j)).card
  have inside (j : Fin 4):v j∉unitBoundaryCells D.center:=mem_interiorSites.mp (Finset.mem_sdiff.mp (deep j)).1
  by_cases second : ∃ j : Fin 4,j≠i ∧ m j≤5
  · obtain ⟨j,ji,low⟩:=second
    have min := interior_degree_at_least_four D.normalizedCover D.prepared.private_points (v j) (inside j)
    have pair : (neighbors D.center (v j)).card=4 ∨ (neighbors D.center (v j)).card=5:=by dsimp only [m] at low;omega
    rcases pair with four|five
    · exact four_tax D (deep j) four
    · have sub (a : Fin 4) : B16.StarFaceGeometry.star D.center (v a)⊆OneDeep.Nine.core D:=
        fun f hit=>star_inside D (deep a) ⟨f,(mem_star f _).mp hit⟩
      exact (by norm_num : (1/3:ℝ)<54/100).trans (same_region_tax D.normalizedCover
        (Classification.OwnerAreaBudget.positive_radius D) (inside i) (inside j) (v.injective.ne ji.symm) d five
        (OneDeep.Nine.core D) (sub i) (sub j))
  · have adj : ∃ j : Fin 4,VoronoiAdjacent D.center (v i) (v j):=by
      by_contra no
      have iso (j : Fin 4) : graphAt (graph D v) i j=false:=by
        cases eq:graphAt (graph D v) i j with
        | false=>rfl
        | true=>exact (no ⟨j,(B15.PositiveCells.FourCensus.graph_at D v i j).mp eq⟩).elim
      have edge:=isolated (graph D v) i iso
      have same : edgeNumber (graph D v)=(edges D v).card:=by
        simp only [edgeNumber,graph,decide_eq_true_eq,←Finset.card_filter];simp
      rw [same] at edge
      have r:=B15.PositiveCells.FourCensus.ledger D v deep
      have cap : (∑ j,m j)≤21:=by rw [fc] at r;dsimp only [m];omega
      have left:=Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j hj=>show 6≤m j from by
        by_contra small
        exact second ⟨j,(Finset.mem_erase.mp hj).1,by omega⟩)
      have three : (Finset.univ.erase i).card=3:=by simp
      have lower : 18≤∑ j∈Finset.univ.erase i,m j:=by simp only [Finset.sum_const,three,smul_eq_mul] at left; omega
      have total:=Finset.sum_erase_add Finset.univ m (Finset.mem_univ i)
      have five : m i=5:=d
      omega
    obtain ⟨j,hij⟩:=adj
    exact seven_tax D (deep i) (deep j) hij d

end
end DiskCovering.N30.Lower.B17.FourDeep
