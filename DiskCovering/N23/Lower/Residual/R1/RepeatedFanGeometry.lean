module

public import DiskCovering.N23.Lower.Residual.R1.UncappedGeometry
public import DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords
public import DiskCovering.N23.Lower.Classification.CapClusterBudget
public import DiskCovering.N23.Lower.Classification.R1AtMostOneZeroFan

@[expose] public section

/-! The finite four-owner windows are the actual original fan owners.
Their physical three-disk footprint obstruction rules out every twelve-
owner union and supplies the exact restriction in the repeated source law. -/
namespace DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.R1.UncappedModel DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

def outer14 (j : Fin 14) : Fin D.B := P.outer j.val

theorem outer14_injective : Function.Injective P.outer14 := by
  have hfinite : ∀ first a b : Fin 14,
      (first.val+a.val)%14 = (first.val+b.val)%14 → a = b := by
    decide +kernel
  intro a b h
  have hv := congrArg Fin.val h
  change (P.firstOwner.val+a.val)%D.B = (P.firstOwner.val+b.val)%D.B at hv
  simp only [P.boundary] at hv
  exact hfinite (Fin.cast P.boundary P.firstOwner) a b hv

theorem fanOwners_eq (i : Fin 8) :
    D.fanOwners P.outside (P.rimIndex i) = (owners P.fan i).image P.outer14 := by
  ext o
  constructor
  · intro ho
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ho
    refine Finset.mem_image.mpr
      ⟨⟨(«prefix» P.fan i+k.val)%14, Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩
    · rw [P.fan_owner_prefix]
      exact P.outer_mod _
  · intro ho
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    have hk' : k < D.fanLength (P.rimIndex i)+1 := Finset.mem_range.mp hk
    refine Finset.mem_image.mpr ⟨⟨k, hk'⟩, Finset.mem_univ _, ?_⟩
    rw [P.fan_owner_prefix]
    exact (P.outer_mod _).symm

theorem no_three_cover : NoThreeCover P.fan := by
  intro i j k
  by_contra hn
  have hcard : 12 ≤ ((D.fanOwners P.outside (P.rimIndex i) ∪
      D.fanOwners P.outside (P.rimIndex j)) ∪
      D.fanOwners P.outside (P.rimIndex k)).card := by
    rw [P.fanOwners_eq, P.fanOwners_eq, P.fanOwners_eq,
      ← Finset.image_union, ← Finset.image_union,
      Finset.card_image_of_injective _ P.outer14_injective]
    omega
  exact D.no_two_rest_three_clusters
    (D.fanOwners P.outside (P.rimIndex i))
    (D.fanOwners P.outside (P.rimIndex j))
    (D.fanOwners P.outside (P.rimIndex k))
    (by simp only [P.boundary]; omega)
    (D.center (D.centralBoundary.vertex (P.rimIndex i)))
    (D.center (D.centralBoundary.vertex (P.rimIndex j)))
    (D.center (D.centralBoundary.vertex (P.rimIndex k)))
    (D.fanOwners_close P.outside (P.rimIndex i))
    (D.fanOwners_close P.outside (P.rimIndex j))
    (D.fanOwners_close P.outside (P.rimIndex k))

theorem adjacent_fan_le_five (i : Fin 8) :
    P.fan i + P.fan (finRotate 8 i) ≤ 5 := by
  have h := (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b14_adjacent_fan_sum_le_five D) P.boundary P.outside (P.rimIndex i)
  simpa only [P.rimIndex_next, fan] using h

theorem zero_count_le_one :
    ((Finset.univ : Finset (Fin 8)).filter (fun i => P.fan i = 0)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  apply P.rimIndex_injective
  exact D.b14_true_zero_fans_equal P.boundary P.shell_card P.outside
    (P.rimIndex i) (P.rimIndex j) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem zero_count_eq_one (z : Fin 8) (hz : P.fan z = 0) :
    ((Finset.univ : Finset (Fin 8)).filter (fun i => P.fan i = 0)).card = 1 := by
  have hzmem : z ∈ (Finset.univ : Finset (Fin 8)).filter (fun i => P.fan i = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
  have hpos := Finset.card_pos.mpr ⟨z, hzmem⟩
  have hle := P.zero_count_le_one
  omega

theorem repeated_three_count (z : Fin 8) (hz : P.fan z = 0) :
    DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.threeCount P.fan ≤ 3 ∧
      (DiskCovering.N23.Lower.Residual.R1.FiniteRoutes.threeCount P.fan = 3 →
        P.fan ((finRotate 8).symm z) = 3 ∧ P.fan (finRotate 8 z) = 3) := by
  have h := DiskCovering.N23.Lower.Residual.R1.RepeatedFanWords.repeated_word P.fan
    ⟨P.fan_sum, P.fan_le_three, P.zero_count_eq_one z hz,
      P.adjacent_fan_le_five, P.no_three_cover⟩
  exact ⟨h.1, fun hthree => h.2 hthree z hz⟩

end
end DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data
