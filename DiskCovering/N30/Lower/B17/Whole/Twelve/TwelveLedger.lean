module

public import DiskCovering.N30.Lower.B17.OneDeep.EndpointCounts
public import DiskCovering.N30.Lower.B17.OneDeep.TwelveStar
public import DiskCovering.N30.Lower.B17.OneDeep.MixedRim.Four
public import DiskCovering.N30.Lower.B17.OneDeep.Degree

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLedger
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.B17.OneDeep

noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- The three edge counts and all owner masses refer to the same true twelve-shell ring. -/
theorem physical (hm : M.diagram.m = 30) (hb : M.diagram.B = 17)
    (whole : originalBlock M.root = M.diagram.interiorSites)
    (S : Classification.OriginalShape.Shape M P) (hk : P.size = 12) :
    ∃ z : Fin M.diagram.m, deepSites M.diagram.center = {z} ∧
      (let g := (neighbors M.diagram.center z).card
       let nn := OneDeep.EdgeGroups.total M.diagram P z .neighbors
       let ee := OneDeep.EdgeGroups.total M.diagram P z .exterior
       let mixed := OneDeep.EdgeGroups.total M.diagram P z .mixed
       5 ≤ g ∧ g ≤ 9 ∧ (g = 9 → ears M.diagram = 0) ∧
         nn+12 = 2*g+ee ∧ mixed+2*g+2*ee = 24) ∧
      (∀ o : Fin M.diagram.B, (B16.OneDeep.edges M.diagram P o).card ≤ 4) ∧
      OneDeep.GroupWindow.WindowBudget M P z := by
  have total := S.partition
  have interiorCard : M.diagram.interiorSites.card = M.diagram.m - M.diagram.B := by
    rw [DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.interiorSites,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, ← M.diagram.boundary_count]
  rw [congrArg Finset.card whole,hk,interiorCard.trans (congrArg₂ HSub.hSub hm hb)] at total
  have count : (deepSites M.diagram.center).card = 1 := by omega
  obtain ⟨z, single⟩ := Finset.card_eq_one.mp count
  have mem : z ∈ deepSites M.diagram.center := by rw [single];simp
  have ds := OneDeep.TwelveStar.degree_and_ears M P hm hb whole S hk mem
  have ends := OneDeep.EdgeGroups.original_counts M P whole single
  dsimp only at ends
  rw [hk] at ends
  refine ⟨z,single,⟨five_le M single,ds.1,ds.2,ends.1,?_⟩,?_,OneDeep.GroupWindow.window_budget M P whole single⟩
  · simpa only [Nat.reduceMul] using ends.2
  · intro o
    have degree := OneDeep.MixedRim.off_owner M P hb (by omega) S.turn o
    omega

/-- The worst admissible global row has seven neighbor-neighbor, one exterior-exterior and four mixed edges. -/
theorem price {g nn ee mixed : ℕ} (degree : g ≤ 9) (oneCap : ee ≤ 1)
    (first : nn+12 = 2*g+ee) (second : mixed+2*g+2*ee = 24) :
    1885*nn + 1900*ee + 1850*mixed + 17*2203 ≤ 59946 := by omega

theorem mass_gap {g nn ee mixed : ℕ} (degree : g ≤ 9) (oneCap : ee ≤ 1)
    (first : nn+12 = 2*g+ee) (second : mixed+2*g+2*ee = 24) :
    (377/2000:ℝ)*nn + (19/100:ℝ)*ee + (37/200:ℝ)*mixed + 17*(2203/10000:ℝ) + 1/100 <
      (1912107/1000000:ℝ)*Real.pi := by
  have cap : 1885*(nn:ℝ) + 1900*(ee:ℝ) + 1850*(mixed:ℝ) + 17*2203 ≤ 59946 := by
    exact_mod_cast price degree oneCap first second
  linarith only [cap,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveLedger
