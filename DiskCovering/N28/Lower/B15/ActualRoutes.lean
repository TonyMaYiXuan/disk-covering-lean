module

public import DiskCovering.N28.Lower.B16.StarArea
public import DiskCovering.N28.Lower.B15.Flat
public import DiskCovering.N28.Lower.B15.OwnerChords
public import DiskCovering.N28.Lower.Classification.SupportEnds
public import DiskCovering.N28.Lower.Classification.SupportTable

@[expose] public section

namespace DiskCovering.N28.Lower.B15
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)

open DiskCovering.N28.Lower.Classification Classification.ActualCentral
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical

noncomputable section

private theorem shell_rows : ∀ t ∈ Classification.SupportPrice.originalRows, t.1 = 15 →
    (t.2.1 = 9 ∧ t.2.2.1 = 9 ∧ t.2.2.2 = 0) ∨
    (t.2.1 = 10 ∧ 8 ≤ t.2.2.1+t.2.2.2) ∨
    (t.2.1 = 11 ∧ 6 ≤ t.2.2.1+t.2.2.2) ∨
    (t.2.1 = 12 ∧ 6 ≤ t.2.2.1+t.2.2.2) := by decide +kernel

/-- The chord, degree and rim conclusions hold simultaneously for the actual
competitor and its actual central frame. The interior site in the area bound
is chosen using the private witnesses at the strict radius. -/
theorem actual_routes {d : Fin 28 → Point} {σ : ℝ} (A : ActualCompetitor d σ)
    (hp : PrivateWitnesses d σ) (h15 : A.diagram.cycle.count = 15)
    (F : Frame d σ A.diagram.cycle) :
    OwnerChords.Free A.diagram.cycle h15 ∧ IsEmpty (OwnerFace d) ∧
    (∃ z ∉ unitBoundaryCells d,
      ((neighbors d z).card = 4 ∨ (neighbors d z).card = 5) ∧
      (∑ i, cross (d (A.diagram.cycle.owner i))
        (d (A.diagram.cycle.owner (A.diagram.cycle.next i))))/2 ≤
          (39*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-27/100)*upperRadius^2) ∧
    (F.rim.size = 9 ∨ F.rim.size = 10 ∨ F.rim.size = 11 ∨ F.rim.size = 12) := by
  have free := OwnerChords.chordless A.diagram.normalized A.normalized hp h15
  have rows := Classification.SupportPrice.survivors F (by decide) (by omega) A.strict A.diagram.normalized
  have hs := shell_rows _ rows h15
  have low : ¬ ∀ z ∉ unitBoundaryCells d, 6 ≤ (neighbors d z).card := Flat.exclude A hp h15
  push Not at low
  obtain ⟨z,hz,bound⟩ := low
  have four := interior_degree_at_least_four A.normalized hp z hz
  have deg : (neighbors d z).card = 4 ∨ (neighbors d z).card = 5 := by omega
  refine ⟨free, OwnerChords.no_outer_triangle h15 free,
    ⟨z, hz, deg, B16.StarArea.owner_budget_faces A.diagram.cycle A.diagram.normalized 39
      (by omega) hz deg⟩, ?_⟩
  rcases hs with h | h | h | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inl h.1)
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inr (Or.inr (Or.inr h.1))

/-- In a saturated fifteen-owner frame the no-chord theorem rules out every
owner triangle, so counting support endpoints bounds zero advances on each
of the four remaining shell sizes. -/
theorem saturated_zeros {d : Fin 28 → Point} {σ : ℝ} (A : ActualCompetitor d σ)
    (hp : PrivateWitnesses d σ) (h15 : A.diagram.cycle.count = 15)
    (F : Frame d σ A.diagram.cycle) (hQ : originalBlock F.root = interiorSites d) :
    let zeroCount := (Finset.univ.filter (fun i => F.advance i = 0)).card
    (F.rim.size = 9 → zeroCount = 0) ∧ (F.rim.size = 10 → zeroCount ≤ 2) ∧
    (F.rim.size = 11 → zeroCount ≤ 5) ∧ (F.rim.size = 12 → zeroCount ≤ 6) := by
  have hs := shell_rows _ (Classification.SupportPrice.survivors F (by decide) (by omega) A.strict
    A.diagram.normalized) h15
  have hz := F.zero_count_eq hQ (actual_routes A hp h15 F).2.1
  dsimp only at hs ⊢
  rcases hs with h | h | h | h <;> omega

end
end DiskCovering.N28.Lower.B15
