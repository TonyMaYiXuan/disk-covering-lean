module

public import DiskCovering.N28.Lower.B15.ActualRoutes
public import DiskCovering.N28.Lower.B15.FanRuns
public import DiskCovering.N28.Lower.B15.SingleLeaf
public import DiskCovering.N28.Lower.B15.Central10.Census
public import DiskCovering.N28.Lower.B15.Central11.Census
public import DiskCovering.N28.Lower.B15.Central12.Census

@[expose] public section

namespace DiskCovering.N28.Lower.B15.NineShell
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N28.Lower.Energy.Area.BandWords
open Classification.AnnularReading
open scoped BigOperators Classical

private theorem count_word {k : Nat} (g : Fin k → Nat) (a : Nat) :
    (List.ofFn g).count a = (Finset.univ.filter (fun j => g j = a)).card := by
  rw [Finset.card_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    by_cases h : g 0 = a <;> simp [h, Nat.add_comm]

/-- The two fan restrictions are consequences of the original disks and
boundary faces. They apply in every saturated fifteen-owner shell size. -/
theorem fan_profile {d : Fin 28 → Point} {σ : ℝ} (A : ActualCompetitor d σ)
    (hp : PrivateWitnesses d σ) (hb : A.diagram.cycle.count = 15)
    (F : Frame d σ A.diagram.cycle) (full : originalBlock F.root = interiorSites d)
    {k : Nat} {rev : Bool} (S : Reading k F.rim.size rev) :
    (∀ i,F.advance i≤3) ∧ (word F S).count 3 ≤ 1 := by
  have empty := (actual_routes A hp hb F).2.1
  refine ⟨DiskCovering.N28.Lower.B15.OwnerClusters.advance_le_three F hb A.diagram.normalized full,?_⟩
  have hcount : (word F S).count 3 = (Finset.univ.filter (fun i => F.advance i = 3)).card := by
    rw [show word F S = List.ofFn (fun i => F.advance (S.map i)) from rfl, count_word,
      Finset.card_filter, Finset.card_filter]
    exact S.map.sum_comp (fun i => if F.advance i = 3 then 1 else 0)
  rw [hcount]
  exact DiskCovering.N28.Lower.B15.FanRuns.at_most_one F hb empty A.diagram.normalized full

/-- All saturated nine-shell fifteen-owner configurations are excluded. -/
theorem excluded {d : Fin 28 → Point} {σ : ℝ} (A : ActualCompetitor d σ)
    (hp : PrivateWitnesses d σ) (hb : A.diagram.cycle.count = 15)
    (F : Frame d σ A.diagram.cycle) (full : originalBlock F.root = interiorSites d)
    (nine : F.rim.size=9) : False := by
  have prof := fan_profile A hp hb F full (Classification.AnnularOrbit.base F nine)
  obtain ⟨_,_,mem⟩ := AnnularFans.Census.remaining F hb nine full (actual_routes A hp hb F).2.1
    A.diagram.normalized A.strict prof.1 prof.2
  have small := List.length_pos_of_mem mem
  rw [AnnularFans.Census.rest_count] at small
  omega

/-- Genuine unknown original frames in the remaining three sizes are sent to
the complete surviving price domain. -/
theorem alternatives {d : Fin 28 → Point} {σ : ℝ} (A : ActualCompetitor d σ)
    (hp : PrivateWitnesses d σ) (hb : A.diagram.cycle.count = 15)
    (F : Frame d σ A.diagram.cycle) :
    (∃ rev, ∃ S : Reading 10 F.rim.size rev, appendDigits "" (word F S) ∈ Central10.Census.residual) ∨
    (∃ rev, ∃ S : Reading 11 F.rim.size rev, appendDigits "" (word F S) ∈ Central11.Census.residual) ∨
    (∃ rev, ∃ S : Reading 12 F.rim.size rev, appendDigits "" (word F S) ∈ Central12.Census.residual) := by
  have routes := actual_routes A hp hb F
  have full := DiskCovering.N28.Lower.B15.SingleLeaf.saturated F hb routes.1 A.strict A.diagram.normalized hp
  rcases routes.2.2.2 with h|h|h|h
  · exact (excluded A hp hb F full h).elim
  · have bd := fan_profile A hp hb F full (Classification.AnnularOrbit.base F h)
    exact Or.inl (Central10.Census.remaining F hb h full routes.2.1 A.diagram.normalized A.strict bd.1 bd.2)
  · have bd := fan_profile A hp hb F full (Classification.AnnularOrbit.base F h)
    exact Or.inr (Or.inl (Central11.Census.remaining F hb h full routes.2.1 A.diagram.normalized A.strict bd.1 bd.2))
  · have bd := fan_profile A hp hb F full (Classification.AnnularOrbit.base F h)
    exact Or.inr (Or.inr (Central12.Census.remaining F hb h full routes.2.1 A.diagram.normalized A.strict bd.1 bd.2))

end DiskCovering.N28.Lower.B15.NineShell
