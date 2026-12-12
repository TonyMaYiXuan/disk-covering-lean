module

public import DiskCovering.N30.Lower.Classification.OneDeep.Obstruction
public import DiskCovering.N30.Lower.Classification.OwnerWindows
public import DiskCovering.N30.Lower.Classification.LimitDiagram
public import DiskCovering.N30.Lower.Classification.FewCenters
public import DiskCovering.Proof.CaseCover

@[expose] public section

namespace DiskCovering.N30.Lower.Classification
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Proof (StrictCaseCover)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

/-- The two counts refer to the least strict cardinality; the second index is the
number of positive-length owners of the prepared, unchanged physical diagram. -/
inductive PreparedCase where
  | twentyNine (owners : Fin 3)
  | thirty (owners : Fin 5)

def PreparedCase.count : PreparedCase → ℕ
  | .twentyNine _ => 29
  | .thirty _ => 30

def PreparedCase.boundaryCount : PreparedCase → ℕ
  | .twentyNine j => 16 + j.val
  | .thirty j => 15 + j.val

/-- In an eleven-nonowner diagram the same root block carries the nine shell
edges, both actual deep labels and the protected disk they must cover together. -/
structure CriticalTwoDeep {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (v : InteriorVertex D.center) : Prop where
  all_interior : originalBlock v = interiorSites D.center
  rim : ∃ P : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data D.center (originalBlock v),
    P.size = 9 ∧ (deepSites D.center).card = 2 ∧
    (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock v)).card = 11 ∧
    (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges D.center (originalBlock v)).card = 21 ∧
    (∑ i : Fin P.size, DiskCovering.Geometry.Basic.SignedAngle.turn (PhysicalRim.carrier P i)
      (PhysicalRim.carrier P (finRotate P.size i))) = 1
  protected_disk : ∃ x y : Fin D.m, x ≠ y ∧ deepSites D.center = {x,y} ∧
    ∀ p : Point, length p ≤ 1-4*upperRadius →
      sqDist p (D.center x) ≤ D.rho^2 ∨ sqDist p (D.center y) ≤ D.rho^2

theorem critical_two_deep {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hU : D.rho < upperRadius) (hN : D.m = D.B+11) (hB : D.B ≤ 19)
    (v : InteriorVertex D.center) (horigin : VoronoiCell D.center v.val (0,0))
    (hdeep : v.val ∉ shellSites D.center) : CriticalTwoDeep D v := by
  classical
  obtain ⟨hQ,P,h9,hd,hf,he,hw⟩ := OneDeep.critical_nine D hU hN hB v horigin hdeep
  refine ⟨hQ,⟨P,h9,hd,hf,he,hw⟩,?_⟩
  obtain ⟨x,y,hxy,hlabels⟩ := Finset.card_eq_two.mp hd
  refine ⟨x,y,hxy,hlabels,?_⟩
  intro p hp
  obtain ⟨i,hi,hrod⟩ := ProtectedCore.served_by_deep D hU hp
  rw [hlabels,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact Or.inl hrod
  · exact Or.inr hrod

structure StrictModel (ρ : ℝ) where
  count : ℕ
  least : LeastStrictCount radius count
  minimizer : Fin count → Point
  normalized : ∀ i, inUnitDisk (minimizer i)
  attained : covers count minimizer (optimalRadius count)
  above_fifth : (1/5 : ℝ) < optimalRadius count
  diagram : RadialStrictVoronoiCover count radius
  prepared_radius : diagram.rho < ρ
  prepared_cover : covers diagram.m diagram.center ρ
  trace : ℕ → LimitDiagram.Diagram count radius
  trace_initial : (trace 0).val = diagram
  frozen : ∀ k, LimitDiagram.shape (trace k) = LimitDiagram.shape (trace 0)
  positions : LimitDiagram.Slot count → Point
  trace_minimum : Filter.Tendsto (fun k => (trace k).val.rho) Filter.atTop (nhds (optimalRadius count))
  trace_points : Filter.Tendsto (fun k => LimitDiagram.points (trace k)) Filter.atTop (nhds positions)
  trace_sites : LimitDiagram.sites positions = minimizer
  private_minimum : PrivateWitnesses minimizer (optimalRadius count)
  same_count : diagram.m = count
  gap_cap : ∀ i : Fin diagram.B, (Energy.Analytic.RadialStrictVoronoiCover.arc diagram) i < (OwnerWindows.maxTurn : ℝ)
  above_minimum : optimalRadius count < ρ
  root : InteriorVertex diagram.center
  at_origin : VoronoiCell diagram.center root.val (0, 0)
  deep : root.val ∉ shellSites diagram.center
  autonomous : centralDisk (1 - 2 * diagram.rho) ⊆ diskUnion diagram.center diagram.rho (originalBlock root)
  block_size : 11 ≤ (originalBlock root).card
  critical : diagram.m = diagram.B+11 → CriticalTwoDeep diagram root

def preparedRealizes (ρ : ℝ) (k : PreparedCase) (M : StrictModel ρ) : Prop :=
  M.count = k.count ∧ M.diagram.B = k.boundaryCount

theorem prepared_case_cover : StrictCaseCover 30 radius preparedRealizes := by
  intro c r hc hr
  obtain ⟨m, hm, hleast, s, hs, d, hd⟩ := exists_least_count hc hr
  obtain ⟨cmin, hunit, hcov, hmin⟩ := attained_radius hd
  have hhalf : radius < 1/2 := radius_lt_upperRadius.trans (by norm_num [upperRadius,upperRadiusQ])
  obtain ⟨T,p,trace,hshape,hρ,hpts,hunit',hcov',hprivate⟩ :=
    LimitDiagram.stable_at_minimum hcov (hmin.trans_lt hs) hhalf hleast
  let D := (trace 0).val
  have heq : D.m = m := (trace 0).property
  let ρ := (max r D.rho + radius)/2
  have hσ : max r D.rho < radius := max_lt hr D.rho_lt
  have hmid : max r D.rho < ρ := by dsimp [ρ]; linarith
  have hup : ρ < radius := by dsimp [ρ]; linarith
  have hfirst : r < ρ := (le_max_left _ _).trans_lt hmid
  have hprep : D.rho < ρ := (le_max_right _ _).trans_lt hmid
  have hminimum : optimalRadius m ≤ D.rho :=
    csInf_le (feasible_bddBelow m) ⟨_,LimitDiagram.sites_cover (trace 0)⟩
  have hU := D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨v, horigin, hdeep, hcentral, _⟩ := exists_autonomous_block D hU
  let : NeZero D.m := ⟨ne_of_gt D.positive⟩
  let cut := cutData v horigin (deep_bypass D.normalizedCover)
  have hcard : 11 ≤ (originalBlock v).card := TenDisk.eleven_le_block D.covering hU cut
  have hint : 11 ≤ D.interiorSites.card := hcard.trans (Finset.card_le_card (originalBlock_subset v))
  have htotal := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
  let M : StrictModel ρ :=
    { count := m
      least := hleast
      minimizer := LimitDiagram.sites p
      normalized := fun i => hunit' (.inl i)
      attained := hcov'
      above_fifth := fifth_lt_attained_radius hm hcov'
      diagram := D
      prepared_radius := hprep
      prepared_cover := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering hprep.le
      trace := trace
      trace_initial := rfl
      frozen := fun k => (hshape k).trans (hshape 0).symm
      positions := p
      trace_minimum := hρ
      trace_points := hpts
      trace_sites := rfl
      private_minimum := hprivate
      same_count := heq
      gap_cap := OwnerWindows.actual_gap D hU
      above_minimum := hminimum.trans_lt hprep
      root := v
      at_origin := horigin
      deep := hdeep
      autonomous := hcentral
      block_size := hcard
      critical := fun hN => critical_two_deep D hU hN (by omega) v horigin hdeep }
  have hcount := actual_count_ge_twenty_nine D hU
  obtain ⟨hb, hbudget⟩ := owner_budget D hU
  have h15 := thirty_le_of_fifteen D hU
  by_cases h : m = 29
  · have hB : 16 ≤ D.B := by omega
    let j : Fin 3 := ⟨D.B - 16, by omega⟩
    exact ⟨ρ, .twentyNine j, M, hfirst, hup, h, by change D.B = 16 + (D.B - 16); omega⟩
  · have h30 : m = 30 := by omega
    let j : Fin 5 := ⟨D.B - 15, by omega⟩
    exact ⟨ρ, .thirty j, M, hfirst, hup, h30, by change D.B = 15 + (D.B - 15); omega⟩

end DiskCovering.N30.Lower.Classification
