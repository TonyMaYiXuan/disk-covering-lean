module

public import DiskCovering.N23.Lower.Classification.FanPaths
public import DiskCovering.Geometry.Radial.BoundaryPathSpan
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
meta import DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow
meta import DiskCovering.Geometry.Radial.BoundaryPathSpan
meta import DiskCovering.N23.Lower.Classification.FanPaths

@[expose] public section

/-! Two fixed sine comparisons bound original owner paths of one or two
edges.  Both complementary responsibility chains are retained, so these
lemmas never identify index distance with the shorter geometric arc. -/
namespace DiskCovering.N23.Lower.Classification
open Root (U gapCap gapCap_pos upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.Radial.BoundaryPathSpan
open scoped BigOperators Classical
noncomputable section

theorem four_rod_window_check :
    Exact.Interval.RationalTrig.checkSinTurn (9 / 100) (53 / 100) (54 / 100) = true := by
  decide +kernel

theorem six_rod_window_check :
    Exact.Interval.RationalTrig.checkSinTurn (27 / 200) (3 / 4) (751 / 1000) = true := by
  decide +kernel

theorem four_rod_window_sine :
    2 * U < Real.sin ((2 * Real.pi * (9 / 50)) / 2) := by
  have hcheck : Exact.Interval.RationalTrig.checkSinTurn ((9 / 50 : ℚ) / 2) (53 / 100) (54 / 100) = true := by
    rw [show (9 / 50 : ℚ) / 2 = 9 / 100 by norm_num]
    exact four_rod_window_check
  have h := Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check
    (upper := 2 * upperRadiusQ) (cap := 9 / 50)
    hcheck (by norm_num [upperRadiusQ])
  convert h using 1 <;> push_cast <;> (try dsimp [U]); ring_nf

theorem six_rod_window_sine :
    3 * U < Real.sin ((2 * Real.pi * (27 / 100)) / 2) := by
  have hcheck : Exact.Interval.RationalTrig.checkSinTurn ((27 / 100 : ℚ) / 2) (3 / 4) (751 / 1000) = true := by
    rw [show (27 / 100 : ℚ) / 2 = 27 / 200 by norm_num]
    exact six_rod_window_check
  have h := Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check
    (upper := 3 * upperRadiusQ) (cap := 27 / 100)
    hcheck (by norm_num [upperRadiusQ])
  convert h using 1 <;> push_cast <;> (try dsimp [U]); ring_nf

private theorem neighbor_window_check : ∀ b : Fin 16, 13 ≤ b.val →
    DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.check b.val (b.val - 11) = true := by native_decide

private theorem window_card_check : ∀ b : Fin 16, 13 ≤ b.val → ∀ a : Fin b.val,
    ((Finset.univ : Finset (Fin b.val)).filter
      (fun j => DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a j ≤ b.val - 11)).card ≤ b.val - 10 := by
  native_decide

private theorem no_three_adjacent_13 : ∀ a b c : Fin 13,
    a ≠ b → b ≠ c → a ≠ c →
    cyclicSpan a b ≤ 1 → cyclicSpan b c ≤ 1 → cyclicSpan a c ≤ 1 → False := by
  native_decide

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

theorem owner_one_edge_span {i j : Fin D.B}
    (hij : VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner j)) :
    cyclicSpan i j ≤ D.B - 12 := by
  let p : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) :=
    .cons hij .nil
  apply DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (U := U) (A := (gapCap : ℝ)) (θ := 2 * Real.pi * (9 / 50))
    (ℓ := 1) (M := 10) D.rho_lt.le gapCap_pos.le
    (fun i => (D.arc_lt_gapCap i).le) (by positivity)
    (by linarith [Real.pi_pos]) (by norm_num; exact four_rod_window_sine)
    (by norm_num [gapCap]; nlinarith [Real.pi_pos])
    (by have h := D.thirteen_le_boundary; have hc : D.boundary.count = D.B := rfl; omega)
    (by have h := D.boundary_le_fifteen; have hc : D.boundary.count = D.B := rfl; omega) p
  change 1 ≤ 1; exact le_rfl

theorem owner_two_edge_span {s : Fin D.m} {i j : Fin D.B}
    (hi : VoronoiAdjacent D.center s (D.boundary.owner i))
    (hj : VoronoiAdjacent D.center s (D.boundary.owner j)) :
    cyclicSpan i j ≤ D.B - 11 := by
  let p : (siteGraph D.center).Walk (D.boundary.owner i) (D.boundary.owner j) :=
    .cons (voronoiDualGraph_symmetric D.center hi) (.cons hj .nil)
  apply DiskCovering.Geometry.Radial.BoundaryPathSpan.BoundaryCycle.owner_path_span D.boundary D.covering
    (U := U) (A := (gapCap : ℝ)) (θ := 2 * Real.pi * (27 / 100))
    (ℓ := 2) (M := 9) D.rho_lt.le gapCap_pos.le
    (fun i => (D.arc_lt_gapCap i).le) (by positivity)
    (by linarith [Real.pi_pos]) (by norm_num; exact six_rod_window_sine)
    (by norm_num [gapCap]; nlinarith [Real.pi_pos])
    (by have h := D.thirteen_le_boundary; have hc : D.boundary.count = D.B := rfl; omega)
    (by have h := D.boundary_le_fifteen; have hc : D.boundary.count = D.B := rfl; omega) p
  change 2 ≤ 2; exact le_rfl

def ownerNeighbors (s : Fin D.m) : Finset (Fin D.B) :=
  Finset.univ.filter (fun i => VoronoiAdjacent D.center s (D.boundary.owner i))

theorem ownerNeighbors_window (s : Fin D.m) :
    ∃ a : Fin D.B, ∀ b ∈ D.ownerNeighbors s,
      DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a b ≤ D.B - 11 := by
  apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.common_window
    (neighbor_window_check ⟨D.B, by have h := D.boundary_le_fifteen; omega⟩
      D.thirteen_le_boundary) D.boundary.count_pos (D.ownerNeighbors s)
  intro i hi j hj
  exact D.owner_two_edge_span (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

theorem ownerNeighbors_card (s : Fin D.m) : (D.ownerNeighbors s).card ≤ D.B - 10 := by
  obtain ⟨a, ha⟩ := D.ownerNeighbors_window s
  have hs : D.ownerNeighbors s ⊆ Finset.univ.filter
      (fun j => DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a j ≤ D.B - 11) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha j hj⟩
  exact (Finset.card_le_card hs).trans
    (window_card_check ⟨D.B, by have h := D.boundary_le_fifteen; omega⟩
      D.thirteen_le_boundary a)

theorem fanOwner_neighbor (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i + 1)) :
    D.fanOwner hq i k ∈ D.ownerNeighbors (D.centralBoundary.vertex i) := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [D.fanOwner_label]
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.adjacent_original D.normalizedCover
    (D.externalStar_vertex_adjacent i _)

theorem fanLength_bound (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) : D.fanLength i ≤ D.B - 11 := by
  let f : Fin (D.fanLength i + 1) →
      {j // j ∈ D.ownerNeighbors (D.centralBoundary.vertex i)} :=
    fun k => ⟨D.fanOwner hq i k, D.fanOwner_neighbor hq i k⟩
  have hi : Function.Injective f := by
    intro a b he
    exact D.fanOwner_injective hq i (congrArg Subtype.val he)
  have hc := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin, Fintype.card_coe] at hc
  have hn := D.ownerNeighbors_card (D.centralBoundary.vertex i)
  have hB := D.thirteen_le_boundary
  omega

/-- B=13 has no pure-owner face, using actual face edges and both real
endpoint chains; hence its cap count is zero before annular normalization. -/
theorem b13_no_outer_face (hB : D.B = 13) (f : D.Face) :
    ¬ f.val ⊆ D.boundaryOwners := by
  intro hf
  obtain ⟨a, ha⟩ := (D.owner_iff (f.labels 0)).mp (hf (f.labels_mem 0))
  obtain ⟨b, hb⟩ := (D.owner_iff (f.labels 1)).mp (hf (f.labels_mem 1))
  obtain ⟨c, hc⟩ := (D.owner_iff (f.labels 2)).mp (hf (f.labels_mem 2))
  have hab : a ≠ b := by
    intro he
    exact f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1)
      (ha.symm.trans ((congrArg D.boundary.owner he).trans hb))
  have hbc : b ≠ c := by
    intro he
    exact f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2)
      (hb.symm.trans ((congrArg D.boundary.owner he).trans hc))
  have hac : a ≠ c := by
    intro he
    exact f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2)
      (ha.symm.trans ((congrArg D.boundary.owner he).trans hc))
  have hp (x y : Fin 3) (hxy : x ≠ y) :
      VoronoiAdjacent D.center (f.labels x) (f.labels y) :=
    f.edge_is_voronoi_adjacent D.normalizedCover.no_three_collinear x y hxy
  have h₁ := D.owner_one_edge_span (i := a) (j := b) (by rw [ha, hb]; exact hp 0 1 (by decide))
  have h₂ := D.owner_one_edge_span (i := b) (j := c) (by rw [hb, hc]; exact hp 1 2 (by decide))
  have h₃ := D.owner_one_edge_span (i := a) (j := c) (by rw [ha, hc]; exact hp 0 2 (by decide))
  have hcast (i j : Fin D.B) : cyclicSpan (Fin.cast hB i) (Fin.cast hB j) = cyclicSpan i j := by
    simp only [cyclicSpan, Fin.val_cast, hB]
  apply no_three_adjacent_13 (Fin.cast hB a) (Fin.cast hB b) (Fin.cast hB c)
  · intro he; exact hab (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val he))
  · intro he; exact hbc (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val he))
  · intro he; exact hac (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val he))
  · rw [hcast]; omega
  · rw [hcast]; omega
  · rw [hcast]; omega

theorem b13_capCount_zero (hB : D.B = 13) : D.capCount = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  exact D.b13_no_outer_face hB f ((D.mem_outerFaces f).mp hf)

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
