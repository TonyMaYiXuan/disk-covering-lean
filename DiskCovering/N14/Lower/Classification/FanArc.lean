module

public import DiskCovering.N14.Lower.Classification.BoundaryChords
public import DiskCovering.N14.Lower.Geometry.BoundaryArcChain

@[expose] public section

/-! Common two- and three-rod footprints on the full original owner circle.
Only the actual endpoints are supplied.  The consecutive physical gap
bounds join their polar-angle lifts, so an intervening isolated ear does
not have to be assigned a fictitious inner neighbour. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance
noncomputable section

theorem boundaryPoint_unitPoint (t : ℝ) :
    unitPoint (2*Real.pi*t)=boundaryPoint t := by
  simp [unitPoint,polarPoint,boundaryPoint]

theorem boundary_footprint_span {r : ℝ} (p : Point) (t : ℕ→ℝ) (n : ℕ)
    (hr0 : 0≤r) (hr1 : r<1)
    (hgap : ∀i<n,0≤t (i+1)-t i ∧ t (i+1)-t i≤responsibilityCap)
    (hclose : ∀i≤n,length (vsub p (boundaryPoint (t i)))≤r) :
    t n-t 0≤Real.arcsin r/Real.pi := by
  let q := fun i => 2*Real.pi*t i
  have hstep (i : ℕ) (hi : i<n) :
      0≤q (i+1)-q i ∧ q (i+1)-q i≤Real.pi/3 := by
    have h := hgap i hi
    have hcap : responsibilityCap<1/6 := responsibilityCap_lt_one_ninth.trans (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h.2 (show 0≤2*Real.pi by positivity)
    dsimp only [q]
    constructor
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hd (i : ℕ) (hi : i≤n) : sqDist p (unitPoint (q i))≤4*(r/2)^2 := by
    have hh := hclose i hi
    have hlen := length_nonneg (vsub p (boundaryPoint (t i)))
    have he := length_sq (vsub p (boundaryPoint (t i)))
    change _=sqDist p (boundaryPoint (t i)) at he
    dsimp only [q]
    rw [boundaryPoint_unitPoint]
    nlinarith
  have h := DiskCovering.N14.Lower.Geometry.BoundaryArcChain.span_le q n (by linarith : 0≤r/2)
    (by linarith : r/2<1/2) hstep hd
  rw [show 2*(r/2)=r by ring] at h
  apply (le_div_iff₀ Real.pi_pos).2
  dsimp only [q] at h
  nlinarith

theorem arcsin_two_rods_lt {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ<radiusMajorant) :
    Real.arcsin (2*ρ)/Real.pi<fourRodCap := by
  apply (div_lt_iff₀ Real.pi_pos).2
  rw [mul_comm fourRodCap Real.pi]
  apply (Real.arcsin_lt_iff_lt_sin
    (show 2*ρ∈Set.Icc (-1 : ℝ) 1 by
      constructor <;> linarith [radiusMajorant_lt_one_third])
    (show Real.pi*fourRodCap∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      have hc0 : 0<fourRodCap := by norm_num [fourRodCap,fourRodCapRat]
      have hc1 : fourRodCap<1/2 := by norm_num [fourRodCap,fourRodCapRat]
      constructor <;> nlinarith [Real.pi_pos])).2
  linarith [two_radiusMajorant_lt_sin_fourRodCap]

theorem arcsin_three_rods_lt {ρ : ℝ} (hρ0 : 0≤ρ) (hρ : ρ<radiusMajorant) :
    Real.arcsin (3*ρ)/Real.pi<threeRodFootprintCap := by
  apply (div_lt_iff₀ Real.pi_pos).2
  rw [mul_comm threeRodFootprintCap Real.pi]
  apply (Real.arcsin_lt_iff_lt_sin
    (show 3*ρ∈Set.Icc (-1 : ℝ) 1 by
      constructor <;> linarith [radiusMajorant_lt_one_third])
    (show Real.pi*threeRodFootprintCap∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      have hc0 : 0<threeRodFootprintCap := by
        norm_num [threeRodFootprintCap,threeRodFootprintCapRat]
      have hc1 : threeRodFootprintCap<1/2 := by
        norm_num [threeRodFootprintCap,threeRodFootprintCapRat]
      constructor <;> nlinarith [Real.pi_pos])).2
  linarith [three_radiusMajorant_lt_sin_threeRodFootprintCap]

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

theorem cyclic_footprint_span (hρ : ρ<radiusMajorant)
    (start : Fin D.boundaryCount) (n : ℕ) (hn : n≤D.boundaryCount)
    (p : Point) (r : ℝ) (hr0 : 0≤r) (hr1 : r<1)
    (hclose : ∀i≤n,
      length (vsub p (boundaryPoint (D.cycle.turns (D.cyclicIndex start i).castSucc)))≤r) :
    D.cyclicTurn start n≤Real.arcsin r/Real.pi := by
  let F := D.cyclicMap start
  have hg (i : ℕ) (hi : i<n) :
      0≤D.cyclicTurn start (i+1)-D.cyclicTurn start i ∧
      D.cyclicTurn start (i+1)-D.cyclicTurn start i≤responsibilityCap := by
    rw [D.cyclicTurn_gap start ⟨i,by omega⟩]
    exact ⟨(D.responsibility_pos _).le,(D.responsibility_lt_cap hρ _).le⟩
  have hd (i : ℕ) (hi : i≤n) :
      length (vsub (F.frame D.liftedTurn p)
        (boundaryPoint (D.cyclicTurn start i)))≤r := by
    rw [← D.cyclic_anchor start i,F.frame_length]
    exact hclose i hi
  have h := boundary_footprint_span (F.frame D.liftedTurn p)
    (D.cyclicTurn start) n hr0 hr1 hg hd
  simpa only [D.cyclicTurn_zero,sub_zero] using h

theorem two_rod_block (hρ : ρ<radiusMajorant)
    (start : Fin D.boundaryCount) (n : ℕ) (hn : n≤D.boundaryCount)
    (p : Point)
    (hclose : ∀i≤n,
      length (vsub p (boundaryPoint (D.cycle.turns (D.cyclicIndex start i).castSucc)))≤2*ρ) :
    D.cyclicTurn start n<fourRodCap :=
  (D.cyclic_footprint_span hρ start n hn p (2*ρ)
    (by linarith [D.prepared.cover.1])
    (by linarith [radiusMajorant_lt_one_third]) hclose).trans_lt
      (arcsin_two_rods_lt D.prepared.cover.1 hρ)

theorem three_rod_block (hρ : ρ<radiusMajorant)
    (start : Fin D.boundaryCount) (n : ℕ) (hn : n≤D.boundaryCount)
    (p : Point)
    (hclose : ∀i≤n,
      length (vsub p (boundaryPoint (D.cycle.turns (D.cyclicIndex start i).castSucc)))≤3*ρ) :
    D.cyclicTurn start n≤Real.arcsin (3*ρ)/Real.pi ∧
      D.cyclicTurn start n<threeRodFootprintCap := by
  have h := D.cyclic_footprint_span hρ start n hn p (3*ρ)
    (by linarith [D.prepared.cover.1])
    (by linarith [radiusMajorant_lt_one_third]) hclose
  exact ⟨h,h.trans_lt (arcsin_three_rods_lt D.prepared.cover.1 hρ)⟩

/-- A genuine inner/outer Voronoi adjacency supplies two rods through its
own common point. No common point is substituted from another face. -/
theorem adjacent_site_distance {i j : Fin D.prepared.m}
    (h : VoronoiAdjacent D.prepared.center i j) :
    length (vsub (D.prepared.center i) (D.prepared.center j))≤2*ρ := by
  obtain ⟨w,hi,hj⟩ := h.2
  have hri : length (vsub w (D.prepared.center i))≤ρ :=
    length_le_of_sq_le D.prepared.cover.1 (cell_distance_le D.prepared.cover hi)
  have hrj : length (vsub w (D.prepared.center j))≤ρ :=
    length_le_of_sq_le D.prepared.cover.1 (cell_distance_le D.prepared.cover hj)
  have ht := length_vsub_triangle (D.prepared.center i) w (D.prepared.center j)
  rw [length_vsub_swap (D.prepared.center i) w] at ht
  linarith

/-- Every endpoint of a block of owners adjacent to one actual inner site
is reached by three real rods. In later ear-reduced blocks this theorem is
applied to the adjoining active owner at an omitted ear's endpoint. -/
theorem fan_anchor_three_rods (start : Fin D.boundaryCount) (n : ℕ) (hn : 0<n)
    (inner : Fin D.prepared.m)
    (hlink : ∀k<n,VoronoiAdjacent D.prepared.center inner
      (D.cycle.owner (D.cyclicIndex start k))) :
    ∀k≤n,length (vsub (D.prepared.center inner)
      (boundaryPoint (D.cycle.turns (D.cyclicIndex start k).castSucc)))≤3*ρ := by
  intro k hk
  by_cases hkn : k<n
  · have hdist := D.adjacent_site_distance (hlink k hkn)
    have hend : length (vsub
        (boundaryPoint (D.cycle.turns (D.cyclicIndex start k).castSucc))
        (D.prepared.center (D.cycle.owner (D.cyclicIndex start k))))≤ρ :=
      length_le_of_sq_le D.prepared.cover.1
      (cell_distance_le D.prepared.cover
        (D.cycle.arc_endpoints (D.cyclicIndex start k)).1)
    have htri := length_vsub_triangle (D.prepared.center inner)
      (D.prepared.center (D.cycle.owner (D.cyclicIndex start k)))
      (boundaryPoint (D.cycle.turns (D.cyclicIndex start k).castSucc))
    rw [length_vsub_swap
      (D.prepared.center (D.cycle.owner (D.cyclicIndex start k)))] at htri
    linarith
  · have hkn : k=n := by omega
    subst k
    let last := D.cyclicIndex start (n-1)
    have hdist := D.adjacent_site_distance (hlink (n-1) (by omega))
    have hend : length (vsub (D.cycle.switch last)
        (D.prepared.center (D.cycle.owner last)))≤ρ :=
      length_le_of_sq_le D.prepared.cover.1
      (cell_distance_le D.prepared.cover (D.cycle.switch_cells last).1)
    have he : D.cycle.switch last=
        boundaryPoint (D.cycle.turns (D.cyclicIndex start n).castSucc) := by
      rw [D.cycle.switch_eq_next_start]
      have hnext := D.cyclicIndex_next start (n-1)
      simpa only [Nat.sub_add_cancel (by omega : 1≤n)] using
        congrArg (fun j => boundaryPoint (D.cycle.turns j.castSucc)) hnext.symm
    rw [he] at hend
    have ht := length_vsub_triangle (D.prepared.center inner)
      (D.prepared.center (D.cycle.owner last))
      (boundaryPoint (D.cycle.turns (D.cyclicIndex start n).castSucc))
    rw [length_vsub_swap (D.prepared.center (D.cycle.owner last))] at ht
    linarith

theorem fan_block_cap (hρ : ρ<radiusMajorant)
    (start : Fin D.boundaryCount) (n : ℕ) (hn : 0<n) (hnB : n≤D.boundaryCount)
    (inner : Fin D.prepared.m)
    (hlink : ∀k<n,VoronoiAdjacent D.prepared.center inner
      (D.cycle.owner (D.cyclicIndex start k))) :
    D.cyclicTurn start n<threeRodFootprintCap :=
  (D.three_rod_block hρ start n hnB (D.prepared.center inner)
    (D.fan_anchor_three_rods start n hn inner hlink)).2

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
