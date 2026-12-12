module

public import DiskCovering.N23.Lower.Classification.B15CapFaces
public import DiskCovering.N23.Lower.Classification.CyclicLift
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource

@[expose] public section

/-! Compression of a block of three or four original responsibility arcs.
The first left endpoint and last right endpoint are joined through their
actual OO edge. Their distance is at most 4ρ. Four individual arc caps
keep this particular lifted interval below a half turn; hence its full
length is strictly less than one sixth of a turn. All fifteen original
arcs remain in the subsequent complement budget.
-/
namespace DiskCovering.N23.Lower.Classification
open Root (U U_lt_quarter gapCap gapCap_pos)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section

namespace B15ArcBlocks

def window {b : ℕ} (a : Fin b) (n : ℕ) : Finset (Fin b) :=
  Finset.univ.image (fun k : Fin n=>advance a k.val)

end B15ArcBlocks

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

def ownerArcChart : DiskCovering.N23.Lower.Classification.CyclicLift.Chart D.B (gapCap : ℝ) where
  positive:=D.boundary.count_pos
  turn:=fun i=>D.boundary.turns i-D.boundary.turns 0
  initial:=sub_self _
  final:=by
    rw [D.boundary.period]
    change D.boundary.turns 0+1-D.boundary.turns 0=1
    ring
  adjacent:=by
    intro i
    have he : (D.boundary.turns i.succ-D.boundary.turns 0)-
        (D.boundary.turns i.castSucc-D.boundary.turns 0)=(Energy.Analytic.RadialStrictVoronoiCover.arc D) i := by
      dsimp only [Energy.Analytic.RadialStrictVoronoiCover.arc];ring
    rw [he]
    exact ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) i).le,(D.arc_lt_gapCap i).le⟩

def ownerArcPoint (p : Point) : Point := rotatePoint (-D.boundary.turns 0) p

theorem ownerArcChart_point (i : Fin D.B) :
    D.ownerArcChart.point i=D.ownerArcPoint (boundaryPoint (D.boundary.turns i.castSucc)) := by
  change boundaryPoint (D.boundary.turns i.castSucc-D.boundary.turns 0)=_
  exact (DiskCovering.Geometry.Radial.BoundaryPhase.rotate_to_origin _ _).symm

theorem ownerArcChart_point_next (i : Fin D.B) :
    D.ownerArcChart.point (finRotate D.B i)=D.ownerArcPoint (D.boundary.switch i) := by
  rw [D.ownerArcChart_point]
  apply congrArg D.ownerArcPoint
  simpa only [D.boundary.next_eq_finRotate] using (D.boundary.switch_eq_next_start i).symm

theorem ownerArcPoint_distance (p q : Point) :
    length (vsub (D.ownerArcPoint p) (D.ownerArcPoint q))=length (vsub p q) := by
  change Real.sqrt (sqDist (D.ownerArcPoint p) (D.ownerArcPoint q))=Real.sqrt (sqDist p q)
  rw [show sqDist (D.ownerArcPoint p) (D.ownerArcPoint q)=sqDist p q from
    DiskCovering.Geometry.Radial.BoundaryPhase.sqDist_rotatePoint _ _ _]

theorem ownerArcChart_index (hB : D.B=15) (a : Fin D.B) (k : ℕ) :
    D.ownerArcChart.index ((a.val+k : ℕ) : ℤ)=advance a k := by
  let _ := hB
  apply Fin.ext
  have hh := D.ownerArcChart.index_val ((a.val+k : ℕ) : ℤ)
  change _=((finRotate D.B)^[k] a).val
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  zify
  exact hh

theorem ownerArcChart_gap (hB : D.B=15) (a : Fin D.B) (k : ℕ) :
    D.ownerArcChart.lift ((a.val+(k+1) : ℕ) : ℤ)-
      D.ownerArcChart.lift ((a.val+k : ℕ) : ℤ)=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (advance a k) := by
  have hi : ((a.val+(k+1) : ℕ) : ℤ)=((a.val+k : ℕ) : ℤ)+1 := by push_cast;ring
  rw [hi,D.ownerArcChart.gap_eq,D.ownerArcChart_index hB]
  dsimp only [ownerArcChart,Energy.Analytic.RadialStrictVoronoiCover.arc]
  ring

theorem ownerArcBlock_sum (hB : D.B=15) (a : Fin D.B) (n : ℕ) (hn : n≤4) :
    (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=
      D.ownerArcChart.lift ((a.val+n : ℕ) : ℤ)-D.ownerArcChart.lift (a.val : ℤ) := by
  have hinj : Function.Injective (fun k : Fin n=>advance a k.val) := by
    intro i j hij
    apply Fin.ext
    have hh := congrArg Fin.val hij
    simp only [advance,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hB] at hh
    have hi:=i.isLt
    have hj:=j.isLt
    have ha : a.val<15 := lt_of_lt_of_eq a.isLt hB
    omega
  rw [DiskCovering.N23.Lower.Classification.B15ArcBlocks.window,Finset.sum_image (fun _ _ _ _ he=>hinj he)]
  let u : ℕ→ℝ := fun k=>D.ownerArcChart.lift ((a.val+k : ℕ) : ℤ)
  have he (k : ℕ) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) (advance a k)=u (k+1)-u k :=
    (D.ownerArcChart_gap hB a k).symm
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun k=>u (k+1)-u k),Finset.sum_range_sub]
  simp only [u,Nat.add_zero]

theorem ownerArcBlock_card (hB : D.B=15) (a : Fin D.B) (n : ℕ) (hn : n≤4) :
    (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n).card=n := by
  have hinj : Function.Injective (fun k : Fin n=>advance a k.val) := by
    intro i j hij
    apply Fin.ext
    have hh := congrArg Fin.val hij
    simp only [advance,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hB] at hh
    have hi:=i.isLt
    have hj:=j.isLt
    have ha : a.val<15 := lt_of_lt_of_eq a.isLt hB
    omega
  rw [DiskCovering.N23.Lower.Classification.B15ArcBlocks.window,Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin]

/-- The interval contains every responsibility arc of the block, including
the arcs owned by tips which are absent from a peeled combinatorial ring. -/
theorem b15_owner_block_short (hB : D.B=15) (a : Fin D.B) (n : ℕ)
    (hn : n=3 ∨ n=4)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (advance a (n-1)))) :
    (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<1/6 := by
  have hn4 : n≤4 := by omega
  let u:=D.ownerArcChart.lift (a.val : ℤ)
  let v:=D.ownerArcChart.lift ((a.val+n : ℕ) : ℤ)
  let b:=advance a (n-1)
  have hsum : (∑ j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=v-u :=
    D.ownerArcBlock_sum hB a n hn4
  have hδ0 : 0≤v-u := by
    rw [←hsum]
    exact Finset.sum_nonneg (fun j _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le)
  have hδcap : v-u≤(n : ℝ)*(gapCap : ℝ) := by
    rw [←hsum]
    calc
      _≤∑ _j∈DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a n,(gapCap : ℝ) :=
        Finset.sum_le_sum (fun j _=>(D.arc_lt_gapCap j).le)
      _=(n : ℝ)*(gapCap : ℝ) := by simp [D.ownerArcBlock_card hB a n hn4]
  have hδhalf : v-u<1/2 := by
    have hnR : (n : ℝ)≤4 := by exact_mod_cast hn4
    have hc := mul_le_mul_of_nonneg_right hnR gapCap_pos.le
    norm_num [gapCap] at hc hδcap
    linarith
  have hu : boundaryPoint u=D.ownerArcChart.point a := by
    dsimp only [u]
    rw [←D.ownerArcChart.anchors,D.ownerArcChart.index_fin]
  have hv : boundaryPoint v=D.ownerArcChart.point (finRotate D.B b) := by
    dsimp only [v]
    rw [←D.ownerArcChart.anchors,D.ownerArcChart_index hB]
    have he : advance a n=finRotate D.B b := by
      dsimp only [b]
      rcases hn with rfl|rfl <;>
        simp only [advance,Function.iterate_succ_apply']
    rw [he]
  have hleft : length (vsub (boundaryPoint u)
      (D.ownerArcPoint (D.center (D.boundary.owner a))))≤D.rho := by
    rw [hu,D.ownerArcChart_point,D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg (D.anchor_rods a).1
  have hright : length (vsub (boundaryPoint v)
      (D.ownerArcPoint (D.center (D.boundary.owner b))))≤D.rho := by
    rw [hv,D.ownerArcChart_point_next,D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg (cell_distance_le D.covering
      (D.boundary.switch_cells b).1)
  have hmid : length (vsub (D.ownerArcPoint (D.center (D.boundary.owner a)))
      (D.ownerArcPoint (D.center (D.boundary.owner b))))≤2*D.rho := by
    rw [D.ownerArcPoint_distance]
    exact DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length D.covering hadj
  have hrod : length (vsub (boundaryPoint u) (boundaryPoint v))≤4*D.rho := by
    have h₁:=length_vsub_triangle (boundaryPoint u)
      (D.ownerArcPoint (D.center (D.boundary.owner a))) (boundaryPoint v)
    have h₂:=length_vsub_triangle (D.ownerArcPoint (D.center (D.boundary.owner a)))
      (D.ownerArcPoint (D.center (D.boundary.owner b))) (boundaryPoint v)
    rw [length_vsub_swap (D.ownerArcPoint (D.center (D.boundary.owner b)))
      (boundaryPoint v)] at h₂
    linarith
  rw [hsum]
  apply DiskCovering.Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 4 U (1/6) D.rho u v
    (by norm_num) (by norm_num) D.rho_lt.le hδ0 (by linarith)
    (by linarith) (by simpa using hrod)
  rw [show Real.pi*(1/6)=Real.pi/6 by ring,Real.sin_pi_div_six]
  nlinarith [U_lt_quarter]

/-- Two compressed blocks cannot contain seven distinct original owners.
Overlap is counted only once in the complement, and arc positivity handles
the overlap in the upper estimate. -/
theorem b15_no_seven_owner_blocks (hB : D.B=15) (S T : Finset (Fin D.B))
    (hc : 7≤(S∪T).card) (hS : (∑ j∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<1/6)
    (hT : (∑ j∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<1/6) : False := by
  have hlo := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) (S∪T)
    (fun i _=>(D.arc_lt_gapCap i).le)
  change 1-((D.B : ℝ)-((S∪T).card : ℝ))*(gapCap : ℝ)≤
    ∑ j∈S∪T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j at hlo
  have hsum : (∑ j∈S∪T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤(∑ j∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)+(∑ j∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j) := by
    have he : (∑ j∈S∪T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)+∑ j∈S∩T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j=(∑ j∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)+∑ j∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j :=
      Finset.sum_union_inter
    have hi : 0≤∑ j∈S∩T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j := Finset.sum_nonneg (fun j _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le)
    linarith
  have hcR : (7 : ℝ)≤((S∪T).card : ℝ) := by exact_mod_cast hc
  have hBR : (D.B : ℝ)=15 := by exact_mod_cast hB
  rw [hBR] at hlo
  have hcap : (15-((S∪T).card : ℝ))*(gapCap : ℝ)≤8*(gapCap : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) gapCap_pos.le
  norm_num [gapCap] at hlo hcap
  linarith

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
