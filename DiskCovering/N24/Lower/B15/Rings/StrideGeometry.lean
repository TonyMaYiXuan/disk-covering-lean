module

public import DiskCovering.N24.Lower.B15.Rings.ActualLayouts
public import DiskCovering.N24.Lower.B15.Circle.SixGuardRadius
public import DiskCovering.N24.Lower.B15.Radial.SevenExclusion
public import DiskCovering.Energy.SupportCapacity.UnitCircleFootprint

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.StrideGeometry
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N24.Lower.B14 DiskCovering.N24.Lower.B15.Circle DiskCovering.Geometry.Basic.SignedAngle DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
open DiskCovering.Geometry.Radial.BoundaryCenterWinding DiskCovering.Geometry.Basic.VectorAngle Minimality.B13OwnerArea DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

abbrev arcMax : ℝ:=9861/125000
def share (i : Fin D.B) := DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.share comparisonRadius (p D i)
def enter (i : Fin D.B) := turn (arcStart D.boundary i) (p D i)
def leave (i : Fin D.B) := turn (p D i) (D.boundary.switch i)

theorem range_of_owner (hu : D.rho≤comparisonRadius) (i : Fin D.B) :
    0<length (p D i) ∧ |length (p D i)-1|≤comparisonRadius := by
  have f:=boundary_center_far D.covering (D.boundary.owner_boundary i)
  have sq:=length_sq (p D i)
  have wall:=D.radial_wall (D.boundary.owner i)
  have z:=sq_nonneg D.rho
  have lt : comparisonRadius<1 := by norm_num [comparisonRadius,comparisonQ]
  change _≤length (p D i) at f
  have top : length (p D i)≤1 := by change sqNorm (p D i)<1-D.rho^2 at wall;nlinarith [length_nonneg (p D i)]
  exact ⟨by linarith,abs_le.mpr ⟨by linarith,by linarith [D.radius_nonneg]⟩⟩

structure Bounds (i : Fin D.B) : Prop where
  domain : share D i∈physicalDomain comparisonRadius
  assigned : (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i≤share D i
  upper : share D i≤arcMax
  left : enter D i≤share D i/2
  right : leave D i≤share D i/2
  lower : radialT comparisonRadius (share D i)≤Circle.SixGuardRadius.normRadius (p D i)

theorem owner (hu : D.rho≤comparisonRadius) (i : Fin D.B) : Bounds D i := by
  obtain ⟨pos,near⟩:=range_of_owner D hu i
  have u0 : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have u1 : comparisonRadius<1 := by norm_num [comparisonRadius,comparisonQ]
  have cv := DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering hu
  have hl:=cell_distance_le cv (D.boundary.arc_endpoints i).1
  have hh:=cell_distance_le cv (D.boundary.arc_endpoints i).2
  have arcSmall:=D.boundary.arc_span_lt_one_sixth D.normalizedCover D.rho_half i
  have posArc:=(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) i
  have interval:=DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.effective_interval u0.le u1 pos near
    (show D.boundary.turns i.succ-D.boundary.turns i.castSucc∈Set.Ioo (0:ℝ) (1/2) from ⟨posArc,by linarith⟩) hl hh
  have domain:=DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.physical u0.le u1 pos near
  have right:=DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.covered_turn u0.le u1 pos near (D.boundary.switch_unit i) hh
  have left:=DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.covered_turn u0.le u1 pos near (arcStart_unit D.boundary i) hl
  have b : comparisonRadius*radialT comparisonRadius (share D i)≤length (p D i) :=
    DiskCovering.Energy.SupportCapacity.UnitCircleFootprint.radial_lower u0 u1 pos near
  have cut := DiskCovering.N24.Lower.B15.Radial.cap_nonexpanding domain
  change outerRadius comparisonRadius (share D i)≤Circle.SixGuardRadius.cut at cut
  have c : radialT comparisonRadius (share D i)*comparisonRadius≤Circle.SixGuardRadius.cut := by
    rwa [radialT,div_mul_cancel₀ _ u0.ne']
  have cap : maxArc comparisonRadius ≤ arcMax := by
    simpa [arcMax, Radial.SevenGapData.cap] using DiskCovering.N24.Lower.B15.Radial.arc_cap
  refine ⟨domain, ?_, domain.2.trans cap, ?_, (le_abs_self _).trans right, ?_⟩
  · dsimp [share];change (DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) i+2*|_|≤_ at interval
    linarith [abs_nonneg ((turn (p D i) (boundaryPoint (D.boundary.turns i.castSucc))+
      turn (p D i) (boundaryPoint (D.boundary.turns i.succ)))/2)]
  · have absEq : |enter D i|=|turn (p D i) (arcStart D.boundary i)| := by
      rw [enter,abs_turn,abs_turn,angle_symm]
    exact (le_abs_self _).trans (absEq.trans_le left)
  · apply (le_div_iff₀ u0).mpr
    exact le_min (by linarith) c

theorem responsibility (hu : D.rho≤comparisonRadius) (S : Finset (Fin D.B)) :
    1-((D.B:ℝ)-(S.card:ℝ))*arcMax≤∑ i∈S,share D i :=
  ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) S (fun i _=>(owner D hu i).assigned.trans (owner D hu i).upper)).trans
    (Finset.sum_le_sum (fun i _=>(owner D hu i).assigned))

def walk (i : Fin D.B) (n : ℕ):=D.boundary.next^[n] i
private theorem succ (i : Fin D.B) (n : ℕ) : walk D i (n+1)=D.boundary.next (walk D i n) := by
  simp [walk,Function.iterate_succ_apply']

private theorem bridge (i : Fin D.B) :
    turn (p D i) (p D (D.boundary.next i))=leave D i+enter D (D.boundary.next i) := by
  simpa only [leave,enter,←switch_eq_arcStart_next] using
    center_edge_turn D.boundary D.normalizedCover D.rho_half i

private theorem chain (i : Fin D.B) (k : ℕ) :
    (∑ j∈Finset.range (k+1),turn (p D (walk D i j)) (p D (walk D i (j+1))))=
    leave D i+(∑ j∈Finset.range k,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (walk D i (j+1)))+enter D (walk D i (k+1)) := by
  induction k with
  | zero=>simp [walk,bridge]
  | succ k ih=>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ (f:=fun j=>(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) (walk D i (j+1)))]
    let v:=walk D i (k+1)
    have edge : turn (p D v) (p D (walk D i (k+1+1)))=leave D v+enter D (walk D i (k+1+1)) := by
      rw [succ D i (k+1)];exact bridge D v
    have arc : enter D v+leave D v=(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc D) v := owner_arc_turn D.boundary D.normalizedCover D.rho_half v
    rw [edge];linarith

/-- Every uncontracted responsibility interval is counted once between two
true endpoints. Endpoint shares also pay the physical radial lower bounds. -/
theorem arcSpanBound (hr : R≤comparisonRadius) (i : Fin D.B) (n : ℕ) (lo : 0<n) (short : n≤4) :
    turn (p D i) (p D (walk D i n))≤
      (share D i+share D (walk D i n))/2+((n-1:ℕ):ℝ)*arcMax := by
  cases n with
  | zero=>omega
  | succ k=>
    have hu:=D.rho_lt.le.trans hr
    have eq:=B16.CapRows.short_arc_angle D hr i short
    change value (p D i) (p D (walk D i (k+1)))=∑ j∈Finset.range (k+1),gap D (walk D i j) at eq
    have step (j : ℕ) : gap D (walk D i j)/(2*Real.pi)=turn (p D (walk D i j)) (p D (walk D i (j+1))) := by
      rw [succ];rfl
    change value _ _/(2*Real.pi)≤_
    rw [eq,Finset.sum_div]
    simp_rw [step]
    rw [chain]
    have middle:=Finset.sum_le_sum (s:=Finset.range k) (fun j _=>
      (owner D hu (walk D i (j+1))).assigned.trans (owner D hu (walk D i (j+1))).upper)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at middle
    simp only [Nat.add_sub_cancel] 
    calc
      _ ≤ share D i / 2 + (k : ℝ) * arcMax + share D (walk D i (k + 1)) / 2 :=
        add_le_add (add_le_add (owner D hu i).right middle) (owner D hu (walk D i (k + 1))).left
      _ = _ := by ring

end
end DiskCovering.N24.Lower.B15.Rings.StrideGeometry
