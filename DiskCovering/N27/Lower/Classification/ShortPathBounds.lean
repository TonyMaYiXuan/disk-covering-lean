module

public import DiskCovering.N27.Lower.Classification.Bundle00
meta import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.Geometry.Wheel.PolarChordDistance

@[expose] public section

open DiskCovering.N27.Root (upperRadiusQ upperRadius_pos upperRadius_lt_one upperRadius)


/-!
Actual short center paths and the two possible circle-angle directions.
The only finite gates are three small rational sine estimates. All distance
and responsibility-angle statements concern the original prepared cover.
-/

namespace DiskCovering.N27.Lower.Classification.ShortPaths

open scoped BigOperators
noncomputable section

def gapCap : ℝ := 233/500
def pathLength (j : Fin 3) : ℕ := j.val+1
def maxSide (j : Fin 3) : ℕ := ![11,10,8] j
def angleFloorQ (j : Fin 3) : ℚ := ![97/100,31/20,12/5] j
def sineLowerQ (j : Fin 3) : ℚ := ![463/1000,694/1000,93/100] j
def angleFloor (j : Fin 3) : ℝ := (angleFloorQ j : ℝ)

theorem sine_gate (j : Fin 3) :
    Exact.Interval.RationalTrig.checkSinRadian (angleFloorQ j/2) (sineLowerQ j) 1 = true := by
  revert j; native_decide


/-- The exact 55-rod B14 certificates use this tighter actual-arc cap. -/
theorem tight_owner_sine_gate :
    Exact.Interval.RationalTrig.checkSinRadian (465791 / 2000000) upperRadiusQ (231 / 1000) = true := by
  native_decide

theorem arcsin_upper_le_tight_owner_cap :
    Real.arcsin upperRadius ≤ 465791 / 2000000 := by
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ tight_owner_sine_gate).1
  have hdom : (465791 / 2000000 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_gt_three]
  apply (Real.arcsin_le_iff_le_sin
    (show upperRadius ∈ Set.Icc (-1 : ℝ) 1 from
      ⟨by linarith [upperRadius_pos], upperRadius_lt_one.le⟩) hdom).2
  simpa [upperRadius, upperRadiusQ] using hs


theorem arcsin_upper_le_owner_cap : Real.arcsin upperRadius ≤ 233 / 1000 :=
  arcsin_upper_le_tight_owner_cap.trans (by norm_num)

theorem scalar_gates (j : Fin 3) :
    0 ≤ angleFloor j ∧ angleFloor j ≤ Real.pi ∧
      ((pathLength j : ℝ)+1)*upperRadius < Real.sin (angleFloor j/2) ∧
      angleFloor j+(maxSide j : ℝ)*gapCap < 2*Real.pi := by
  have hs := (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ (sine_gate j)).1
  have hpi := Real.pi_gt_d20
  norm_num at hpi
  refine ⟨?_,?_,?_,?_⟩
  · fin_cases j <;> norm_num [angleFloor,angleFloorQ]
  · fin_cases j <;> norm_num [angleFloor,angleFloorQ] <;> linarith
  · fin_cases j <;>
      norm_num [angleFloor,angleFloorQ,sineLowerQ,pathLength,
        upperRadius,upperRadiusQ] at hs ⊢ <;> linarith
  · fin_cases j <;>
      norm_num [angleFloor,angleFloorQ,maxSide,gapCap] <;> linarith

/-- Uniform successive-difference bounds telescope on every genuine finite
subinterval. The argument preserves both endpoints, including the seam. -/
theorem sequence_difference_bound {n : ℕ} (x : Fin (n+1) → ℝ) (D : ℝ)
    (hstep : ∀ i : Fin n, x i.succ-x i.castSucc ≤ D)
    (a b : Fin (n+1)) (hab : a.val ≤ b.val) :
    x b-x a ≤ ((b.val-a.val : ℕ) : ℝ)*D := by
  let X : ℕ → ℝ := fun k => if hk : k < n+1 then x ⟨k,hk⟩ else 0
  let f : ℕ → ℝ := fun k => X (a.val+k)
  have hlocal (k : ℕ) (hk : k ∈ Finset.range (b.val-a.val)) :
      f (k+1)-f k ≤ D := by
    have hk' := Finset.mem_range.mp hk
    have hidx : a.val+k < n := by omega
    have hidx0 : a.val+k < n+1 := by omega
    have hidx1 : a.val+(k+1) < n+1 := by omega
    have h := hstep ⟨a.val+k,hidx⟩
    simp only [f, X, dite_eq_left hidx0, dite_eq_left hidx1]
    convert h using 1 ; congr 2
  have hsum : (∑ k ∈ Finset.range (b.val-a.val), (f (k+1)-f k)) ≤
      ((b.val-a.val : ℕ) : ℝ)*D := by
    calc
      _ ≤ ∑ _k ∈ Finset.range (b.val-a.val), D := Finset.sum_le_sum hlocal
      _ = _ := by simp
  have hf0 : f 0 = x a := by
    simp only [f, Nat.add_zero, X, dite_eq_left a.isLt]
  have hfb : f (b.val-a.val) = x b := by
    have he : a.val+(b.val-a.val) = b.val := by omega
    simp only [f, he, X, dite_eq_left b.isLt]
  rw [Finset.sum_range_sub,hf0,hfb] at hsum
  exact hsum

def endpoint {n : ℕ} (i : Fin n) (side : Fin 2) : Fin (n+1) :=
  ⟨i.val+side.val,by omega⟩

/-- The ordinary index difference and its complementary cyclic difference
are both retained. Neither is assumed to be the shorter geometric angle. -/
def cyclicSpan {n : ℕ} (i j : Fin n) : ℕ :=
  let d := (i.val-j.val)+(j.val-i.val)
  min d (n-d)

theorem cyclicSpan_comm {n : ℕ} (i j : Fin n) : cyclicSpan i j = cyclicSpan j i := by
  simp only [cyclicSpan,Nat.add_comm]

@[simp] theorem cyclicSpan_self {n : ℕ} (i : Fin n) : cyclicSpan i i = 0 := by
  simp [cyclicSpan]

/-- Choose one of the TWO genuine endpoints of each ordered owner arc.
If the owner span violates the proposed bound, the selected endpoints have
at most M responsibility gaps in either circular direction. -/
theorem balanced_endpoints {n M : ℕ} (hM : M+2 ≤ n) (hn : n ≤ 2*M)
    (i j : Fin n) (hij : i.val < j.val)
    (hbad : n-M-2 < cyclicSpan i j) :
    ∃ s t : Fin 2, (endpoint i s).val ≤ (endpoint j t).val ∧
      (endpoint j t).val-(endpoint i s).val ≤ M ∧
      n-((endpoint j t).val-(endpoint i s).val) ≤ M := by
  have hspan : cyclicSpan i j = min (j.val-i.val) (n-(j.val-i.val)) := by
    simp [cyclicSpan,Nat.sub_eq_zero_of_le hij.le]
  rw [hspan] at hbad
  have hmin : n-M-1 ≤ j.val-i.val ∧ n-M-1 ≤ n-(j.val-i.val) := by omega
  by_cases hlo : j.val-i.val < n-M
  · refine ⟨0,1,?_,?_,?_⟩ <;> norm_num [endpoint] <;> omega
  by_cases hhi : M < j.val-i.val
  · refine ⟨1,0,?_,?_,?_⟩ <;> norm_num [endpoint] <;> omega
  · refine ⟨0,0,?_,?_,?_⟩ <;> norm_num [endpoint] <;> omega

end
end DiskCovering.N27.Lower.Classification.ShortPaths

namespace DiskCovering.N27.Lower.Classification.ActualCompetitor
open Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.N27.Lower.Classification.ShortPaths Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R)

def ownerPhase (i : Fin (C.ownerCycle.count+1)) : ℝ :=
  2*Real.pi*C.ownerCycle.turns i

def ownerEndpoint (i : Fin C.ownerCycle.count) (side : Fin 2) : Point :=
  boundaryPoint (C.ownerCycle.turns (DiskCovering.N27.Lower.Classification.ShortPaths.endpoint i side))

theorem ownerPhase_step (i : Fin C.ownerCycle.count) :
    C.ownerPhase i.succ-C.ownerPhase i.castSucc ≤ DiskCovering.N27.Lower.Classification.ShortPaths.gapCap := by
  have ha := (Real.arcsin_le_arcsin C.below_upper.le).trans
    arcsin_upper_le_owner_cap
  calc
    _ = C.responsibilityAngle i := by
      dsimp [ownerPhase,responsibilityAngle,Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc]
      ring
    _ ≤ 2*Real.arcsin C.coveringRadius := C.responsibilityAngle_le i
    _ ≤ 2*(233/1000 : ℝ) := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = DiskCovering.N27.Lower.Classification.ShortPaths.gapCap := by norm_num [DiskCovering.N27.Lower.Classification.ShortPaths.gapCap]


theorem ownerPhase_step_tight (i : Fin C.ownerCycle.count) :
    C.ownerPhase i.succ-C.ownerPhase i.castSucc ≤ 465791/1000000 := by
  have ha := (Real.arcsin_le_arcsin C.below_upper.le).trans
    arcsin_upper_le_tight_owner_cap
  calc
    _ = C.responsibilityAngle i := by
      dsimp [ownerPhase,responsibilityAngle,Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc]
      ring
    _ ≤ 2*Real.arcsin C.coveringRadius := C.responsibilityAngle_le i
    _ ≤ 2*(465791/2000000 : ℝ) := mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = _ := by norm_num

theorem ownerPhase_period :
    C.ownerPhase (Fin.last C.ownerCycle.count)-C.ownerPhase 0 = 2*Real.pi := by
  dsimp [ownerPhase]
  have hp := C.ownerCycle.period
  have hp' : C.ownerCycle.turns (Fin.last C.ownerCycle.count) =
      C.ownerCycle.turns 0 + 1 := by
    convert hp using 1
    congr 2
  rw [hp']
  ring

theorem ownerPhase_difference_bound (a b : Fin (C.ownerCycle.count+1))
    (hab : a.val ≤ b.val) : C.ownerPhase b-C.ownerPhase a ≤
      ((b.val-a.val : ℕ) : ℝ)*DiskCovering.N27.Lower.Classification.ShortPaths.gapCap :=
  sequence_difference_bound C.ownerPhase _ C.ownerPhase_step a b hab

theorem ownerPhase_complement_bound (a b : Fin (C.ownerCycle.count+1))
    (hab : a.val ≤ b.val) :
    2*Real.pi-(C.ownerPhase b-C.ownerPhase a) ≤
      ((C.ownerCycle.count-(b.val-a.val) : ℕ) : ℝ)*DiskCovering.N27.Lower.Classification.ShortPaths.gapCap := by
  have hleft := C.ownerPhase_difference_bound 0 a (by simp)
  have hright := C.ownerPhase_difference_bound b (Fin.last C.ownerCycle.count) (by
    simp only [Fin.val_last]
    omega)
  simp only [Fin.val_zero,Nat.sub_zero,Fin.val_last] at hleft hright
  have hnat : C.ownerCycle.count-b.val+a.val = C.ownerCycle.count-(b.val-a.val) := by omega
  calc
    _ = (C.ownerPhase (Fin.last C.ownerCycle.count)-C.ownerPhase b)+
        (C.ownerPhase a-C.ownerPhase 0) := by linarith [C.ownerPhase_period]
    _ ≤ ((C.ownerCycle.count-b.val : ℕ) : ℝ)*DiskCovering.N27.Lower.Classification.ShortPaths.gapCap+
        (a.val : ℝ)*DiskCovering.N27.Lower.Classification.ShortPaths.gapCap := add_le_add hright hleft
    _ = _ := by rw [← add_mul,← Nat.cast_add,hnat]

theorem actual_edge_length {i j : Fin C.siteCount}
    (hij : (siteGraph C.centers).Adj i j) :
    length (vsub (C.centers i) (C.centers j)) ≤ 2*C.coveringRadius := by
  obtain ⟨_hne,p,hpi,hpj⟩ := hij
  have hi := length_le_radius_of_sqDist_le C.radius_nonneg (cell_distance_le C.covers_actual hpi)
  have hj := length_le_radius_of_sqDist_le C.radius_nonneg (cell_distance_le C.covers_actual hpj)
  have htri := length_vsub_triangle (C.centers i) p (C.centers j)
  rw [length_vsub_swap (C.centers i) p] at htri
  linarith

theorem actual_walk_length {i j : Fin C.siteCount}
    (p : (siteGraph C.centers).Walk i j) :
    length (vsub (C.centers i) (C.centers j)) ≤ 2*C.coveringRadius*(p.length : ℝ) := by
  induction p with
  | nil => simp [vsub,length,sqNorm]
  | @cons i j k hij p ih =>
    calc
      _ ≤ length (vsub (C.centers i) (C.centers j))+
          length (vsub (C.centers j) (C.centers k)) := length_vsub_triangle _ _ _
      _ ≤ 2*C.coveringRadius+2*C.coveringRadius*(p.length : ℝ) :=
        add_le_add (C.actual_edge_length hij) ih
      _ = _ := by simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]; ring

theorem ownerEndpoint_length (i : Fin C.ownerCycle.count) (side : Fin 2) :
    length (vsub (C.ownerEndpoint i side) (C.centers (C.ownerCycle.owner i))) ≤
      C.coveringRadius := by
  have hends := C.ownerCycle.arc_endpoints i
  fin_cases side
  · apply length_le_radius_of_sqDist_le C.radius_nonneg
    apply cell_distance_le C.covers_actual
    change VoronoiCell C.centers (C.ownerCycle.owner i)
      (boundaryPoint (C.ownerCycle.turns (DiskCovering.N27.Lower.Classification.ShortPaths.endpoint i ⟨0, by omega⟩)))
    rw [show DiskCovering.N27.Lower.Classification.ShortPaths.endpoint i ⟨0, by omega⟩ = i.castSucc from Fin.ext (by simp [DiskCovering.N27.Lower.Classification.ShortPaths.endpoint])]
    exact hends.1
  · apply length_le_radius_of_sqDist_le C.radius_nonneg
    apply cell_distance_le C.covers_actual
    change VoronoiCell C.centers (C.ownerCycle.owner i)
      (boundaryPoint (C.ownerCycle.turns (DiskCovering.N27.Lower.Classification.ShortPaths.endpoint i ⟨1, by omega⟩)))
    rw [show DiskCovering.N27.Lower.Classification.ShortPaths.endpoint i ⟨1, by omega⟩ = i.succ from Fin.ext (by simp [DiskCovering.N27.Lower.Classification.ShortPaths.endpoint])]
    exact hends.2

/-- The two chosen real endpoint anchors are linked through the SAME actual
center path. Its vertices may repeat; no shortcut or independent movement
is used. -/
theorem ownerEndpoint_path_bound {i j : Fin C.ownerCycle.count} {ℓ : ℕ}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ ℓ) (s t : Fin 2) :
    length (vsub (C.ownerEndpoint i s) (C.ownerEndpoint j t)) ≤
      2*((ℓ : ℝ)+1)*upperRadius := by
  have ha := C.ownerEndpoint_length i s
  have hb := C.ownerEndpoint_length j t
  have hp := C.actual_walk_length p
  have hlenR : (p.length : ℝ) ≤ ℓ := by exact_mod_cast hlen
  calc
    _ ≤ length (vsub (C.ownerEndpoint i s) (C.centers (C.ownerCycle.owner i)))+
        length (vsub (C.centers (C.ownerCycle.owner i)) (C.ownerEndpoint j t)) :=
      length_vsub_triangle _ _ _
    _ ≤ C.coveringRadius+
        (length (vsub (C.centers (C.ownerCycle.owner i)) (C.centers (C.ownerCycle.owner j)))+
          length (vsub (C.centers (C.ownerCycle.owner j)) (C.ownerEndpoint j t))) :=
      add_le_add ha (length_vsub_triangle _ _ _)
    _ ≤ C.coveringRadius+(2*C.coveringRadius*(p.length : ℝ)+C.coveringRadius) := by
      apply add_le_add (le_refl _)
      apply add_le_add hp
      simpa only [length_vsub_swap (C.centers (C.ownerCycle.owner j)) (C.ownerEndpoint j t)] using hb
    _ = 2*((p.length : ℝ)+1)*C.coveringRadius := by ring
    _ ≤ 2*((ℓ : ℝ)+1)*C.coveringRadius :=
      mul_le_mul_of_nonneg_right (by linarith) C.radius_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left C.below_upper.le (by positivity)

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
