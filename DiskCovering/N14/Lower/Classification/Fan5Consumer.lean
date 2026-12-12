module

public import DiskCovering.N14.Lower.Classification.Fan5Witness
public import DiskCovering.N14.Lower.Classification.FanArc
public import DiskCovering.N14.Lower.Classification.SmallCore

@[expose] public section

/-! Real B11 long-fan consumer.  Every witness is the faceWitness of one
of the original TriangleCore edges.  Pair rods, avoiding-disk radial
coverage, norm bounds, and the opposite responsibility budget are proved
here from those actual objects and the full original owner circle. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.Basic (InTriangle length length_sq sqNorm vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Radial.SmallCarrierRadial DiskCovering.N14.Lower.Classification.RadialCapacity DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.FiniteComplex.FiniteRodArc
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} {D : ActualBoundaryData ρ}

theorem GuardedEdge.radial_segment (E : GuardedEdge D) {p : Point}
    (hp : OnSegment E.edgePoint.1 E.edgePoint.2 p) : sqDist p E.witness ≤ ρ^2 := by
  obtain ⟨s,hs,rfl⟩ := hp
  apply DiskCovering.Geometry.Radial.DiskRadialShadow.blend_in_disk hs.1 hs.2
  · convert E.rods.1 using 1; dsimp [GuardedEdge.edgePoint,sqDist]; ring
  · convert E.rods.2.1 using 1; dsimp [GuardedEdge.edgePoint,sqDist]; ring

theorem SmallCore.TriangleCore.witness_pair (K : SmallCore.TriangleCore D)
    (i j : Fin 3) : sqDist (K.edge i).witness (K.edge j).witness ≤ 4*ρ^2 := by
  have hcommon : ∀ i j : Fin 3, ∃ k : Fin 3,
      (k=i ∨ k=SmallCore.next (by decide) i) ∧
      (k=j ∨ k=SmallCore.next (by decide) j) := by decide +kernel
  obtain ⟨k,hki,hkj⟩ := hcommon i j
  have hrod (a : Fin 3) (hka : k=a ∨ k=SmallCore.next (by decide) a) :
      sqDist (K.edge a).witness (D.prepared.center (K.label k)) ≤ ρ^2 := by
    rcases hka with h | h
    · rw [h]
      simpa only [K.edge_left] using (K.edge a).rods.1
    · rw [h]
      simpa only [K.edge_right] using (K.edge a).rods.2.1
  exact DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le (hrod i hki) (hrod j hkj)

theorem SmallCore.TriangleCore.witness_radial (K : SmallCore.TriangleCore D)
    (order : Fin 3 ≃ Fin 3) :
    ∀ e : Point, sqNorm e=1 → ∃ i t, 0<t ∧
      sqDist (vsmul t e) (K.edge (order i)).witness ≤ ρ^2 := by
  intro e he
  obtain ⟨t,ht,edge,hedge,hsegment⟩ := SmallCore.TriangleCore.radial D K e he
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hedge
  refine ⟨order.symm j,t,ht,?_⟩
  rw [order.apply_symm_apply]
  exact (K.edge j).radial_segment (by simpa only [hj] using hsegment)

/-- Five remaining owners contain the third guard and four other actual
responsibility arcs.  Two telescoping bounds, not a selected scalar cut,
give the original 1-H-4A inequality. -/
theorem ActualBoundaryData.opposite_guard_budget (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) (start : Fin D.boundaryCount)
    (j : Fin D.boundaryCount) (k : ℕ) (hk0 : 6≤k) (hk1 : k<11)
    (hj : j=D.cyclicIndex start k) :
    1-D.cyclicTurn start 6-4*responsibilityCap ≤ D.responsibility j := by
  have hgap (i : ℕ) (hi : i<11) :
      D.cyclicTurn start (i+1)-D.cyclicTurn start i ≤ responsibilityCap := by
    rw [D.cyclicTurn_gap start ⟨i,by omega⟩]
    exact (D.responsibility_lt_cap hρ _).le
  have hleft := gap_chain_upper (D.cyclicTurn start) 11 responsibilityCap hgap 6 k hk0
    (by omega)
  have hright := gap_chain_upper (D.cyclicTurn start) 11 responsibilityCap hgap
    (k+1) 11 (by omega) le_rfl
  have hstep := D.cyclicTurn_gap start ⟨k,by omega⟩
  change D.cyclicTurn start (k+1)-D.cyclicTurn start k = _ at hstep
  rw [← hj] at hstep
  have hperiod : D.cyclicTurn start 11=1 := by simpa only [hB] using D.cyclicTurn_period start
  rw [hperiod] at hright
  have hcount : ((k-6 : ℕ) : ℝ)+((11-(k+1) : ℕ) : ℝ)=4 := by
    exact_mod_cast (show k-6+(11-(k+1))=4 by omega)
  have hcountCap := congrArg (fun n : ℝ => n*responsibilityCap) hcount
  rw [add_mul] at hcountCap
  linarith only [hleft,hright,hstep,hcountCap]

theorem GuardedEdge.first_anchor (E : GuardedEdge D) :
    sqDist E.witness (boundaryPoint (D.cycle.turns E.guard.castSucc)) ≤ 4*ρ^2 := by
  have h := cell_distance_le D.prepared.cover (D.cycle.arc_endpoints E.guard).1
  exact DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le E.rods.2.2 h

theorem GuardedEdge.last_anchor (E : GuardedEdge D) :
    sqDist E.witness (D.cycle.switch E.guard) ≤ 4*ρ^2 := by
  have h := cell_distance_le D.prepared.cover (D.cycle.switch_cells E.guard).1
  exact DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le E.rods.2.2 h

/-- No B11 triangle core has two guards at the ends of a six-owner fan.
The third guard is located in the five-owner complement.  The only rod
input is the original seven anchors' three-rod bound to one actual inner
site; isolated skipped ears may obtain it from either adjacent owner. -/
theorem SmallCore.TriangleCore.six_owner_fan_impossible
    (K : SmallCore.TriangleCore D) (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) (start : Fin D.boundaryCount)
    (order : Fin 3 ≃ Fin 3)
    (hfirst : (K.edge (order 1)).guard=start)
    (hlast : (K.edge (order 0)).guard=D.cyclicIndex start 5)
    (thirdOffset : ℕ) (hthird0 : 6≤thirdOffset) (hthird1 : thirdOffset<11)
    (hthird : (K.edge (order 2)).guard=D.cyclicIndex start thirdOffset)
    (inner : Fin 3)
    (hclose : ∀ i≤6,
      length (vsub (D.prepared.center (K.label inner))
        (boundaryPoint (D.cycle.turns (D.cyclicIndex start i).castSucc))) ≤ 3*ρ) : False := by
  let H := D.cyclicTurn start 6
  let a := D.responsibility (K.edge (order 2)).guard
  let frame := (D.cyclicMap start).frame D.liftedTurn
  let w : Fin 3 → Point := fun i => (K.edge (order i)).witness
  have hρ0 := D.prepared.cover.1
  have hU2 : ρ^2 ≤ radiusMajorant^2 := pow_le_pow_left₀ hρ0 hρ.le 2
  have hfoot := D.three_rod_block hρ start 6 (by omega)
    (D.prepared.center (K.label inner)) hclose
  have hbound := D.cyclicTurn_bounds hρ start 6 (by omega)
  have hH0 : Fan5Scalar.H0 ≤ H := by
    have h := hbound.2.2.2
    norm_num [hB,responsibilityCap,responsibilityCapRat,Fan5Scalar.H0] at h ⊢
    linarith
  have hH1 : H ≤ Fan5Scalar.H1 := by
    have h := hfoot.2
    norm_num [threeRodFootprintCap,threeRodFootprintCapRat,Fan5Scalar.H1] at h ⊢
    exact h.le
  have hs : Fan5Scalar.S H ≤ 3*radiusMajorant := by
    have harg : Real.pi*H ≤ Real.arcsin (3*ρ) := by
      have h := (le_div_iff₀ Real.pi_pos).mp hfoot.1
      nlinarith only [h]
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2) ≤ Real.pi*H by
        have hp := mul_nonneg Real.pi_pos.le hbound.1
        linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two (3*ρ)) harg
    rw [Real.sin_arcsin (by linarith) (by linarith [radiusMajorant_lt_one_third])] at hsin
    exact hsin.trans (by linarith)
  have hdomain : Fan5Scalar.Domain H := ⟨hH0,hH1,hs⟩
  have haphys : CapacityScalar.Physical radiusMajorant a :=
    D.responsibility_physical_domain hρ _
  have hbudget : 1-H-4*responsibilityCap ≤ a :=
    D.opposite_guard_budget hρ hB start _ thirdOffset hthird0 hthird1 hthird
  have hout (i : Fin 3) : radiusMajorant < length (w i) :=
    witness_outside hρ (K.edge (order i))
  have houtsq (i : Fin 3) : radiusMajorant^2 < sqNorm (w i) := by
    have hp := mul_pos (sub_pos.mpr (hout i))
      (show 0 < length (w i)+radiusMajorant by linarith [hout i,radiusMajorant_pos])
    rw [← length_sq]
    nlinarith only [hp]
  have hcover := K.witness_radial order
  have htri := Fan5Witness.triangle_of_radial_disks w ρ hρ0
    (fun i => hρ.trans (hout i)) hcover
  have htriframe : InTriangle (frame (w 0)) (frame (w 1)) (frame (w 2)) (0,0) := by
    exact Fan5Witness.triangle_rotate (-D.liftedTurn start.val) htri
  have hpairs (i j : Fin 3) : sqDist (frame (w i)) (frame (w j)) ≤ 4*radiusMajorant^2 := by
    rw [(D.cyclicMap start).frame_sqDist]
    have h := K.witness_pair (order i) (order j)
    nlinarith only [h,hU2]
  have hstart : sqDist (w 1)
      (boundaryPoint (D.cycle.turns (D.cyclicIndex start 0).castSucc)) ≤ 4*ρ^2 := by
    rw [D.cyclicIndex_zero]
    simpa only [hfirst] using (K.edge (order 1)).first_anchor
  have hend : sqDist (w 0)
      (boundaryPoint (D.cycle.turns (D.cyclicIndex start 6).castSucc)) ≤ 4*ρ^2 := by
    have h := (K.edge (order 0)).last_anchor
    rw [hlast,D.cycle.switch_eq_next_start,← D.cyclicIndex_next start 5] at h
    exact h
  have hstartFrame : sqDist (frame (w 1)) (boundaryPoint 0) ≤ 4*radiusMajorant^2 := by
    have h := (D.cyclicMap start).frame_sqDist D.liftedTurn (w 1)
      (boundaryPoint (D.cycle.turns (D.cyclicIndex start 0).castSucc))
    rw [D.cyclic_anchor,D.cyclicTurn_zero] at h
    nlinarith only [h,hstart,hU2]
  have hendFrame : sqDist (frame (w 0)) (boundaryPoint H) ≤ 4*radiusMajorant^2 := by
    have h := (D.cyclicMap start).frame_sqDist D.liftedTurn (w 0)
      (boundaryPoint (D.cycle.turns (D.cyclicIndex start 6).castSucc))
    rw [D.cyclic_anchor] at h
    nlinarith only [h,hend,hU2]
  have hnorm (i : Fin 3) : sqNorm (frame (w i))=sqNorm (w i) :=
    (D.cyclicMap start).frame_norm _ _
  have hlower : CapacityScalar.t radiusMajorant a-radiusMajorant ≤ length (frame (w 2)) := by
    have ht := D.owner_norm_lower hρ (K.edge (order 2)).guard
    change CapacityScalar.t radiusMajorant a ≤ length (K.edge (order 2)).owner at ht
    have hd := witness_owner_distance (K.edge (order 2))
    have he : length (frame (w 2))=length (w 2) := by dsimp [length]; rw [hnorm]
    rw [he]
    linarith
  apply Fan5Witness.excludes_rotated (p := frame (w 0)) (q := frame (w 1))
    (w := frame (w 2)) (β := H/2) hdomain haphys hbudget
    (by rw [hnorm]; exact houtsq 0)
    (by rw [hnorm]; exact houtsq 1)
    (by rw [hnorm]; exact lt_of_le_of_lt (sq_nonneg radiusMajorant) (houtsq 2))
    htriframe (hpairs 0 1) (hpairs 2 0) (hpairs 2 1)
  · simpa only [show H/2+H/2=H by ring] using hendFrame
  · simpa only [sub_self] using hstartFrame
  · exact hlower

/-- The frequent ear-free case needs only the actual six adjacencies;
their seven anchor paths are produced by FanArc from the original cover. -/
theorem SmallCore.TriangleCore.six_adjacent_owner_fan_impossible
    (K : SmallCore.TriangleCore D) (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) (start : Fin D.boundaryCount)
    (order : Fin 3 ≃ Fin 3)
    (hfirst : (K.edge (order 1)).guard=start)
    (hlast : (K.edge (order 0)).guard=D.cyclicIndex start 5)
    (thirdOffset : ℕ) (hthird0 : 6≤thirdOffset) (hthird1 : thirdOffset<11)
    (hthird : (K.edge (order 2)).guard=D.cyclicIndex start thirdOffset)
    (inner : Fin 3)
    (hlink : ∀ k<6, VoronoiAdjacent D.prepared.center (K.label inner)
      (D.cycle.owner (D.cyclicIndex start k))) : False :=
  K.six_owner_fan_impossible hρ hB start order hfirst hlast
    thirdOffset hthird0 hthird1 hthird inner
      (D.fan_anchor_three_rods start 6 (by norm_num) (K.label inner) hlink)

end
end DiskCovering.N14.Lower.Classification
