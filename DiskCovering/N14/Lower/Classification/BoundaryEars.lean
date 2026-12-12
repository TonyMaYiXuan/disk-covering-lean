module

public import DiskCovering.N14.Lower.Classification.BoundaryChords
public import DiskCovering.N14.Lower.Classification.CoreFaces
public import DiskCovering.N14.Lower.Geometry.OriginCoreBarrier
public import DiskCovering.N14.Lower.Geometry.EmptyTriangleSupport

@[expose] public section

/-! A span-two B11 outer chord determines a genuine BBB ear face.  The
three owners lie in a strict halfplane avoiding zero.  The unique actual
inner face contains zero, and the local origin-core barrier makes the ear
triangle empty.  S5 is connected to the clipped diagram through the two
actual faces of the nonboundary chord. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.Basic (InTriangle length sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)
open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.Geometry.Radial.SmallCarrierRadial DiskCovering.N14.Lower.Geometry.StrictAffineSupport
noncomputable section

private theorem linear_positive_triangle {a b c p : Point} (A B : ℝ)
    (hp : InTriangle a b c p)
    (ha : 0<A*a.1+B*a.2) (hb : 0<A*b.1+B*b.2) (hc : 0<A*c.1+B*c.2) :
    0<A*p.1+B*p.2 := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  let m := min (A*a.1+B*a.2) (min (A*b.1+B*b.2) (A*c.1+B*c.2))
  have hm : 0<m := lt_min ha (lt_min hb hc)
  have hlo (i : Fin 3) : m≤A*(![a,b,c] i).1+B*(![a,b,c] i).2 := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have he : (∑ i : Fin 3, w i*(A*(![a,b,c] i).1+B*(![a,b,c] i).2))=
      A*p.1+B*p.2 := by
    calc
      _ = A*(∑ i : Fin 3, w i*(![a,b,c] i).1)+
          B*(∑ i : Fin 3, w i*(![a,b,c] i).2) := by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hx,hy]
  have hle : m≤A*p.1+B*p.2 := by
    calc
      m = ∑ i : Fin 3, w i*m := by rw [← Finset.sum_mul,hs,one_mul]
      _ ≤ ∑ i : Fin 3, w i*(A*(![a,b,c] i).1+B*(![a,b,c] i).2) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hlo i) (hw i))
      _ = _ := he
  exact hm.trans_le hle

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (InTriangle length sqNorm)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le unitBoundaryCells)
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

/-- At B11 all three inner labels constitute one actual face. Its same
convex hull contains zero, by the closed core carrier of the real cover. -/
theorem inner_face_eleven (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) :
    ∃ f : D.prepared.toPreparedCover.Face,
      D.IsInnerFace f ∧
      (∀ v, v∉D.prepared.toPreparedCover.boundaryOwners ↔ v∈f.val) ∧
      Hull D.prepared.center f.val (0,0) := by
  classical
  let I := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.prepared.center
  have hsplit := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_card_add_interior_card D.prepared.center
  have hbound := D.boundaryCount_eq_actual_owners
  change D.boundaryCount=(unitBoundaryCells D.prepared.center).card at hbound
  change (unitBoundaryCells D.prepared.center).card+I.card=D.prepared.m at hsplit
  have hbudget := D.prepared.within_budget
  have hthree := D.three_le_innerCount hρ
  have hsum := D.boundary_add_inner
  have hI : I.card=3 := by omega
  obtain ⟨f,hzero,hf⟩ := D.closed_core_carrier hρ (0,0)
    (by simpa [length,sqNorm] using coreRadius_pos.le)
  have hsub : f.val⊆I := fun v hv => DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (hf v hv)
  have heq : f.val=I := Finset.eq_of_subset_of_card_le hsub (by rw [hI,f.card])
  refine ⟨f,hf,?_,hull_of_mem_convexHull hzero⟩
  intro v
  rw [heq]
  exact DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.symm

def earLabel (start : Fin D.boundaryCount) (k : Fin 3) : Fin D.prepared.m :=
  D.cycle.owner (D.cyclicIndex start k.val)

def earFrame (start : Fin D.boundaryCount) (p : Point) : Point :=
  rotatePoint (-(D.cyclicTurn start 3/2))
    ((D.cyclicMap start).frame D.liftedTurn p)

theorem earFrame_sqDist (start : Fin D.boundaryCount) (p q : Point) :
    sqDist (D.earFrame start p) (D.earFrame start q)=sqDist p q := by
  unfold earFrame
  rw [DiskCovering.Geometry.Radial.BoundaryPhase.sqDist_rotatePoint,(D.cyclicMap start).frame_sqDist]

theorem earFrame_anchor (start : Fin D.boundaryCount) (k : ℕ) :
    D.earFrame start (boundaryPoint (D.cycle.turns (D.cyclicIndex start k).castSucc))=
      boundaryPoint (D.cyclicTurn start k-D.cyclicTurn start 3/2) := by
  unfold earFrame
  rw [D.cyclic_anchor,DiskCovering.Geometry.Radial.BoundaryPhase.rotate_to_origin]

private theorem ear_turn_bounds (hρ : ρ<radiusMajorant)
    (start : Fin D.boundaryCount) :
    D.cyclicTurn start 3<1/3 ∧
      ∀ k : Fin 3, 0≤D.cyclicTurn start k.val ∧
        D.cyclicTurn start k.val≤D.cyclicTurn start 3 := by
  have hb : 10≤D.boundaryCount := D.ten_le_boundaryCount hρ
  have hbound := D.cyclicTurn_bounds hρ start 3 (by omega)
  have hspan : D.cyclicTurn start 3<1/3 := by
    have hc := responsibilityCap_lt_one_ninth
    have hl := hbound.2.2.1
    norm_num at hl
    linarith
  have hg0 := D.cyclicTurn_gap start ⟨0,by omega⟩
  have hg1 := D.cyclicTurn_gap start ⟨1,by omega⟩
  have hg2 := D.cyclicTurn_gap start ⟨2,by omega⟩
  have hp0 := D.responsibility_pos (D.cyclicIndex start 0)
  have hp1 := D.responsibility_pos (D.cyclicIndex start 1)
  have hp2 := D.responsibility_pos (D.cyclicIndex start 2)
  change D.cyclicTurn start 1-D.cyclicTurn start 0=_ at hg0
  change D.cyclicTurn start 2-D.cyclicTurn start 1=_ at hg1
  change D.cyclicTurn start 3-D.cyclicTurn start 2=_ at hg2
  rw [D.cyclicTurn_zero] at hg0
  refine ⟨hspan,?_⟩
  intro k
  fin_cases k
  · simpa only [D.cyclicTurn_zero] using And.intro (le_refl (0 : ℝ)) hbound.1
  · change 0≤D.cyclicTurn start 1 ∧ D.cyclicTurn start 1≤D.cyclicTurn start 3
    constructor <;> linarith
  · change 0≤D.cyclicTurn start 2 ∧ D.cyclicTurn start 2≤D.cyclicTurn start 3
    constructor <;> linarith

/-- All three physical owners of the prospective ear lie in the same
strict halfplane. The full three-gap block is shorter than one third turn. -/
theorem ear_owner_positive (hρ : ρ<radiusMajorant)
    (start : Fin D.boundaryCount) (k : Fin 3) :
    0<(D.earFrame start (D.prepared.center (D.earLabel start k))).1 := by
  obtain ⟨hspan,hbounds⟩ := D.ear_turn_bounds hρ start
  obtain ⟨ht0,ht1⟩ := hbounds k
  let t := D.cyclicTurn start k.val
  let h := D.cyclicTurn start 3
  let angle := 2*Real.pi*(t-h/2)
  have hlo := mul_nonneg (by positivity : 0≤2*Real.pi) ht0
  have hhi := mul_nonneg (by positivity : 0≤2*Real.pi) (sub_nonneg.mpr ht1)
  have hpi := mul_lt_mul_of_pos_left hspan Real.pi_pos
  have habs : |angle|≤Real.pi/3 := by
    apply abs_le.mpr
    dsimp [angle,t,h] at *
    constructor <;> linarith
  have hcos : (1/2 : ℝ)≤Real.cos angle := by
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg angle)
      (by linarith [Real.pi_pos] : Real.pi/3≤Real.pi) habs
    simpa only [Real.cos_pi_div_three,Real.cos_abs] using hh
  let q := boundaryPoint (t-h/2)
  let o := D.earFrame start (D.prepared.center (D.earLabel start k))
  have hq : (1/2 : ℝ)≤q.1 := hcos
  have hr := cell_distance_le D.prepared.cover
    (D.cycle.arc_endpoints (D.cyclicIndex start k.val)).1
  have hd := D.earFrame_sqDist start
    (boundaryPoint (D.cycle.turns (D.cyclicIndex start k.val).castSucc))
    (D.prepared.center (D.earLabel start k))
  rw [D.earFrame_anchor] at hd
  have hnear : sqDist q o≤ρ^2 := hd.le.trans hr
  have hr0 := D.prepared.cover.1
  have hr1 : ρ<1/3 := hρ.trans radiusMajorant_lt_one_third
  change 0<o.1
  by_contra! ho
  have hdelta : 1/2≤q.1-o.1 := by linarith
  have hprod := mul_nonneg (by linarith : 0≤q.1-o.1-1/2)
    (by linarith : 0≤q.1-o.1+1/2)
  have hrprod := mul_nonneg hr0 (by linarith : 0≤1/3-ρ)
  change (q.1-o.1)^2+(q.2-o.2)^2≤ρ^2 at hnear
  nlinarith [sq_nonneg (q.2-o.2)]

theorem ear_avoids_origin (hρ : ρ<radiusMajorant) (start : Fin D.boundaryCount) :
    ¬InTriangle (D.prepared.center (D.earLabel start 0))
      (D.prepared.center (D.earLabel start 2))
      (D.prepared.center (D.earLabel start 1)) (0,0) := by
  let α := 2*Real.pi*(-(D.cyclicTurn start 3/2))
  let β := 2*Real.pi*(-D.liftedTurn start.val)
  let A := Real.cos α*Real.cos β-Real.sin α*Real.sin β
  let B := -Real.cos α*Real.sin β-Real.sin α*Real.cos β
  have hform (p : Point) : (D.earFrame start p).1=A*p.1+B*p.2 := by
    dsimp [earFrame,cyclicMap,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.frame,rotatePoint,α,β,A,B]
    ring
  intro hp
  have hpos := linear_positive_triangle A B hp
    (by rw [← hform]; exact D.ear_owner_positive hρ start 0)
    (by rw [← hform]; exact D.ear_owner_positive hρ start 2)
    (by rw [← hform]; exact D.ear_owner_positive hρ start 1)
  simp at hpos

theorem ear_pair_not_switch (hB : D.boundaryCount=11)
    (start k : Fin D.boundaryCount) :
    ¬((D.earLabel start 0=D.cycle.owner k ∧
        D.earLabel start 2=D.cycle.owner (D.cycle.next k)) ∨
      (D.earLabel start 2=D.cycle.owner k ∧
        D.earLabel start 0=D.cycle.owner (D.cycle.next k))) := by
  intro h
  have hs := start.isLt
  have hk := k.isLt
  rcases h with h | h
  all_goals
    have h0 := congrArg Fin.val (D.cycle.owner_injective h.1)
    have h1 := congrArg Fin.val (D.cycle.owner_injective h.2)
    change _=_ at h0 h1
    simp only [cyclicIndex,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] at h0 h1
    simp only [hB] at h0 h1 hs hk
    omega

private theorem adjacent_outer_next (hρ : ρ<radiusMajorant)
    (k : Fin D.boundaryCount) :
    VoronoiAdjacent D.prepared.center (D.cycle.owner k)
      (D.cycle.owner (D.cycle.next k)) := by
  have hc : 2≤D.boundaryCount := by have := D.ten_le_boundaryCount hρ; omega
  exact ⟨D.cycle.neighbor_labels_ne hc k,D.cycle.switch k,D.cycle.switch_cells k⟩

/-- A real span-two chord gives its actual three-owner ear face, with the
same clipped Voronoi witness. The boundary pairing is proved impossible
before invoking the empty-triangle-to-two-actual-faces theorem. -/
theorem ear_of_span_two (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (start : Fin D.boundaryCount)
    (hchord : VoronoiAdjacent D.prepared.center
      (D.earLabel start 0) (D.earLabel start 2)) :
    ∃ f : D.prepared.toPreparedCover.Face,
      f.val={D.earLabel start 0,D.earLabel start 1,D.earLabel start 2} := by
  have h01 : VoronoiAdjacent D.prepared.center
      (D.earLabel start 0) (D.earLabel start 1) := by
    have h := D.adjacent_outer_next hρ (D.cyclicIndex start 0)
    change VoronoiAdjacent D.prepared.center (D.cycle.owner (D.cyclicIndex start 0))
      (D.cycle.owner (D.cyclicIndex start 1))
    rw [D.cyclicIndex_next start 0]
    exact h
  have h12 : VoronoiAdjacent D.prepared.center
      (D.earLabel start 1) (D.earLabel start 2) := by
    have h := D.adjacent_outer_next hρ (D.cyclicIndex start 1)
    change VoronoiAdjacent D.prepared.center (D.cycle.owner (D.cyclicIndex start 1))
      (D.cycle.owner (D.cyclicIndex start 2))
    rw [D.cyclicIndex_next start 1]
    exact h
  have h21 : VoronoiAdjacent D.prepared.center
      (D.earLabel start 2) (D.earLabel start 1) := by
    obtain ⟨p,hp1,hp2⟩ := h12.2
    exact ⟨h12.1.symm,p,hp2,hp1⟩
  have hboundary : ∀ p, sqNorm p=1 →
      ¬(VoronoiCell D.prepared.center (D.earLabel start 0) p ∧
        VoronoiCell D.prepared.center (D.earLabel start 2) p) := by
    intro p hp hcells
    obtain ⟨k,_,hk⟩ := D.boundary_pair_is_switch hρ hchord.1 p hp hcells.1 hcells.2
    exact D.ear_pair_not_switch hB start k hk
  obtain ⟨core,hcore,hfull,hzero⟩ := D.inner_face_eleven hρ hB
  have houter (k : Fin 3) : D.earLabel start k∈D.prepared.toPreparedCover.boundaryOwners :=
    D.cycle.owner_boundary _
  have hempty := DiskCovering.N14.Lower.Geometry.OriginCoreBarrier.empty_outer_triangle D.prepared.toPreparedCover core
    hcore (fun v hv => (hfull v).mp hv) hzero (houter 0) (houter 2) (houter 1)
    hchord h01 h21 (D.ear_avoids_origin hρ start)
  obtain ⟨f,hf⟩ := DiskCovering.N14.Lower.Geometry.EmptyTriangleSupport.actual_empty_triangle_of_no_boundary_pair
    D.prepared.toPreparedCover hchord h01 h21 hboundary hempty
  exact ⟨f,by simpa only [Finset.insert_comm,Finset.pair_comm] using hf⟩

theorem ear_of_next_next (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (start : Fin D.boundaryCount)
    (hchord : VoronoiAdjacent D.prepared.center (D.cycle.owner start)
      (D.cycle.owner (D.cycle.next (D.cycle.next start)))) :
    ∃ f : D.prepared.toPreparedCover.Face,
      f.val={D.cycle.owner start,D.cycle.owner (D.cycle.next start),
        D.cycle.owner (D.cycle.next (D.cycle.next start))} := by
  have h0 := D.cyclicIndex_zero start
  have h1 : D.cyclicIndex start 1=D.cycle.next start := by
    simpa only [D.cyclicIndex_zero] using D.cyclicIndex_next start 0
  have h2 : D.cyclicIndex start 2=D.cycle.next (D.cycle.next start) := by
    simpa only [h1] using D.cyclicIndex_next start 1
  have hc : VoronoiAdjacent D.prepared.center (D.earLabel start 0) (D.earLabel start 2) := by
    change VoronoiAdjacent D.prepared.center (D.cycle.owner (D.cyclicIndex start 0))
      (D.cycle.owner (D.cyclicIndex start 2))
    rw [h0,h2]
    exact hchord
  obtain ⟨f,hf⟩ := D.ear_of_span_two hρ hB start hc
  change f.val={D.cycle.owner (D.cyclicIndex start 0),D.cycle.owner (D.cyclicIndex start 1),
    D.cycle.owner (D.cyclicIndex start 2)} at hf
  exact ⟨f,by simpa only [h0,h1,h2] using hf⟩

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
