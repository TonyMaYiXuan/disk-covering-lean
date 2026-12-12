module

public import DiskCovering.N29.Lower.B18.Support
public import DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry
meta import DiskCovering.N29.Lower.B18.Support

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
open K9.Classification.Eighteen.Chord (Lifts NineGeometry NineLabels four_five_impossible lift_angle slot span span_nine step_limit)
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (edge_length mem_neighbors neighbors not_self shell shell_lower)
open Geometry.Basic (length)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

/-- A true shell chord has two actual endpoints of radius ≥1−3r, and
length ≤2r from the same selected edge incidence. -/
theorem chord_angle {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (L : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) {i j : Fin n}
    (hi : i∈shell Q (positiveOwners d) D.labels.1) (hj : j∈shell Q (positiveOwners d) D.labels.1)
    (edge : j∈neighbors D.labels.1 i) :
    Geometry.Basic.VectorAngle.angle (d i) (d j)≤2*(chordHalf:ℝ) := by
  let s := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength (d i) (d j)/2
  have hr := cover_radius_pos L.covering
  have small : r<2/9 := hu.trans_lt (by norm_num [Root.cap])
  have sq : (q:ℝ)*r<1 := (lt_div_iff₀ hr).mp (scaled_target hr hu)
  have hs : s≤r := by
    have h := edge_length D L.covering edge
    dsimp [s,Energy.SupportCapacity.SupportCapacityGeometry.edgeLength]; linarith
  have hl (k) (hk : k∈shell Q (positiveOwners d) D.labels.1) := shell_lower D L.covering W hk
  have pay (k) (hk : k∈shell Q (positiveOwners d) D.labels.1) :
      Real.arcsin (s/length (d k))≤(chordHalf:ℝ) := by
    apply Exact.Interval.InverseTrigUpper.asin_sound fixed_angles.2.1
    push_cast
    have bound := hl k hk
    apply (div_le_div_iff₀ (by linarith : 0<length (d k)) (by norm_num [q])).mpr
    nlinarith only [sq,bound,mul_le_mul_of_nonneg_right hs (show 0≤(q:ℝ)-3 by norm_num [q])]
  have h := Energy.SupportCapacity.SupportCapacityGeometry.angle_le_arcsin_endpoints
    (by linarith [hl i hi] : 0<length (d i)) (by linarith [hl j hj] : 0<length (d j))
    (show s≤length (d i) by linarith [hl i hi]) (show s≤length (d j) by linarith [hl j hj])
  change Geometry.Basic.VectorAngle.angle _ _≤Real.arcsin (s/_)+Real.arcsin (s/_) at h
  linarith only [h,pay i hi,pay j hj]

theorem repeated_six {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {S : Finset (Fin n)} {v o : Fin m→Fin n} {a : Lifts m}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels S (positiveOwners d) D.labels.1 v o) (H : NineGeometry d v a)
    (hpos : ∀ j,0<length (d (v j))) (i : Fin m) {u w : Fin 6}
    (lt : u<w) (same : o (slot i w.val)=o (slot i u.val)) :
    span a i 6 ≤ 122/100+4*(82/100) := by
  let k := w.val-u.val
  let m := 5-w.val
  have hδ : u.val+k=w.val := by dsimp [k]; omega
  have hk : k≤5 := by dsimp [k]; omega
  have hrest : u.val+(k+1+m)=6 := by dsimp [k,m]; omega
  have hcount : (u.val:ℝ)+(m:ℝ)≤4 := by exact_mod_cast (show u.val+m≤4 by dsimp [m]; omega)
  obtain ⟨hm,hupp⟩ := same_support_span (D:=D) L W hu P H hpos (slot i u.val) k hk
    (by simpa only [slot_add,hδ] using same)
  have top := step_limit (D:=D) L W hu P H hpos
  have h₁ := span_abs a top i u.val
  have h₃ := span_abs a top (slot (slot i u.val) (k+1)) m
  rw [← hrest,span_add,span_add]
  linarith only [hm,hupp,h₁,h₃,hcount,le_abs_self (span a i u.val),
    le_abs_self (span a (slot i u.val) (k+1)),le_abs_self (span a (slot (slot i u.val) (k+1)) m)]

/-- Three-side/six-side physical diagonal exclusion. The case of a repeated
long-side owner is decided by its actual common 2r disk. Otherwise the 69-node
price charges six different radii against all eighteen real target footprints. -/
theorem three_six_impossible {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card≤18)
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (H : NineGeometry d v a) (i : Fin 9) : v (slot i 3)∉neighbors D.labels.1 (v i) := by
  intro edge
  have mem (j : Fin 9) : v j ∈ shell Q (positiveOwners d) D.labels.1 :=
    P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ j)
  have small : r<2/9 := hu.trans_lt (by norm_num [Root.cap])
  have pos (j : Fin 9) : 0<length (d (v j)) := by linarith [shell_lower D L.covering W (mem j)]
  have hθ := chord_angle L W hu (mem i) (mem (slot i 3)) edge
  have short := unwrap (u:=span a i 3) (b:=2*(chordHalf:ℝ)) (by
    have h := span_abs a (step_limit (D:=D) L W hu P H pos) i 3
    norm_num [chordHalf] at h ⊢; linarith [Real.pi_gt_d4])
    (Geometry.Basic.VectorAngle.angle_mem_Icc _ _) hθ (cos_span H pos i 3)
  let start := slot i 3
  have full : span a i 3+span a start 6=2*Real.pi := by
    rw [← span_add,span_nine,H.1]
  let tag (j : Fin 6) : ↥(positiveOwners d) := ⟨o (slot start j.val),P.2.2.1 _⟩
  by_cases inj : Function.Injective tag
  · let δ := fun j : Fin 6 => (a (slot start j.val)).val
    have h := six_face_angles D L W hu hb tag inj δ (fun j => by
      apply (le_abs_self _).trans
      rw [lift_angle H pos]
      exact face_step D L W hu (P.2.2.1 _) (P.2.2.2 _))
    have e : ∑ j,δ j=span a start 6 := by
      rw [span,← Fin.sum_univ_eq_sum_range]
    rw [e] at h
    linarith only [short,full,h,le_abs_self (span a i 3)]
  · have coll : ∃ j k : Fin 6,tag j=tag k ∧ j≠k := by
      by_contra! h
      exact inj (fun {j k} he => h j k he)
    obtain ⟨j,k,he,hne⟩ := coll
    have hh : span a start 6≤122/100+4*(82/100) := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact repeated_six (D:=D) L W hu P H pos start h (congrArg Subtype.val he.symm)
      · exact repeated_six (D:=D) L W hu P H pos start h (congrArg Subtype.val he)
    norm_num [chordHalf] at short
    linarith only [short,full,hh,le_abs_self (span a i 3),Real.pi_gt_d4]

/-- Exhaustion of the original nine-cycle chord endpoint pairs, including
all rotations and reversals. An interior chord skips exactly one vertex. -/
theorem shell_edge_span {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card≤18)
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (H : NineGeometry d v a) {i j : Fin 9} (edge : v j∈neighbors D.labels.1 (v i)) :
    j=slot i 1 ∨ i=slot j 1 ∨ j=slot i 2 ∨ i=slot j 2 := by
  have rev : v i∈neighbors D.labels.1 (v j) := mem_neighbors.mpr
    (by simpa [Finset.pair_comm] using mem_neighbors.mp edge)
  have domain : ∀ x y : Fin 9,x=y ∨ (y=slot x 1 ∨ x=slot y 1 ∨ y=slot x 2 ∨ x=slot y 2) ∨
      y=slot x 3 ∨ x=slot y 3 ∨ y=slot x 4 ∨ x=slot y 4 := by native_decide
  rcases domain i j with h | h | h | h | h | h
  · exact (not_self D.labels.1 (v i) (by simpa only [← h] using edge)).elim
  · exact h
  · exact (three_six_impossible D L W hu hb P H i (h ▸ edge)).elim
  · exact (three_six_impossible D L W hu hb P H j (h ▸ rev)).elim
  · exact (four_five_impossible D L W hu P H i (h ▸ edge)).elim
  · exact (four_five_impossible D L W hu P H j (h ▸ rev)).elim

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord
