module

public import DiskCovering.N18.Lower.Classification.PhysicalCaps
public import DiskCovering.N18.Lower.Classification.PhysicalOwnerTurns
public import DiskCovering.Geometry.Circle.CircleArcConvexity

@[expose] public section

/-!
The complete fan footprint, including all removed-owner responsibilities.

Consecutive retained anchor intervals have length at most one half-turn.
Short-arc convexity fills each such interval in the same disk of radius
3*rho about the same actual inner site.  If their total span reached one
half-turn, that disk would contain an antipodal pair.  Hence the complete
unwrapped span is on the short chord branch, and its two endpoint rods give
the strict C6 bound.  No prior cap/fan size truncation is used here.
-/

namespace DiskCovering.N18.Lower.Classification
open Root (arcCapA sine_sixRodCap_gt sixRodCap thresholdU thresholdU_pos)
open Geometry.Circle (CircularCap)
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open Geometry.UnitDiskVoronoi
noncomputable section

theorem short_turn_interval_mem_disk {u v t r : ℝ} {c : Point}
    (hr : r^2<1) (hut : u≤t) (htv : t≤v) (hspan : v-u≤1/2)
    (hu : sqDist (boundaryPoint u) c≤r^2)
    (hv : sqDist (boundaryPoint v) c≤r^2) :
    sqDist (boundaryPoint t) c≤r^2 := by
  exact Geometry.Circle.CircularCap.distance_le (boundaryPoint_sqNorm u) (boundaryPoint_sqNorm v)
    hr hu hv (boundaryPoint_short_arc_cap hut htv hspan)

/-- A sequence of short closed subarcs fills its entire unwrapped interval.
Repeated anchors, caused by adjacent owners, are permitted. -/
theorem anchor_path_interval_mem_disk {n : Nat} (turn : Fin (n+1) → ℝ)
    {c : Point} {r : ℝ} (hr : r^2<1)
    (hsteps : ∀ i : Fin n,
      0≤turn i.succ-turn i.castSucc ∧ turn i.succ-turn i.castSucc≤1/2)
    (hpoints : ∀ i, sqDist (boundaryPoint (turn i)) c≤r^2) :
    ∀ t, turn 0≤t → t≤turn (Fin.last n) → sqDist (boundaryPoint t) c≤r^2 := by
  induction n with
  | zero =>
      intro t hut htv
      have heq : t=turn 0 := by simpa using le_antisymm htv hut
      simpa only [heq] using hpoints 0
  | succ n ih =>
      intro t hut htv
      by_cases ht : t≤turn 1
      · exact short_turn_interval_mem_disk hr hut ht (hsteps 0).2 (hpoints 0) (hpoints 1)
      · apply ih (fun i => turn i.succ)
          (fun i => by simpa using hsteps i.succ) (fun i => hpoints i.succ)
          t (le_of_lt (lt_of_not_ge ht))
        exact htv

theorem interval_disk_span_lt_half {u v r : ℝ} {c : Point}
    (hr : r^2<1)
    (hinterval : ∀ t, u≤t → t≤v → sqDist (boundaryPoint t) c≤r^2) : v-u<1/2 := by
  by_contra hn
  have hspan : 1/2≤v-u := le_of_not_gt hn
  have hfirst := hinterval u le_rfl (by linarith)
  have hopposite := hinterval (u+1/2) (by linarith) (by linarith)
  have hchord := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hfirst hopposite
  have hid : sqDist (boundaryPoint u) (boundaryPoint (u+1/2))=4 := by
    rw [boundaryPoint_chord_sq,
      show Real.pi*(u-(u+1/2))=-(Real.pi/2) by ring,
      Real.sin_neg,Real.sin_pi_div_two]
    norm_num
  rw [hid] at hchord
  nlinarith

/-- A complete interval in the actual 3*rho disk obeys the strict C6
window.  The common center is not replaced by a separately fitted center.
-/
theorem full_interval_six_rod_cap {u v r : ℝ} {c : Point}
    (hr0 : 0≤r) (hrU : r≤(thresholdU : ℝ)) (huv : u≤v)
    (hinterval : ∀ t, u≤t → t≤v → sqDist (boundaryPoint t) c≤(3*r)^2) :
    v-u<(sixRodCap : ℝ) := by
  have hU : (0 : ℝ)<(thresholdU : ℝ) := thresholdU_pos
  have hsmall : (3*r)^2<1 := by
    have hconst : 3*(thresholdU : ℝ)<1 := by norm_num [thresholdU]
    nlinarith
  have hhalf := interval_disk_span_lt_half hsmall hinterval
  have hc0 : (0 : ℝ)<(sixRodCap : ℝ) := by norm_num [sixRodCap]
  have hc1 : (sixRodCap : ℝ)<1/2 := by norm_num [sixRodCap]
  have hgap0 : 0≤v-u := sub_nonneg.mpr huv
  have hgaplong : v-u<1-(sixRodCap : ℝ) := by linarith
  apply turn_lt_cap_of_sine hgap0 hgaplong hc0 hc1 ?_ sine_sixRodCap_gt
  let points : Fin 3 → Point := ![boundaryPoint u,c,boundaryPoint v]
  have hrods : ∀ i : Fin 2,
      length (vsub (points i.castSucc) (points i.succ))≤3*r := by
    intro i
    fin_cases i
    · exact length_le_of_sq_le (by positivity) (hinterval u le_rfl huv)
    · change length (vsub c (boundaryPoint v))≤3*r
      rw [length_vsub_swap]
      exact length_le_of_sq_le (by positivity) (hinterval v huv le_rfl)
  have hs := rod_chain_sine_le points (show 0≤3*r by positivity) hrods rfl rfl
    hgap0 (by linarith)
  norm_num at hs
  linarith

/-- The path formulation consumed after attaching the actual caps to a
fan.  Every cap gap and every retained owner's whole responsibility arc is
one of the short steps, so omitted owner arcs cannot be lost. -/
theorem full_anchor_path_six_rod_cap {n : Nat} (turn : Fin (n+1) → ℝ)
    {c : Point} {r : ℝ} (hr0 : 0≤r) (hrU : r≤(thresholdU : ℝ))
    (hsteps : ∀ i : Fin n,
      0≤turn i.succ-turn i.castSucc ∧ turn i.succ-turn i.castSucc≤1/2)
    (hpoints : ∀ i, sqDist (boundaryPoint (turn i)) c≤(3*r)^2)
    (hends : turn 0≤turn (Fin.last n)) :
    turn (Fin.last n)-turn 0<(sixRodCap : ℝ) := by
  have hsmall : (3*r)^2<1 := by
    have hconst : 3*(thresholdU : ℝ)<1 := by norm_num [thresholdU]
    nlinarith [thresholdU_pos]
  apply full_interval_six_rod_cap hr0 hrU hends
  exact anchor_path_interval_mem_disk turn hsmall hsteps hpoints

namespace StrictInput

variable {R : ℝ} (P : StrictInput R)

/-- Both anchors of every owner on a BBI face lie in the same physical
three-rod disk about that face's inner vertex. -/
theorem owner_face_anchor_three_rods (f : P.Face) (x : Fin P.diagram.m)
    (i : Fin P.boundary.count) (hx : x∈f.val) (hi : P.boundary.owner i∈f.val)
    {t : ℝ}
    (ht : VoronoiCell P.diagram.center (P.boundary.owner i) (boundaryPoint t)) :
    sqDist (boundaryPoint t) (P.diagram.center x)≤(3*P.rho)^2 := by
  let points : Fin 4 → Point := ![boundaryPoint t,
    P.diagram.center (P.boundary.owner i),P.facePoint f,P.diagram.center x]
  have hrods : ∀ j : Fin 3,
      length (vsub (points j.castSucc) (points j.succ))≤P.rho := by
    intro j
    fin_cases j
    · exact length_le_of_sq_le P.rho_nonneg (cell_distance_le P.diagram.cover ht)
    · change length (vsub (P.diagram.center (P.boundary.owner i)) (P.facePoint f))≤P.rho
      rw [length_vsub_swap]
      exact length_le_of_sq_le P.rho_nonneg (P.face_rods f hi)
    · exact length_le_of_sq_le P.rho_nonneg (P.face_rods f hx)
  have hl := rod_chain_length_le points P.rho_nonneg hrods
  have hs := length_sq (vsub (boundaryPoint t) (P.diagram.center x))
  have hnonneg := length_nonneg (vsub (boundaryPoint t) (P.diagram.center x))
  change length (vsub (boundaryPoint t) (P.diagram.center x))≤(3 : ℝ)*P.rho at hl
  change length (vsub (boundaryPoint t) (P.diagram.center x))^2=
    sqDist (boundaryPoint t) (P.diagram.center x) at hs
  nlinarith [P.rho_nonneg]

theorem ownerTurn_mono : Monotone P.ownerTurn := by
  intro z w hzw
  let d := (w-z).toNat
  have hd : (d : ℤ)=w-z := Int.toNat_of_nonneg (sub_nonneg.mpr hzw)
  have hw : z+(d : ℤ)=w := by omega
  have h := (P.ownerTurn_span_bounds z d).1
  rw [hw] at h
  linarith

private theorem ownerTurn_short_step {z w : ℤ} (hzw : z≤w) (hstep : w-z≤3) :
    P.ownerTurn (w+1)-P.ownerTurn z≤1/2 := by
  let d := (w-z+1).toNat
  have hd : (d : ℤ)=w-z+1 := Int.toNat_of_nonneg (by omega)
  have hd4 : d≤4 := by omega
  have hw : z+(d : ℤ)=w+1 := by omega
  have h := (P.ownerTurn_span_bounds z d).2
  rw [hw] at h
  have hcast : (d : ℝ)≤4 := by exact_mod_cast hd4
  have hA : 0≤(arcCapA : ℝ) := by norm_num [arcCapA]
  have hconst : 4*(arcCapA : ℝ)<1/2 := by norm_num [arcCapA]
  have hmul := mul_le_mul_of_nonneg_right hcast hA
  linarith

/-- Whole short owner blocks overlap in the responsibility arc of their
common retained endpoint. Their union therefore contains the complete
unwrapped fan footprint, including every removed owner's arc. -/
theorem owner_run_interval {n : Nat} (position : Fin (n+1) → ℤ)
    {c : Point}
    (hstep : ∀ j : Fin n,
      0≤position j.succ-position j.castSucc ∧
      position j.succ-position j.castSucc≤3)
    (hstart : ∀ j, sqDist (boundaryPoint (P.ownerTurn (position j))) c≤(3*P.rho)^2)
    (hend : ∀ j, sqDist (boundaryPoint (P.ownerTurn (position j+1))) c≤(3*P.rho)^2) :
    ∀ t, P.ownerTurn (position 0)≤t →
      t≤P.ownerTurn (position (Fin.last n)+1) → sqDist (boundaryPoint t) c≤(3*P.rho)^2 := by
  have hsmall : (3*P.rho)^2<1 := by
    have hU : 3*(thresholdU : ℝ)<1 := by norm_num [thresholdU]
    have hrU := P.below_threshold.le
    nlinarith [P.rho_nonneg]
  induction n with
  | zero =>
      intro t ht0 ht1
      exact short_turn_interval_mem_disk hsmall ht0 ht1
        (P.ownerTurn_short_step (z:=position 0) (w:=position 0) le_rfl (by omega))
        (hstart 0) (hend 0)
  | succ n ih =>
      intro t ht0 ht1
      have hzero := hstep (0 : Fin (n+1))
      have h0 : (0 : Fin (n+1)).castSucc = (0 : Fin (n+2)) := Fin.ext rfl
      have h1 : (0 : Fin (n+1)).succ = (1 : Fin (n+2)) := Fin.ext rfl
      rw [h0,h1] at hzero
      by_cases ht : t≤P.ownerTurn (position 1+1)
      · apply short_turn_interval_mem_disk hsmall ht0 ht
          (P.ownerTurn_short_step (by linarith [hzero.1]) hzero.2)
          (hstart 0) (hend 1)
      · have ht' : P.ownerTurn (position 1)≤t :=
          (P.ownerTurn_mono (by omega)).trans (le_of_lt (lt_of_not_ge ht))
        exact ih (fun j => position j.succ)
          (fun j => by simpa using hstep j.succ)
          (fun j => hstart j.succ) (fun j => hend j.succ) t ht' ht1

/-- A physical fan is bounded before any finite fan generator is used.
`position` lists its retained owners in the original forward orientation;
the same theorem applies to a reflected fan after reversing that list. -/
theorem owner_run_weight_bound {n : Nat} (position : Fin (n+1) → ℤ)
    (s : Nat) (hs : position (Fin.last n)=position 0+(s : ℤ))
    (htotal : s≤P.boundary.count) {c : Point}
    (hstep : ∀ j : Fin n,
      0≤position j.succ-position j.castSucc ∧
      position j.succ-position j.castSucc≤3)
    (hstart : ∀ j, sqDist (boundaryPoint (P.ownerTurn (position j))) c≤(3*P.rho)^2)
    (hend : ∀ j, sqDist (boundaryPoint (P.ownerTurn (position j+1))) c≤(3*P.rho)^2) :
    s≤P.boundary.count-9 := by
  have hinter := P.owner_run_interval position hstep hstart hend
  have hu : P.ownerTurn (position 0)≤P.ownerTurn (position (Fin.last n)+1) := by
    apply P.ownerTurn_mono
    rw [hs]
    omega
  have hfoot := full_interval_six_rod_cap P.rho_nonneg P.below_threshold.le hu hinter
  have hslt : s<P.boundary.count := by
    by_contra hn
    have hseq : s=P.boundary.count := by omega
    have hl : 1≤P.ownerTurn (position (Fin.last n)+1)-P.ownerTurn (position 0) := by
      have hmono := P.ownerTurn_mono
        (show position 0+(P.boundary.count : ℤ)≤position (Fin.last n)+1 by rw [hs,hseq]; omega)
      rw [P.ownerTurn_period] at hmono
      linarith
    have hc : (sixRodCap : ℝ)<1 := by norm_num [sixRodCap]
    linarith
  have hspan : P.ownerTurn (position (Fin.last n)+1)-P.ownerTurn (position 0)=
      ∑ b∈P.ownerBlockSet (position 0) (s+1),P.arc b := by
    have hp := P.ownerTurn_span_sum_set (position 0) (s+1) (by omega)
    have he : position (Fin.last n)+1=position 0+((s+1 : Nat) : ℤ) := by rw [hs]; push_cast; ring
    simpa only [he] using hp
  apply P.full_fan_span_bound s (P.ownerBlockSet (position 0) (s+1))
    (P.ownerBlockSet_card (position 0) (s+1) (by omega))
  rwa [← hspan]

end StrictInput
end
end DiskCovering.N18.Lower.Classification
