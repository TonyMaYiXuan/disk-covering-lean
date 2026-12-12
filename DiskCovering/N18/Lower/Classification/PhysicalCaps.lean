module

public import DiskCovering.N18.Lower.Classification.ShortRodWindows
public import DiskCovering.N18.Lower.Classification.StructureArithmetic
public import DiskCovering.N18.Lower.Classification.InnerDiskVertexChains

@[expose] public section

/-!
Physical bounds for the cap and fan parameters.  All paths below use the
actual Voronoi face points of the same prepared competitor.  In particular
a BB chord does not come with a separately assumed four-rod estimate, and a
pair of fan owners does not come with a separately assumed six-rod estimate.

The BB span calculation includes the complementary responsibility block.
The fan calculation includes the responsibility of every removed owner.
-/

namespace DiskCovering.N18.Lower.Classification
open Root (arcCapA fourRodCap sixRodCap thresholdU)
open Geometry.Basic (dot dot_le_length_mul length length_le_of_sq_le length_vsub_swap sqNorm vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi

noncomputable section

namespace StrictInput

variable {R : ℝ} (P : StrictInput R)

/-- An actual common BB face supplies the four physical rods, including
both complete extreme responsibility anchors. -/
theorem bb_face_four_rod_window (f : P.Face) (i j : Fin P.boundary.count)
    (hi : P.boundary.owner i ∈ f.val) (hj : P.boundary.owner j ∈ f.val)
    {u v : ℝ}
    (hu : VoronoiCell P.diagram.center (P.boundary.owner i) (boundaryPoint u))
    (hv : VoronoiCell P.diagram.center (P.boundary.owner j) (boundaryPoint v))
    (hgap : 0 ≤ v-u) (hbudget : v-u ≤ 8*(arcCapA : ℝ)) :
    v-u < (fourRodCap : ℝ) := by
  let p : Fin 5 → Point := ![boundaryPoint u,
    P.diagram.center (P.boundary.owner i),P.facePoint f,
    P.diagram.center (P.boundary.owner j),boundaryPoint v]
  apply four_rod_window p P.rho_nonneg P.below_threshold.le ?_ rfl rfl hgap hbudget
  intro k
  fin_cases k
  · exact length_le_of_sq_le P.rho_nonneg (cell_distance_le P.diagram.cover hu)
  · change length (vsub (P.diagram.center (P.boundary.owner i)) (P.facePoint f)) ≤ P.rho
    rw [length_vsub_swap]
    exact length_le_of_sq_le P.rho_nonneg (P.face_rods f hi)
  · exact length_le_of_sq_le P.rho_nonneg (P.face_rods f hj)
  · change length (vsub (P.diagram.center (P.boundary.owner j)) (boundaryPoint v)) ≤ P.rho
    rw [length_vsub_swap]
    exact length_le_of_sq_le P.rho_nonneg (cell_distance_le P.diagram.cover hv)

/-- Two actual faces with the same inner site supply the full six-rod
window; the two face witnesses retain their original labels. -/
theorem fan_faces_six_rod_window (f g : P.Face) (x : Fin P.diagram.m)
    (i j : Fin P.boundary.count)
    (hi : P.boundary.owner i ∈ f.val) (hxf : x ∈ f.val)
    (hj : P.boundary.owner j ∈ g.val) (hxg : x ∈ g.val)
    {u v : ℝ}
    (hu : VoronoiCell P.diagram.center (P.boundary.owner i) (boundaryPoint u))
    (hv : VoronoiCell P.diagram.center (P.boundary.owner j) (boundaryPoint v))
    (hgap : 0 ≤ v-u) (hbudget : v-u ≤ 7*(arcCapA : ℝ)) :
    v-u < (sixRodCap : ℝ) := by
  let p : Fin 7 → Point := ![boundaryPoint u,
    P.diagram.center (P.boundary.owner i),P.facePoint f,P.diagram.center x,
    P.facePoint g,P.diagram.center (P.boundary.owner j),boundaryPoint v]
  apply six_rod_window p P.rho_nonneg P.below_threshold.le ?_ rfl rfl hgap hbudget
  intro k
  fin_cases k
  · exact length_le_of_sq_le P.rho_nonneg (cell_distance_le P.diagram.cover hu)
  · change length (vsub (P.diagram.center (P.boundary.owner i)) (P.facePoint f)) ≤ P.rho
    rw [length_vsub_swap]
    exact length_le_of_sq_le P.rho_nonneg (P.face_rods f hi)
  · exact length_le_of_sq_le P.rho_nonneg (P.face_rods f hxf)
  · change length (vsub (P.diagram.center x) (P.facePoint g)) ≤ P.rho
    rw [length_vsub_swap]
    exact length_le_of_sq_le P.rho_nonneg (P.face_rods g hxg)
  · exact length_le_of_sq_le P.rho_nonneg (P.face_rods g hj)
  · change length (vsub (P.diagram.center (P.boundary.owner j)) (boundaryPoint v)) ≤ P.rho
    rw [length_vsub_swap]
    exact length_le_of_sq_le P.rho_nonneg (cell_distance_le P.diagram.cover hv)

/-- The responsibility of a finite set of actual owners, with no
identification of a repeated owner as an additional resource. -/
theorem selected_arc_upper (s : Finset (Fin P.boundary.count)) :
    (∑ i ∈ s, P.arc i) ≤ (s.card : ℝ)*(arcCapA : ℝ) := by
  calc
    _ ≤ ∑ _i ∈ s, (arcCapA : ℝ) :=
      Finset.sum_le_sum (fun i _ => (P.arc_lt_cap i).le)
    _ = _ := by simp

/-- A shorter BB path has `d+1` actual responsibility arcs.  If both it and
its complement used at most eight arcs, the *same* four rods would make
both shorter than C4, contradicting their sum one. -/
theorem bb_short_span_bound (f : P.Face) (i j : Fin P.boundary.count)
    (hi : P.boundary.owner i ∈ f.val) (hj : P.boundary.owner j ∈ f.val)
    (d : ℕ) (selected : Finset (Fin P.boundary.count))
    (hB : P.boundary.count ≤ 13) (hshort : 2*d ≤ P.boundary.count)
    (hcard : selected.card = d+1) {u v : ℝ}
    (hu : VoronoiCell P.diagram.center (P.boundary.owner i) (boundaryPoint u))
    (hv : VoronoiCell P.diagram.center (P.boundary.owner j) (boundaryPoint v))
    (hspan : v-u = ∑ t ∈ selected, P.arc t) :
    v-u < (fourRodCap : ℝ) ∧ d ≤ P.boundary.count-10 := by
  have hselected : d+1 ≤ P.boundary.count := by
    have h := Finset.card_le_card (Finset.subset_univ selected)
    simpa [hcard] using h
  have hd8 : d+1 ≤ 8 := by omega
  have hgap0 : 0 ≤ v-u := by
    rw [hspan]
    exact Finset.sum_nonneg (fun t _ => (P.arc_pos t).le)
  have hgap8 : v-u ≤ 8*(arcCapA : ℝ) := by
    have hup := P.selected_arc_upper selected
    rw [hcard,← hspan] at hup
    have hcast : ((d+1 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast hd8
    have hA : 0 ≤ (arcCapA : ℝ) := by norm_num [arcCapA]
    exact hup.trans (mul_le_mul_of_nonneg_right hcast hA)
  have hcap := P.bb_face_four_rod_window f i j hi hj hu hv hgap0 hgap8
  refine ⟨hcap,?_⟩
  have hrest := selected_owner_resource P.arc selected P.arc_sum
    (fun t => (P.arc_lt_cap t).le) hcard
  rw [← hspan] at hrest
  have hcomplement : 8 < P.boundary.count-(d+1) := by
    by_contra hn
    have hcount8 : P.boundary.count-(d+1) ≤ 8 := by omega
    have hcast8 : (P.boundary.count : ℝ)-((d+1 : ℕ) : ℝ) ≤ 8 := by
      have h := (show ((P.boundary.count-(d+1) : ℕ) : ℝ) ≤ 8 by exact_mod_cast hcount8)
      simpa only [Nat.cast_sub hselected] using h
    have hcomp8 : (u+1)-v ≤ 8*(arcCapA : ℝ) := by
      have hA : 0 ≤ (arcCapA : ℝ) := by norm_num [arcCapA]
      have hmul := mul_le_mul_of_nonneg_right hcast8 hA
      linarith
    have hu' : VoronoiCell P.diagram.center (P.boundary.owner i) (boundaryPoint (u+1)) := by
      simpa only [boundaryPoint_period_one] using hu
    have hcomp0 : 0 ≤ (u+1)-v := by
      have hc : (fourRodCap : ℝ) < 1 := by norm_num [fourRodCap]
      linarith
    have hother := P.bb_face_four_rod_window f j i hj hi hv hu' hcomp0 hcomp8
    have hc : 2*(fourRodCap : ℝ) < 1 := by norm_num [fourRodCap]
    linarith
  omega

theorem bb_removed_owner_bound (f : P.Face) (i j : Fin P.boundary.count)
    (hi : P.boundary.owner i ∈ f.val) (hj : P.boundary.owner j ∈ f.val)
    (d : ℕ) (selected : Finset (Fin P.boundary.count))
    (hB : P.boundary.count ≤ 13) (hshort : 2*d ≤ P.boundary.count)
    (hcard : selected.card = d+1) {u v : ℝ}
    (hu : VoronoiCell P.diagram.center (P.boundary.owner i) (boundaryPoint u))
    (hv : VoronoiCell P.diagram.center (P.boundary.owner j) (boundaryPoint v))
    (hspan : v-u = ∑ t ∈ selected, P.arc t) :
    d-1 ≤ P.boundary.count-11 := by
  have h := (P.bb_short_span_bound f i j hi hj d selected hB hshort hcard hu hv hspan).2
  omega

/-- Once the *whole* fan footprint is shorter than C6, the complement's
seven-responsibility budget bounds its original-ring step length. -/
theorem full_fan_span_bound (s : ℕ) (selected : Finset (Fin P.boundary.count))
    (hcard : selected.card = s+1)
    (hfootprint : (∑ t ∈ selected, P.arc t) < (sixRodCap : ℝ)) :
    s ≤ P.boundary.count-9 := by
  have hselected : s+1 ≤ P.boundary.count := by
    have h := Finset.card_le_card (Finset.subset_univ selected)
    simpa [hcard] using h
  have hrest := selected_owner_resource P.arc selected P.arc_sum
    (fun t => (P.arc_lt_cap t).le) hcard
  have hcount : 7 < P.boundary.count-(s+1) := by
    by_contra hn
    have hnat : P.boundary.count-(s+1) ≤ 7 := by omega
    have hcast : (P.boundary.count : ℝ)-((s+1 : ℕ) : ℝ) ≤ 7 := by
      have h := (show ((P.boundary.count-(s+1) : ℕ) : ℝ) ≤ 7 by exact_mod_cast hnat)
      simpa only [Nat.cast_sub hselected] using h
    have hA : 0 ≤ (arcCapA : ℝ) := by norm_num [arcCapA]
    have hmul := mul_le_mul_of_nonneg_right hcast hA
    have hconstant : (sixRodCap : ℝ)+7*(arcCapA : ℝ) < 1 := by
      norm_num [sixRodCap,arcCapA]
    linarith
  omega

end StrictInput

private theorem cos_abs_eq (t : ℝ) : Real.cos |t| = Real.cos t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Real.cos_neg]

/-- Every real center covering an anchor in a C4 block is strictly in the
positive half-plane through the block's middle direction.  This is the
geometric separation used to exclude the origin from a short BB bag. -/
theorem owner_positive_on_short_block {u v t r : ℝ} {c : Point}
    (hspan : v-u < (fourRodCap : ℝ)) (hut : u ≤ t) (htv : t ≤ v)
    (hr0 : 0 ≤ r) (hrU : r ≤ (thresholdU : ℝ))
    (hcover : sqDist (boundaryPoint t) c ≤ r^2) :
    0 < dot (boundaryPoint ((u+v)/2)) c := by
  let m := (u+v)/2
  let alpha := 2*Real.pi*(m-t)
  have hC4 : (fourRodCap : ℝ) < (1/3 : ℝ) := by norm_num [fourRodCap]
  have halpha : |alpha| < Real.pi/3 := by
    rw [abs_lt]
    dsimp [alpha,m]
    constructor <;> nlinarith [Real.pi_pos]
  have hcos : (1/2 : ℝ) < Real.cos alpha := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg alpha)
      (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) halpha
    simpa only [Real.cos_pi_div_three,cos_abs_eq] using h
  have hdot : (1/2 : ℝ) < dot (boundaryPoint m) (boundaryPoint t) := by
    rw [boundaryPoint_dot]
    exact hcos
  have hlen : length (boundaryPoint m) = 1 := by
    rw [length,boundaryPoint_sqNorm,Real.sqrt_one]
  have hdist : length (vsub (boundaryPoint t) c) ≤ r :=
    length_le_of_sq_le hr0 (by simpa [sqDist,sqNorm,vsub] using hcover)
  have hdiff := dot_le_length_mul (boundaryPoint m) (vsub (boundaryPoint t) c)
  rw [hlen,one_mul] at hdiff
  have hid : dot (boundaryPoint m) (vsub (boundaryPoint t) c) =
      dot (boundaryPoint m) (boundaryPoint t)-dot (boundaryPoint m) c := by
    dsimp [dot,vsub]
    ring
  rw [hid] at hdiff
  have hsmall : (thresholdU : ℝ) < 1/3 := by norm_num [thresholdU]
  change 0 < dot (boundaryPoint m) c
  linarith

end
end DiskCovering.N18.Lower.Classification
