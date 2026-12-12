module

public import DiskCovering.N16.Lower.Classification.Input
public import DiskCovering.N16.Lower.Classification.TwoCoreAnchorCap
public import DiskCovering.N16.Lower.Classification.RodPath
public import DiskCovering.N16.Lower.Classification.CyclicAngleReindex
public import DiskCovering.N16.Lower.Classification.FanAngleLift
public import DiskCovering.N16.Lower.Classification.BoundaryOwnerRotation

@[expose] public section

/-! The actual owners of a short anchor arc occupy one open half-plane;
closed three/four-owner chains there have zero signed angular sum. -/

namespace DiskCovering.N16.Lower.Classification
open Root (exactRoot)
open Geometry.Basic (dot dot_le_length_mul length length_nonneg length_sq sqNorm vsub)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

/-- A radius rod from an anchor in a `C₄`-wide arc puts its owner in the
open half-plane pointing toward that arc's middle. -/
theorem point_in_short_arc_halfplane (ρ t mid : ℝ) (x : Point)
    (hr : ρ ≤ 37/120) (ht : |t-mid| ≤ 21143/200000)
    (hrod : length (vsub (boundaryPoint t) x) ≤ ρ) :
    0 < dot x (boundaryPoint mid) := by
  have hθ : |2*Real.pi*(t-mid)| < Real.pi/3 := by
    have hp : 0 ≤ 2*Real.pi := by positivity
    have hm := mul_le_mul_of_nonneg_left ht hp
    rw [abs_mul, abs_of_nonneg hp]
    nlinarith [Real.pi_pos]
  have hcos : (1/2 : ℝ) < Real.cos (2*Real.pi*(t-mid)) := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
      (abs_nonneg (2*Real.pi*(t-mid))) (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos]) hθ
    rw [Real.cos_abs,Real.cos_pi_div_three] at hc
    exact hc
  have hdot : (1/2 : ℝ) < dot (boundaryPoint t) (boundaryPoint mid) := by
    rw [boundaryPoint_dot]
    exact hcos
  have hunit : length (boundaryPoint mid) = 1 := by
    have hsq : length (boundaryPoint mid)^2 = 1 := by
      rw [length_sq,boundaryPoint_sqNorm]
    have hn := length_nonneg (boundaryPoint mid)
    nlinarith
  have hcs := dot_le_length_mul (vsub (boundaryPoint t) x) (boundaryPoint mid)
  rw [hunit, mul_one] at hcs
  have hlinear : dot (vsub (boundaryPoint t) x) (boundaryPoint mid) =
      dot (boundaryPoint t) (boundaryPoint mid) - dot x (boundaryPoint mid) := by
    dsimp [dot,vsub]
    ring
  rw [hlinear] at hcs
  nlinarith

/-- The rod and radius in this half-plane statement are from the actual
owner and the actual left boundary anchor of the input. -/
theorem twoCore_short_arc_owner_halfplane (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (mid : ℝ)
    (ht : |twoCoreAnchorTurn ρ s ⟨i.val,by omega⟩-mid| ≤ 21143/200000) :
    0 < dot (s.centers ⟨i.val,lt_of_lt_of_le i.isLt s.boundary_le⟩)
      (boundaryPoint mid) := by
  exact point_in_short_arc_halfplane ρ _ mid _ (twoCore_radius_le_sharp ρ s) ht
    (twoCore_left_anchor_turn_rod ρ s i)

private theorem cyclicTurnIndex_successor (B k j : ℕ) (hk : k < B) (hj : j+1 < B) :
    cyclicTurnIndex B k (j+1) false = (cyclicTurnIndex B k j false+1)%B := by
  by_cases hbefore : k+j+1 < B
  · have h0 : k+j < B := by omega
    have h1 : k+(j+1) < B := by omega
    simp [cyclicTurnIndex,h0,h1,Nat.mod_eq_of_lt h1,Nat.add_assoc]
  · by_cases hseam : k+j+1 = B
    · have h0 : k+j < B := by omega
      have h1 : ¬ k+(j+1) < B := by omega
      simp [cyclicTurnIndex,h0,h1,hseam,show k+(j+1)-B = 0 by omega]
    · have h0 : ¬ k+j < B := by omega
      have h1 : ¬ k+(j+1) < B := by omega
      have ht : k+j-B+1 < B := by omega
      have he : k+(j+1)-B = k+j-B+1 := by omega
      simp [cyclicTurnIndex,h0,h1,he,Nat.mod_eq_of_lt ht]

/-- The normalized point is exactly the left anchor of the actual owner at
the reindexed boundary position. -/
private theorem twoCore_cyclic_left_anchor (ρ : ℝ) (s : TwoCoreInput ρ)
    (start j : ℕ) (hs : start < s.B) (hj : j < s.B) :
    let a := twoCoreBoundaryTurn ρ s
    let u := cyclicTurn s.B start j false a
    let q := cyclicTurnIndex s.B start j false
    normalizedOrientation (2*Real.pi*a start) false
      (circlePoint (s.boundary.angle ⟨q,by
        have := cyclicTurnIndex_lt s.B start j false hs hj; omega⟩)) = boundaryPoint u := by
  let q := cyclicTurnIndex s.B start j false
  have hq : q < s.B := cyclicTurnIndex_lt s.B start j false hs hj
  have hpoint : twoCoreNode ρ s (twoCoreTurnAnchorIndex s.B q) =
      circlePoint (s.boundary.angle ⟨q,by omega⟩) := by
    rw [twoCore_turnAnchor ρ s q hq]
    simp [twoCoreBoundaryTurn,show q ≤ s.B by omega,twoCoreAnchorTurn,boundaryPoint_radian]
  have h := twoCore_cyclic_anchor ρ s start j hs hj false
  change normalizedOrientation (2*Real.pi*(twoCoreBoundaryTurn ρ s start)) false
      (twoCoreNode ρ s (twoCoreTurnAnchorIndex s.B q)) =
    boundaryPoint (cyclicTurn s.B start j false (twoCoreBoundaryTurn ρ s)) at h
  rw [hpoint] at h
  exact h

/-- A genuine BB face with a short owner block of at most four owners
places those very same centers in one common open half-plane. -/
theorem twoCore_short_cap_owners_halfplane (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (h : Fin s.faces.length)
    (hb : ib.val ∈ faceVertices (s.faces.get h))
    (hc : ic.val ∈ faceVertices (s.faces.get h))
    (d : ℕ) (hd : d ≤ 3) (hend : d+1 < s.B)
    (hic : ic.val = cyclicTurnIndex s.B ib.val d false) :
    let a := twoCoreBoundaryTurn ρ s
    let T := normalizedOrientation (2*Real.pi*a ib.val) false
    let u := fun j => cyclicTurn s.B ib.val j false a
    ∀ j : Fin (d+1),
      let q := cyclicTurnIndex s.B ib.val j.val false
      let owner : Fin 16 := ⟨q,by
        have hq := cyclicTurnIndex_lt s.B ib.val j.val false ib.isLt (by omega)
        exact lt_of_lt_of_le hq s.boundary_le⟩
      0 < dot (T (s.centers owner)) (boundaryPoint (u (d+1)/2)) := by
  let a := twoCoreBoundaryTurn ρ s
  let T := normalizedOrientation (2*Real.pi*a ib.val) false
  let u := fun j => cyclicTurn s.B ib.val j false a
  have hu := twoCore_cyclicTurn_ordered ρ s ib.val ib.isLt false
  change u 0 = 0 ∧ u s.B = 1 ∧
    (∀ i < s.B, 0 ≤ u i ∧ u i ≤ 1) ∧
    (∀ i j, i < s.B → j < s.B → i ≤ j → u i ≤ u j) ∧
    (∀ i < s.B, u (i+1)-u i ≤ 9974/100000) at hu
  rcases hu with ⟨hu0,huB,hbox,horder,hgap⟩
  have hq0 : cyclicTurnIndex s.B ib.val 0 false = ib.val := by
    simp [cyclicTurnIndex,ib.isLt]
  have hstart : T (circlePoint (s.boundary.angle ⟨ib.val,by omega⟩)) = boundaryPoint (u 0) := by
    have hh := twoCore_cyclic_left_anchor ρ s ib.val 0 ib.isLt (by omega)
    simpa [a,T,u,hq0] using hh
  have hqend : cyclicTurnIndex s.B ib.val (d+1) false = (next ic).val := by
    rw [cyclicTurnIndex_successor s.B ib.val d ib.isLt hend, ←hic]
    rfl
  have htarget : T (circlePoint (s.boundary.angle ⟨ic.val+1,by omega⟩)) =
      boundaryPoint (u (d+1)) := by
    rw [twoCore_next_anchor ρ s ic]
    have hh := twoCore_cyclic_left_anchor ρ s ib.val (d+1) ib.isLt hend
    simpa [a,T,u,hqend] using hh
  have hisometry (p q : Point) : length (vsub (T p) (T q)) = length (vsub p q) :=
    normalizedOrientation_preserves_length _ _ p q
  have hrod : length (vsub (boundaryPoint (u 0)) (boundaryPoint (u (d+1)))) ≤ 4*ρ := by
    rw [←hstart,←htarget,hisometry]
    exact twoCore_shared_face_anchor_distance ρ s ib ic h hb hc
  have hchain := fan_gap_chain_upper u s.B (9974/100000) hgap 0 (d+1) (by omega) (by omega)
  have hcast : ((d+1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show d+1 ≤ 4 by omega)
  have hbranch : u (d+1)-u 0 < 1-21143/100000 := by
    simp only [Nat.sub_zero] at hchain
    nlinarith
  have hrUpper : ρ ≤ (Input.forceUpper : ℝ) := by
    have hh := s.radius_lt.trans exactRoot.radius_lt_force_upper
    simpa [Input.forceUpper] using le_of_lt hh
  have hspan : u (d+1) < 21143/100000 := by
    have hs := fourRod_shortArc ρ (u 0) (u (d+1)) s.radius_nonneg hrUpper
      (by have := hbox (d+1) hend; rw [hu0]; linarith)
      (by have := hbox (d+1) hend; rw [hu0]; linarith) hbranch hrod
    simpa [hu0] using hs
  change ∀ j : Fin (d+1), 0 < dot
    (T (s.centers ⟨cyclicTurnIndex s.B ib.val j.val false,by
      have hq := cyclicTurnIndex_lt s.B ib.val j.val false ib.isLt (by omega)
      exact lt_of_lt_of_le hq s.boundary_le⟩)) (boundaryPoint (u (d+1)/2))
  intro j
  let q := cyclicTurnIndex s.B ib.val j.val false
  have hq : q < s.B := cyclicTurnIndex_lt s.B ib.val j.val false ib.isLt (by omega)
  let owner : Fin s.B := ⟨q,hq⟩
  have hj : j.val < s.B := by omega
  have hlo := (hbox j.val hj).1
  have hhi := horder j.val (d+1) hj hend (by omega)
  have ht : |u j.val-u (d+1)/2| ≤ 21143/200000 := by
    rw [abs_le]
    constructor <;> linarith
  have hanchor := twoCore_cyclic_left_anchor ρ s ib.val j.val ib.isLt hj
  change T (circlePoint (s.boundary.angle ⟨q,by omega⟩)) = boundaryPoint (u j.val) at hanchor
  have hownerRod := s.boundary.left_rod owner
  have hrod' : length (vsub (boundaryPoint (u j.val))
      (T (s.centers ⟨q,lt_of_lt_of_le hq s.boundary_le⟩))) ≤ ρ := by
    rw [←hanchor,hisometry]
    exact hownerRod
  exact point_in_short_arc_halfplane ρ (u j.val) (u (d+1)/2) _
    (twoCore_radius_le_sharp ρ s) ht hrod'

private theorem signedIncrement_halfplane_arg_sub {x y b : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hb : b ≠ 0)
    (hxb : |Complex.arg (x/b)| < Real.pi/2)
    (hyb : |Complex.arg (y/b)| < Real.pi/2) :
    Complex.arg (y/x) = Complex.arg (y/b)-Complex.arg (x/b) := by
  have hrange : Complex.arg (y/b)-Complex.arg (x/b) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hx' := abs_lt.mp hxb
    have hy' := abs_lt.mp hyb
    constructor <;> linarith [Real.pi_pos]
  have hc : (Complex.arg (y/x) : Real.Angle) =
      ((Complex.arg (y/b)-Complex.arg (x/b) : ℝ) : Real.Angle) := by
    rw [Complex.arg_div_coe_angle hy hx, Real.Angle.coe_sub,
      Complex.arg_div_coe_angle hy hb, Complex.arg_div_coe_angle hx hb]
    abel
  have he := (Complex.arg_coe_angle_eq_iff_eq_toReal).mp hc
  rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hrange] at he
  exact he

private theorem shortArc_halfplane_arg (x : Point) (mid : ℝ)
    (hpos : 0 < dot x (boundaryPoint mid)) :
    pointComplex x ≠ 0 ∧
      |Complex.arg (pointComplex x / pointComplex (boundaryPoint mid))| < Real.pi/2 := by
  have hx : x ≠ (0,0) := by
    intro he
    simp [he,dot] at hpos
  have hx0 := pointComplex_ne_zero hx
  have hb : Complex.normSq (pointComplex (boundaryPoint mid)) = 1 := by
    have hh := boundaryPoint_sqNorm mid
    dsimp [Complex.normSq,pointComplex,sqNorm] at hh ⊢
    nlinarith
  have hreal : (pointComplex x / pointComplex (boundaryPoint mid)).re =
      dot x (boundaryPoint mid) := by
    rw [Complex.div_re,hb]
    simp [pointComplex,dot]
  refine ⟨hx0,?_⟩
  apply Complex.abs_arg_lt_pi_div_two_iff.mpr
  exact Or.inl (by rw [hreal]; exact hpos)

/-- Any real 3/4-owner closed chain in this half-plane has zero winding.
No assumption about its enclosed region or the face subset is used. -/
theorem shortHalfplane_small_cycle_winding_zero (k : ℕ) (p : Fin k → Point) (mid : ℝ)
    (hk : k = 3 ∨ k = 4) (hpos : ∀ i, 0 < dot (p i) (boundaryPoint mid)) :
    (∑ i : Fin k, signedIncrement (p i) (p (next i))) = 0 := by
  let b := pointComplex (boundaryPoint mid)
  have hbnorm : ‖b‖ = 1 := by
    dsimp [b,boundaryPoint,Geometry.UnitDiskVoronoi.boundaryPoint]
    exact pointComplex_circle_norm _
  have hb : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hbnorm]; norm_num)
  have hstep (i : Fin k) : signedIncrement (p i) (p (next i)) =
      Complex.arg (pointComplex (p (next i))/b)-Complex.arg (pointComplex (p i)/b) := by
    have hx := shortArc_halfplane_arg (p i) mid (hpos i)
    have hy := shortArc_halfplane_arg (p (next i)) mid (hpos (next i))
    exact signedIncrement_halfplane_arg_sub hx.1 hy.1 hb hx.2 hy.2
  have hsum : (∑ i : Fin k, signedIncrement (p i) (p (next i))) =
      ∑ i : Fin k, (Complex.arg (pointComplex (p (next i))/b)-
        Complex.arg (pointComplex (p i)/b)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hstep i
  rw [hsum]
  rcases hk with h | h <;> subst k <;> simp [Fin.sum_univ_succ,next] <;> abel

/-- The original, unrotated centers of an actual two/three-step BB cap
have zero boundary winding. Their fan and witness identities are unchanged. -/
theorem twoCore_short_cap_owner_winding_zero (ρ : ℝ) (s : TwoCoreInput ρ)
    (ib ic : Fin s.B) (h : Fin s.faces.length)
    (hb : ib.val ∈ faceVertices (s.faces.get h))
    (hc : ic.val ∈ faceVertices (s.faces.get h))
    (d : ℕ) (hd : d = 2 ∨ d = 3) (hend : d+1 < s.B)
    (hic : ic.val = cyclicTurnIndex s.B ib.val d false) :
    let p : Fin (d+1) → Point := fun j =>
      s.centers ⟨cyclicTurnIndex s.B ib.val j.val false,by
        have hq := cyclicTurnIndex_lt s.B ib.val j.val false ib.isLt (by omega)
        exact lt_of_lt_of_le hq s.boundary_le⟩
    (∑ i : Fin (d+1), signedIncrement (p i) (p (next i))) = 0 := by
  let a := twoCoreBoundaryTurn ρ s
  let T := normalizedOrientation (2*Real.pi*a ib.val) false
  let u := fun j => cyclicTurn s.B ib.val j false a
  let p : Fin (d+1) → Point := fun j =>
    s.centers ⟨cyclicTurnIndex s.B ib.val j.val false,by
      have hq := cyclicTurnIndex_lt s.B ib.val j.val false ib.isLt (by omega)
      exact lt_of_lt_of_le hq s.boundary_le⟩
  have hpos : ∀ i : Fin (d+1), 0 < dot (T (p i)) (boundaryPoint (u (d+1)/2)) :=
    twoCore_short_cap_owners_halfplane ρ s ib ic h hb hc d (by omega) hend hic
  have hk : d+1 = 3 ∨ d+1 = 4 := by rcases hd with h | h <;> omega
  have hz := shortHalfplane_small_cycle_winding_zero (d+1) (fun i => T (p i))
    (u (d+1)/2) hk hpos
  have hrot (x : Point) : T x = rotatePoint (-a ib.val) x := by
    apply Prod.ext <;>
      simp [T,normalizedOrientation,rotatePoint,Geometry.UnitDiskVoronoi.rotatePoint,
        mul_neg,Real.cos_neg,Real.sin_neg]; ring
  have hsame : (∑ i : Fin (d+1), signedIncrement (T (p i)) (T (p (next i)))) =
      ∑ i : Fin (d+1), signedIncrement (p i) (p (next i)) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hrot,hrot,signedIncrement_rotatePoint]
  rw [hsame] at hz
  exact hz

end
end DiskCovering.N16.Lower.Classification
