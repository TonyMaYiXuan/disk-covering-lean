module

public import DiskCovering.N21.Lower.Classification.OuterCapGeometry
public import DiskCovering.Geometry.Radial.BoundaryArcCapacity

@[expose] public section

/-!
The six-rod cutoff uses one actual inner site and all original anchors of
its fan.  Consecutive surviving anchors may skip one or two removed cap
owners; a jump of at most three original arcs cannot cross the complement
of the common physical disk's footprint.  Induction in one real lift gives
the entire fan width, including every skipped responsibility arc.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.Radial (sqDist_swap)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Wheel.PolarChordDistance Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

theorem six_rod_aperture (hR : R≤(upperRadius : ℝ)) :
    0≤Real.arcsin (3*D.rho) ∧
      Real.arcsin (3*D.rho)<Real.pi*(B14Outer.Data.C6 : ℝ) := by
  have hρ := D.rho_lt.trans_le hR
  have hr : 0≤3*D.rho := by have := D.radius_nonneg; positivity
  have hr1 : 3*D.rho<1 := by norm_num [upperRadius] at hρ; linarith
  have hnonneg : 0≤Real.arcsin (3*D.rho) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hr
  refine ⟨hnonneg,?_⟩
  by_contra! hbad
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(Real.pi/2)≤Real.pi*(B14Outer.Data.C6 : ℝ) by
      norm_num [B14Outer.Data.C6]; nlinarith [Real.pi_pos])
    (Real.arcsin_mem_Icc (3*D.rho)).2 hbad
  rw [Real.sin_arcsin (by linarith) hr1.le] at hsin
  have hstrict := DiskCovering.N21.Lower.Classification.B14Outer.sin_six_gt
  linarith

/-- One true common face and one true endpoint rod give a distance at most
3ρ to the same physical inner site. -/
theorem fan_anchor_near (f : D.Face) {v : Fin D.m} {o : Fin D.B}
    (hv : v∈f.val) (ho : D.boundary.owner o∈f.val)
    {p : Point} (hp : sqDist p (D.center (D.boundary.owner o))≤D.rho^2) :
    sqDist (D.center v) p≤9*D.rho^2 := by
  have hwv : sqDist (D.center v) (D.witness f)≤D.rho^2 := by
    rw [DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap]
    exact D.witness_rods f hv
  have hwo : sqDist (D.center (D.boundary.owner o)) (D.witness f)≤D.rho^2 := by
    rw [DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap]
    exact D.witness_rods f ho
  have hvo := Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hwv hwo
  change sqNorm (vsub (D.center v) (D.center (D.boundary.owner o))) ≤ 4*D.rho^2 at hvo
  have hlo : length (vsub (D.center v) (D.center (D.boundary.owner o)))≤2*D.rho :=
    length_le_of_sq_le (by have := D.radius_nonneg; positivity) (by nlinarith)
  have hlp : length (vsub (D.center (D.boundary.owner o)) p)≤D.rho :=
    length_le_of_sq_le D.radius_nonneg (by
      change sqDist (D.center (D.boundary.owner o)) p ≤ D.rho^2
      rwa [DiskCovering.N21.Lower.Classification.PhysicalVertex.sqDist_swap])
  have htriangle := length_vsub_triangle (D.center v) (D.center (D.boundary.owner o)) p
  have hlen : length (vsub (D.center v) p)≤3*D.rho := by linarith
  have hsquare := pow_le_pow_left₀ (length_nonneg (vsub (D.center v) p)) hlen 2
  rw [length_sq] at hsquare
  change sqDist (D.center v) p ≤ (3*D.rho)^2 at hsquare
  change sqDist (D.center v) p≤9*D.rho^2
  nlinarith

/-- A finite increasing chain of actual unit anchors in the common 3ρ disk
stays in one lift.  The jump bound includes the arcs of removed cap owners.
No independent circular ordering or short-footprint premise is supplied. -/
theorem six_rod_chain_span (hR : R≤(upperRadius : ℝ)) {n : ℕ}
    (t : Fin (n+1)→ℝ) (p : Point) (hmono : Monotone t)
    (hjump : ∀ i : Fin n,t i.succ-t i.castSucc≤3*(boundaryArcCap : ℝ))
    (hnear : ∀ i,sqDist p (boundaryPoint (t i))≤9*D.rho^2) :
    t (Fin.last n)-t 0<(B14Outer.Data.C6 : ℝ) := by
  let b := Real.arcsin (3*D.rho)
  have hb := D.six_rod_aperture hR
  have hρ := D.rho_lt.trans_le hR
  have hr0 : 0≤3*D.rho/2 := by have := D.radius_nonneg; positivity
  have hrhalf : 3*D.rho/2<1/2 := by norm_num [upperRadius] at hρ; linarith
  have hwidth : b/Real.pi<(B14Outer.Data.C6 : ℝ) :=
    (div_lt_iff₀ Real.pi_pos).mpr (by simpa [b, mul_comm] using hb.2)
  have hroom : 2*(B14Outer.Data.C6 : ℝ)+3*(boundaryArcCap : ℝ)<1 := by
    norm_num [B14Outer.Data.C6,boundaryArcCap]
  have hd (i : Fin (n+1)) :
      sqDist p (unitPoint (2*Real.pi*t i))≤4*(3*D.rho/2)^2 := by
    have hp : unitPoint (2*Real.pi*t i) = boundaryPoint (t i) := by
      simp [unitPoint, polarPoint, boundaryPoint]
    rw [hp]
    nlinarith [hnear i]
  have hab : 2*(3*D.rho/2)=3*D.rho := by ring
  have every : ∀ i : Fin (n+1),t i-t 0≤b/Real.pi := by
    intro i
    refine Fin.induction ?_ (fun j hj=>?_) i
    · simpa only [sub_self] using div_nonneg hb.1 Real.pi_pos.le
    · have hspan : t j.succ-t 0<1-b/Real.pi := by
        have hg := hjump j
        linarith
      have hspanAngle : 2*Real.pi*t j.succ-2*Real.pi*t 0<2*Real.pi-2*b := by
        have hh := mul_lt_mul_of_pos_left hspan (show 0<2*Real.pi by positivity)
        have hc : (b/Real.pi)*Real.pi=b := div_mul_cancel₀ _ Real.pi_ne_zero
        nlinarith
      have hh := Geometry.Radial.BoundaryArcCapacity.span_le_cap_of_lt_complement hr0 hrhalf
        (mul_le_mul_of_nonneg_left (hmono (Fin.zero_le _)) (by positivity : 0≤2*Real.pi))
        (by simpa only [hab] using hspanAngle) (hd 0) (hd j.succ)
      rw [hab] at hh
      apply (le_div_iff₀ Real.pi_pos).mpr
      dsimp [b]
      nlinarith
  exact (every (Fin.last n)).trans_lt hwidth

/-- The chain inputs are discharged by original face membership and the
two original responsibility pins of each physical owner. -/
theorem actual_fan_chain_span (hR : R≤(upperRadius : ℝ)) {n : ℕ}
    (t : Fin (n+1)→ℝ) (v : Fin D.m) (hmono : Monotone t)
    (hjump : ∀ i : Fin n,t i.succ-t i.castSucc≤3*(boundaryArcCap : ℝ))
    (hsource : ∀ i,∃ (o : Fin D.B) (f : D.Face),
      v∈f.val ∧ D.boundary.owner o∈f.val ∧
      (boundaryPoint (t i)=D.anchor o ∨
        boundaryPoint (t i)=D.anchor (D.boundary.next o))) :
    t (Fin.last n)-t 0<(B14Outer.Data.C6 : ℝ) := by
  apply D.six_rod_chain_span hR t (D.center v) hmono hjump
  intro i
  obtain ⟨o,f,hvf,hof,hpin⟩ := hsource i
  rcases hpin with he | he
  · rw [he]
    exact D.fan_anchor_near f hvf hof (D.anchor_left_rod o)
  · rw [he]
    exact D.fan_anchor_near f hvf hof (D.anchor_right_rod o)

/-- No original owner disappears from the six-rod footprint calculation.
A footprint of width C6 leaves at least nine original owners outside. -/
theorem six_rod_owner_count (hR : R≤(upperRadius : ℝ))
    (S : Finset (Fin D.B))
    (hfoot : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<(B14Outer.Data.C6 : ℝ)) : S.card+9≤D.B := by
  classical
  let T : Finset (Fin D.B) := Finset.univ\S
  have hTcard : T.card=D.B-S.card := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hS : S.card≤D.B := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  by_contra hn
  have hT : T.card≤8 := by omega
  have hA : 0≤(boundaryArcCap : ℝ) := by norm_num [boundaryArcCap]
  have hTsum : (∑ o∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤8*(boundaryArcCap : ℝ) := by
    calc
      _ ≤ ∑ _o∈T,(boundaryArcCap : ℝ) :=
        Finset.sum_le_sum (fun o _=>(D.arc_lt_cap hR o).le)
      _ = (T.card : ℝ)*(boundaryArcCap : ℝ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hA
  have hsum : (∑ o∈T,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)=1-∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
    dsimp [T]
    rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _),(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)]
  have h8 : (B14Outer.Data.C6 : ℝ)+8*(boundaryArcCap : ℝ)<1 := by
    norm_num [B14Outer.Data.C6,boundaryArcCap]
  linarith

theorem b13_fan_step_le_three (hR : R≤(upperRadius : ℝ)) (hB : D.B=13)
    (S : Finset (Fin D.B)) (s : ℕ) (hcard : S.card=s+1)
    (hfoot : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<(B14Outer.Data.C6 : ℝ)) : s≤3 := by
  have h := D.six_rod_owner_count hR S hfoot
  omega

theorem b14_fan_step_le_four (hR : R≤(upperRadius : ℝ)) (hB : D.B=14)
    (S : Finset (Fin D.B)) (s : ℕ) (hcard : S.card=s+1)
    (hfoot : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)<(B14Outer.Data.C6 : ℝ)) : s≤4 := by
  have h := D.six_rod_owner_count hR S hfoot
  omega

end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
