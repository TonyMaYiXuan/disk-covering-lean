module

public import DiskCovering.N25.Lower.Classification.LayerQuota
public import DiskCovering.Geometry.Circle.UnitCircleCover

@[expose] public section

/-!
Projected shell disks in the actual B17 covering. The full-circle capacity
argument uses the original common Voronoi witness, and does not enumerate
shell roles or introduce independently chosen edge lengths.
-/

namespace DiskCovering.N25.Lower.Classification.B17Projection
open Root (radius_lt_upper)
open DiskCovering.Geometry.Radial (radialProjection_nonexpansive sqDist_swap sqDist_vsmul)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle radialProjection sqNorm vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

def shellArcCap : ℚ := 153/1000
def clusterArcCap : ℚ := 3/8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trig_check :
    Exact.Interval.RationalTrig.checkSinTurn (shellArcCap/2) (46/100) (47/100) = true ∧
    Exact.Interval.RationalTrig.checkSinTurn (clusterArcCap/2) (92/100) (93/100) = true := by
  decide +kernel

theorem sine_lower {a lo hi : ℚ}
    (h : Exact.Interval.RationalTrig.checkSinTurn (a/2) lo hi = true) :
    (lo : ℝ) ≤ Real.sin (Real.pi*(a : ℝ)) := by
  have hs := (Exact.Interval.RationalTrig.sinTurnBounds_sound (a/2) lo hi h).1
  have he : 2*Real.pi*((a/2 : ℚ) : ℝ)=Real.pi*(a : ℝ) := by
    push_cast
    ring
  rwa [he] at hs

theorem arcsin_div_pi_lt {x : ℝ} {a : ℚ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1/2)
    (hs : x < Real.sin (Real.pi*(a : ℝ))) :
    Real.arcsin x/Real.pi < (a : ℝ) := by
  have ha0R : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have ha1R : (a : ℝ) ≤ 1/2 := by
    have hh : (a : ℝ) ≤ ((1/2 : ℚ) : ℝ) := by exact_mod_cast ha1
    norm_num at hh ⊢
    exact hh
  have ha : Real.pi*(a : ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
  have hh := (Real.arcsin_lt_iff_lt_sin
    (show x ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith,hx1⟩) ha).2 hs
  exact (div_lt_iff₀ Real.pi_pos).2 (by nlinarith)

theorem ratio_bounds :
    (0 : ℝ) < centralRatio ∧ 2*(centralRatio : ℝ) < 1 := by
  norm_num [centralRatio,centralRadius,DiskCovering.N25.Lower.Classification.AngularCaps.upper]

theorem projected_arc_cap :
    Real.arcsin (centralRatio : ℝ)/Real.pi < (shellArcCap : ℝ) := by
  apply arcsin_div_pi_lt ratio_bounds.1.le (by linarith [ratio_bounds.2])
    (by norm_num [shellArcCap]) (by norm_num [shellArcCap])
  have hnum : (centralRatio : ℝ) < (46/100 : ℝ) := by
    norm_num [centralRatio,centralRadius,DiskCovering.N25.Lower.Classification.AngularCaps.upper]
  have hsin : (46/100 : ℝ) ≤ Real.sin (Real.pi*(shellArcCap : ℝ)) := by
    have hh := sine_lower trig_check.1
    norm_num at hh ⊢
    exact hh
  exact hnum.trans_le hsin

theorem projected_cluster_cap :
    Real.arcsin (2*(centralRatio : ℝ))/Real.pi < (clusterArcCap : ℝ) := by
  apply arcsin_div_pi_lt (by linarith [ratio_bounds.1]) ratio_bounds.2.le
    (by norm_num [clusterArcCap]) (by norm_num [clusterArcCap])
  have hnum : 2*(centralRatio : ℝ) < (92/100 : ℝ) := by
    norm_num [centralRatio,centralRadius,DiskCovering.N25.Lower.Classification.AngularCaps.upper]
  have hsin : (92/100 : ℝ) ≤ Real.sin (Real.pi*(clusterArcCap : ℝ)) := by
    have hh := sine_lower trig_check.2
    norm_num at hh ⊢
    exact hh
  exact hnum.trans_le hsin

theorem cap_sum_lt_one : 4*shellArcCap+clusterArcCap < 1 := by decide +kernel

def projectedPoint (p : Point) : Point :=
  radialProjection (vsmul (1/(centralRadius : ℝ)) p)

theorem projected_close {ρ : ℝ} (C : Prepared25 ρ) {p q : Point}
    (hd : sqDist p q ≤ ρ^2) :
    sqDist (projectedPoint p) (projectedPoint q) ≤ (centralRatio : ℝ)^2 := by
  have hL : (0 : ℝ)<(centralRadius : ℝ) := by exact_mod_cast central_constants.1
  have hU : ρ<(DiskCovering.N25.Lower.Classification.AngularCaps.upper : ℝ) :=
    C.radius_lt.trans (by simpa [DiskCovering.N25.Lower.Classification.AngularCaps.upper] using radius_lt_upper)
  have hraw := radialProjection_nonexpansive
    (vsmul (1/(centralRadius : ℝ)) p) (vsmul (1/(centralRadius : ℝ)) q)
  rw [sqDist_vsmul] at hraw
  have hsq : ρ^2 ≤ (DiskCovering.N25.Lower.Classification.AngularCaps.upper : ℝ)^2 := by nlinarith [C.cover.1]
  have hscaled := mul_le_mul_of_nonneg_left (hd.trans hsq)
    (sq_nonneg (1/(centralRadius : ℝ)))
  have he : (1/(centralRadius : ℝ))^2*(DiskCovering.N25.Lower.Classification.AngularCaps.upper : ℝ)^2 =
      (centralRatio : ℝ)^2 := by
    simp [centralRatio,div_eq_mul_inv]
    ring
  exact hraw.trans (he ▸ hscaled)

/-- With seven actual shell sites, three cannot share one face: their
projected disks can be paid as one disk of twice the radius, while the
other four shell disks retain their radii. -/
theorem no_shell_face_of_seven_shell {ρ : ℝ} (C : Prepared25 ρ)
    (hS : (shellSites C.center).card=7) (f : VoronoiFace C.center)
    (hf : f.val ⊆ shellSites C.center) : False := by
  classical
  let remain : Finset (Fin C.m) := shellSites C.center \ f.val
  have hremain : remain.card=4 := by
    have h := Finset.card_sdiff_add_card_eq_card hf
    change remain.card+f.val.card=(shellSites C.center).card at h
    rw [f.card,hS] at h
    omega
  let centers : Option {j // j ∈ remain} → Point
    | none => projectedPoint f.witness
    | some j => projectedSite C j.val
  let radii : Option {j // j ∈ remain} → ℝ
    | none => 2*(centralRatio : ℝ)
    | some _ => centralRatio
  have hr0 : ∀ i, 0 ≤ radii i := by
    intro i
    cases i with
    | none => change 0 ≤ 2*(centralRatio : ℝ); linarith [ratio_bounds.1]
    | some _ => exact ratio_bounds.1.le
  have hr1 : ∀ i, radii i < 1 := by
    intro i
    cases i with
    | none => exact ratio_bounds.2
    | some _ => change (centralRatio : ℝ) < 1; linarith [ratio_bounds.1,ratio_bounds.2]
  have hshared (j : Fin C.m) (hj : j∈f.val) :
      sqDist (projectedSite C j) (projectedPoint f.witness) ≤ (centralRatio : ℝ)^2 := by
    have hd : sqDist (C.center j) f.witness ≤ ρ^2 := by
      simpa only [sqDist_swap] using
        cell_distance_le C.cover (f.witness_mem C.normalizedCover.no_three_collinear j hj)
    exact projected_close C hd
  have hcover : ∀ q, sqNorm q=1 → ∃ i, sqDist q (centers i) ≤ (radii i)^2 := by
    intro q hq
    obtain ⟨j,hj,hqj⟩ := C.projected_shell_cover q hq
    by_cases hjf : j∈f.val
    · have hqj' : length (vsub q (projectedSite C j)) ≤ (centralRatio : ℝ) :=
        length_le_of_sq_le ratio_bounds.1.le (by
          change sqDist q (projectedSite C j) ≤ (centralRatio : ℝ)^2
          exact hqj)
      have hjw : length (vsub (projectedSite C j) (projectedPoint f.witness)) ≤
          (centralRatio : ℝ) := length_le_of_sq_le ratio_bounds.1.le (by
            change sqDist (projectedSite C j) (projectedPoint f.witness) ≤ (centralRatio : ℝ)^2
            exact hshared j hjf)
      have ht := length_vsub_triangle q (projectedSite C j) (projectedPoint f.witness)
      have hlen : length (vsub q (projectedPoint f.witness)) ≤ 2*(centralRatio : ℝ) := by
        linarith
      have hsq : sqDist q (projectedPoint f.witness) ≤ (2*(centralRatio : ℝ))^2 := by
        have hh := length_sq (vsub q (projectedPoint f.witness))
        change (length (vsub q (projectedPoint f.witness)))^2 =
          sqDist q (projectedPoint f.witness) at hh
        nlinarith [length_nonneg (vsub q (projectedPoint f.witness))]
      exact ⟨none,by simpa [centers,radii] using hsq⟩
    · refine ⟨some ⟨j,Finset.mem_sdiff.mpr ⟨hj,hjf⟩⟩,?_⟩
      simpa [centers,radii] using hqj
  have hsum := DiskCovering.Geometry.Circle.UnitCircleCover.one_le_sum_arcsin centers radii hr0 hr1 hcover
  have hsum' : (∑ i : Option {j // j ∈ remain}, Real.arcsin (radii i)/Real.pi) =
      Real.arcsin (2*(centralRatio : ℝ))/Real.pi+
        4*(Real.arcsin (centralRatio : ℝ)/Real.pi) := by
    simp [radii,hremain]
  rw [hsum'] at hsum
  have hbudget : 4*(shellArcCap : ℝ)+(clusterArcCap : ℝ)<1 := by
    norm_num [shellArcCap,clusterArcCap]
  linarith [projected_arc_cap,projected_cluster_cap]

theorem no_shell_face {ρ : ℝ} (C : Prepared25 ρ)
    (hB : C.boundary.count=17) (f : VoronoiFace C.center)
    (hf : f.val ⊆ shellSites C.center) : False :=
  no_shell_face_of_seven_shell C (C.b17_layer_counts hB).2.2.1 f hf


end
end DiskCovering.N25.Lower.Classification.B17Projection
