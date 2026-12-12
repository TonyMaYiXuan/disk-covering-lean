module

public import DiskCovering.N21.Lower.Classification.ResourcePairs
public import DiskCovering.N21.Lower.Classification.RadialEndpoint
public import DiskCovering.Geometry.Rod.AngularHolonomy

@[expose] public section

/-!
Strict radial orientation of the actual six-edge, six-owner B14 cycle.
The proof removes a hypothetical nonpositive edge from the signed angular
sum. The remaining five distinct physical owners cannot pay for a full
turn, even after all nine omitted owner arcs are charged to their cap.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Radial (sqDist_swap)
open Geometry.Basic (cross length)

open scoped BigOperators
open Geometry.Rod.AngularHolonomy Geometry.Basic.VectorAngle DiskCovering.N21.Lower.Classification.Capacity
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

theorem radius_strictly_positive : 0 < D.rho := by
  let i : Fin D.B := ⟨0,D.boundary.count_pos⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi (D.halfArc_pos i)
    (show D.halfArc i < Real.pi by
      linarith [D.halfArc_lt_pi_div_six i,Real.pi_pos])
  exact hs.trans_le (D.halfArc_sine_le i)

namespace ActualAngularCycle

variable {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R ≤ (upperRadius : ℝ))

include hR in
theorem support_witness_far (i : Fin C.cycle.length) :
    D.rho < length (D.witness (C.support i).outside) := by
  have hl := C.witness_from_owner_lower i
  have ho := D.owner_center_far (C.support i).owner
  linarith [D.rho_third hR]

include hR in
theorem support_width_le_single (i : Fin C.cycle.length) :
    Geometry.CentralPatch.DiskRayCone.width (D.witness (C.support i).outside) D.rho ≤
      capacity .single ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) := by
  let T := ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)
  have hT : 5/2 ≤ T := D.actual_ownerDistance_lower hR (C.support i).owner
  have hU : 0 < U := by norm_num [U]
  have hρ : D.rho ≤ U := by
    rw [U_eq_upperRadius]
    exact (D.rho_lt.trans_le hR).le
  have hlower := D.actual_owner_radial_lower hR (C.support i).owner
  have hw := C.witness_from_owner_lower i
  have hT1 : 0 < T-1 := by linarith
  have hl : U*(T-1) ≤ length (D.witness (C.support i).outside) := by
    change U*T ≤ _ at hlower
    nlinarith
  have hl0 : 0 < U*(T-1) := mul_pos hU hT1
  have hm := Geometry.CentralPatch.DiskRayCone.aperture_mono_radius (hl0.trans_le hl) hρ
  have hd := Geometry.CentralPatch.DiskRayCone.aperture_antitone_distance hU.le hl0 hl
  have hratio : U/(U*(T-1))=1/(T-1) := by field_simp [hU.ne',hT1.ne']
  calc
    _ ≤ Geometry.CentralPatch.DiskRayCone.aperture U (length (D.witness (C.support i).outside)) := hm
    _ ≤ Geometry.CentralPatch.DiskRayCone.aperture U (U*(T-1)) := hd
    _ = _ := by simp only [Geometry.CentralPatch.DiskRayCone.aperture,hratio,capacity,T]

include hR in
theorem edge_view_le_single (i : Fin C.cycle.length) :
    angle (D.center (C.cycle.vertex i))
      (D.center (C.cycle.vertex (finRotate C.cycle.length i)))/(2*Real.pi) ≤
      capacity .single ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) := by
  obtain ⟨hl,hr,_⟩ := C.actual_support_three_rods i
  rw [sqDist_swap] at hl hr
  exact (DiskCovering.N21.Lower.Classification.RadialEndpoint.disk_pair_angle_le_width D.radius_strictly_positive
    (C.support_witness_far hR i) hl hr).trans (C.support_width_le_single hR i)

/-- Equal numbers of edges and used owners force an actual injective owner
map; the proof uses the established repeated-owner count. -/
theorem support_injective_of_full (hfull : C.K=C.cycle.length) :
    Function.Injective (fun i => (C.support i).owner) := by
  classical
  have hG : C.G=0 := by
    have h := C.repeated_le_excess_edges
    omega
  have hall : ∀ j : Fin C.K, C.uniqueSupport j := by
    intro j
    by_contra hj
    have hm : j ∈ C.repeatedOwners := (C.repeated_iff j).2 hj
    have hp : 0 < C.G := Finset.card_pos.mpr ⟨j,hm⟩
    omega
  intro i j hij
  obtain ⟨k,hk⟩ := C.support_owner_used i
  exact (hall k i hk.symm).trans (hall k j (hij.symm.trans hk.symm)).symm

def edgeShare (i : Fin C.cycle.length) : ℝ :=
  signedAngle (D.center (C.cycle.vertex i))
    (D.center (C.cycle.vertex (finRotate C.cycle.length i)))/(2*Real.pi)

include hR in
theorem edge_share_le_single (i : Fin C.cycle.length) :
    C.edgeShare i ≤ capacity .single ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) := by
  have h := (signedAngle_bounds (D.center (C.cycle.vertex i))
    (D.center (C.cycle.vertex (finRotate C.cycle.length i)))).2
  exact (div_le_div_of_nonneg_right h (by positivity)).trans
    (C.edge_view_le_single hR i)

include hR in
theorem edge_share_sum_lower : 1 ≤ ∑ i, C.edgeShare i := by
  simp only [edgeShare,← Finset.sum_div]
  apply (le_div_iff₀ (show 0 < 2*Real.pi by positivity)).2
  simpa only [one_mul] using C.origin_angular_lower_explicit hR

include hR in
/-- Any selected distinct support owners retain all omitted arc resources. -/
theorem selected_edge_arc_lower (hfull : C.K=C.cycle.length)
    (S : Finset (Fin C.cycle.length)) :
    1-((D.B-S.card : ℕ) : ℝ)*(boundaryArcCap : ℝ) ≤
      ∑ i ∈ S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner := by
  classical
  let T : Finset (Fin D.B) := S.image (fun i => (C.support i).owner)
  have hinj := C.support_injective_of_full hfull
  have hcard : T.card=S.card := Finset.card_image_of_injective S hinj
  have hsum : (∑ o ∈ T, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o) = ∑ i ∈ S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner := by
    exact Finset.sum_image (fun i _ j _ h => hinj h)
  have hcompcard : ((Finset.univ : Finset (Fin D.B)) \ T).card=D.B-S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T),hcard]
    simp
  have hcomp : (∑ o ∈ (Finset.univ : Finset (Fin D.B)) \ T, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o) ≤
      ((D.B-S.card : ℕ) : ℝ)*(boundaryArcCap : ℝ) := by
    calc
      _ ≤ ∑ _o ∈ (Finset.univ : Finset (Fin D.B)) \ T, (boundaryArcCap : ℝ) :=
        Finset.sum_le_sum (fun o _ => (D.arc_lt_cap hR o).le)
      _ = _ := by simp [hcompcard]
  have hsplit : (∑ o ∈ (Finset.univ : Finset (Fin D.B)) \ T, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o) =
      (∑ o, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o)-(∑ o ∈ T, (Energy.Analytic.RadialStrictVoronoiCover.arc D) o) :=
    Finset.sum_sdiff_eq_sub (Finset.subset_univ T)
  rw [(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D),hsum] at hsplit
  linarith

include hR in
/-- Each edge of the actual six-owner B14 support cycle has strictly
positive polar cross product.  This is proved from the cover's angular
budget and the actual owner arcs, not stored as normal-form data. -/
theorem b14_strictly_star_shaped (hB : D.B=14)
    (hk : C.cycle.length=6) (hK : C.K=6) (bad : Fin C.cycle.length) :
    0 < cross (D.center (C.cycle.vertex bad))
      (D.center (C.cycle.vertex (finRotate C.cycle.length bad))) := by
  classical
  by_contra! hbad
  have hshare : C.edgeShare bad ≤ 0 := by
    have hn : ¬ 0 < cross (D.center (C.cycle.vertex bad))
        (D.center (C.cycle.vertex (finRotate C.cycle.length bad))) := not_lt_of_ge hbad
    dsimp [edgeShare,signedAngle]
    simp only [hn,ite_false]
    split_ifs <;> exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [(angle_mem_Icc (D.center (C.cycle.vertex bad))
        (D.center (C.cycle.vertex (finRotate C.cycle.length bad)))).1])
      (by positivity)
  let S : Finset (Fin C.cycle.length) := Finset.univ.erase bad
  have hcard : S.card=5 := by simp [S,hk]
  have hsum : 1 ≤ ∑ i ∈ S, C.edgeShare i := by
    have hsplit := Finset.sum_erase_add Finset.univ C.edgeShare (Finset.mem_univ bad)
    have hfull := C.edge_share_sum_lower hR
    change (∑ i ∈ S, C.edgeShare i)+C.edgeShare bad = _ at hsplit
    linarith
  have harc := C.selected_edge_arc_lower hR (by omega : C.K=C.cycle.length) S
  rw [hcard,hB] at harc
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at harc
  have hline (i : Fin C.cycle.length) :
      C.edgeShare i+(63/100 : ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner ≤ 253183/1250000 := by
    have hdom := D.actual_arc_capacity_domain hR (C.support i).owner
    have hcap := Capacity.SupportLines.b14F_line ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)
      ⟨hdom.1,hdom.2,by simp⟩
    linarith [C.edge_share_le_single hR i]
  have hpriced := Finset.sum_le_sum (fun i (_ : i ∈ S) => hline i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hpriced
  have hconst : (∑ _i ∈ S, (253183/1250000 : ℝ)) = 5*(253183/1250000 : ℝ) := by
    simp [hcard]
  rw [hconst] at hpriced
  have hnum : (5 : ℝ)*(253183/1250000)-
      (63/100)*(1-9*(boundaryArcCap : ℝ)) < 1 := by norm_num [boundaryArcCap]
  have hcharge := mul_le_mul_of_nonneg_left harc (by norm_num : (0 : ℝ)≤63/100)
  linarith

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
