module

public import DiskCovering.N21.Lower.Classification.B14Star
public import DiskCovering.N21.Lower.Classification.MarkedResources
public import DiskCovering.N21.Lower.Classification.RadialGridActual

@[expose] public section

/-!
The B14 true-ear exclusion on the actual six-cycle.  The same three real
center labels occur in the two supporting faces and the inner face. The
same inner-face witness supplies all three rods.  No hypothetical ear
angles, endpoint radii, or replacement sites are introduced.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Radial (sqDist_swap sqDist_vsmul)
open Geometry.Basic (cross length vsmul)

open scoped BigOperators
open Geometry.Basic.VectorAngle DiskCovering.N21.Lower.Classification.Capacity
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

def unitScale (p : Point) : Point := vsmul (1/D.rho) p

theorem unitScale_length (p : Point) : length (D.unitScale p)=length p/D.rho := by
  have hscale : 0 ≤ 1/D.rho := by
    have h := D.radius_strictly_positive
    positivity
  rw [unitScale,Geometry.Wheel.RelativeLiftAngle.length_smul hscale]
  ring

theorem unitScale_angle {p q : Point} (hp : 0 < length p) (hq : 0 < length q) :
    angle (D.unitScale p) (D.unitScale q)=angle p q :=
  Geometry.Wheel.RelativeLiftAngle.angle_smul (by have := D.radius_strictly_positive; positivity)
    (by have := D.radius_strictly_positive; positivity) hp hq

theorem unitScale_rod {p q : Point} (h : sqDist p q ≤ D.rho^2) :
    sqDist (D.unitScale p) (D.unitScale q) ≤ 1 := by
  simp only [unitScale,sqDist_vsmul]
  calc
    (1/D.rho)^2*sqDist p q ≤ (1/D.rho)^2*D.rho^2 :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = 1 := by field_simp [D.radius_strictly_positive.ne']

theorem unitScale_inverse_length {p : Point} (hp : 0 < length p) :
    1/length (D.unitScale p)=D.rho/length p := by
  rw [D.unitScale_length]
  field_simp [D.radius_strictly_positive.ne',hp.ne']

namespace ActualAngularCycle

variable {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)
    (hR : R ≤ (upperRadius : ℝ))

include hR in
/-- The owner's actual endpoint lens supplies the normalized radial bound
for this very supporting face witness.  No monotonicity of E is used. -/
theorem support_unitScale_lower (i : Fin C.cycle.length) :
    ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner)-1 ≤
      length (D.unitScale (D.witness (C.support i).outside)) := by
  have hρ : D.rho ≤ U := by
    rw [U_eq_upperRadius]
    exact (D.rho_lt.trans_le hR).le
  have hT : 0 ≤ ownerDistance ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner) := by
    linarith [D.actual_ownerDistance_lower hR (C.support i).owner]
  have hscale := mul_le_mul_of_nonneg_right hρ hT
  have hl := D.actual_owner_radial_lower hR (C.support i).owner
  have hw := C.witness_from_owner_lower i
  rw [D.unitScale_length]
  apply (le_div_iff₀ D.radius_strictly_positive).2
  nlinarith

include hR in
/-- No actual inner face can use three successive vertices of the real
six-owner B14 cycle.  Every scalar-grid hypothesis and every angle relation
is discharged from the same original cover and these actual face labels. -/
theorem b14_no_inner_ear (hB : D.B=14) (hk : C.cycle.length=6)
    (i : Fin C.cycle.length) (f : D.Face)
    (hu : C.cycle.vertex i ∈ f.val)
    (hv : C.cycle.vertex (finRotate C.cycle.length i) ∈ f.val)
    (hw : C.cycle.vertex (finRotate C.cycle.length (finRotate C.cycle.length i)) ∈ f.val) :
    False := by
  classical
  let j := finRotate C.cycle.length i
  let k := finRotate C.cycle.length j
  let u := D.center (C.cycle.vertex i)
  let v := D.center (C.cycle.vertex j)
  let w := D.center (C.cycle.vertex k)
  let P := D.witness (C.support i).outside
  let Q := D.witness (C.support j).outside
  let a := (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support i).owner
  let b := (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support j).owner
  have hρ := D.radius_strictly_positive
  have hfaru : D.rho < length u := C.b14_six_no_origin hR hB hk i
  have hfarv : D.rho < length v := C.b14_six_no_origin hR hB hk j
  have hfarw : D.rho < length w := C.b14_six_no_origin hR hB hk k
  have hu0 := hρ.trans hfaru
  have hv0 := hρ.trans hfarv
  have hw0 := hρ.trans hfarw
  have hP0 : 0 < length P := hρ.trans (C.support_witness_far hR i)
  have hQ0 : 0 < length Q := hρ.trans (C.support_witness_far hR j)
  have hres := C.b14_resource_pairs hR hB
  have hK : C.K=6 := by dsimp [DiskCovering.N21.Lower.Classification.ResourcePairs.Allowed14] at hres; omega
  have hfull : C.K=C.cycle.length := by omega
  have huvCross : 0 < cross u v := C.b14_strictly_star_shaped hR hB hk hK i
  have hvwCross : 0 < cross v w := C.b14_strictly_star_shaped hR hB hk hK j
  have hinneru : sqDist (D.witness f) u ≤ D.rho^2 := D.witness_rods f hu
  have hinnerv : sqDist (D.witness f) v ≤ D.rho^2 := D.witness_rods f hv
  have hinnerw : sqDist (D.witness f) w ≤ D.rho^2 := D.witness_rods f hw
  have hangleAdd := DiskCovering.N21.Lower.Classification.RadialEndpoint.common_face_angle_add hρ.le hfaru hfarv hfarw
    hinneru hinnerv hinnerw huvCross hvwCross
  have hinner := DiskCovering.N21.Lower.Classification.RadialEndpoint.common_face_angle_cap hρ hfaru.le hfarw.le
    hinneru hinnerw
  have hUP : sqDist u P ≤ D.rho^2 := by
    rw [sqDist_swap]
    exact (C.actual_support_three_rods i).1
  have hVP : sqDist v P ≤ D.rho^2 := by
    rw [sqDist_swap]
    exact (C.actual_support_three_rods i).2.1
  have hVQ : sqDist v Q ≤ D.rho^2 := by
    rw [sqDist_swap]
    exact (C.actual_support_three_rods j).1
  have hWQ : sqDist w Q ≤ D.rho^2 := by
    rw [sqDist_swap]
    exact (C.actual_support_three_rods j).2.1
  have ha : capacityDomain .single a := by
    have hd := D.actual_arc_capacity_domain hR (C.support i).owner
    exact ⟨hd.1,hd.2,by simp⟩
  have hb : capacityDomain .single b := by
    have hd := D.actual_arc_capacity_domain hR (C.support j).owner
    exact ⟨hd.1,hd.2,by simp⟩
  have hun : 1 ≤ length (D.unitScale u) := by
    rw [D.unitScale_length]
    exact (one_le_div hρ).2 hfaru.le
  have hwn : 1 ≤ length (D.unitScale w) := by
    rw [D.unitScale_length]
    exact (one_le_div hρ).2 hfarw.le
  have hAu := DiskCovering.N21.Lower.Classification.B14EarGrid.A_line ha hun (C.support_unitScale_lower hR i)
    (D.unitScale_rod hUP)
  have hAv := DiskCovering.N21.Lower.Classification.B14EarGrid.B_line ha (C.support_unitScale_lower hR i)
    (D.unitScale_rod hVP)
  have hBv := DiskCovering.N21.Lower.Classification.B14EarGrid.B_line hb (C.support_unitScale_lower hR j)
    (D.unitScale_rod hVQ)
  have hBw := DiskCovering.N21.Lower.Classification.B14EarGrid.A_line hb hwn (C.support_unitScale_lower hR j)
    (D.unitScale_rod hWQ)
  rw [D.unitScale_angle hu0 hP0,D.unitScale_inverse_length hu0] at hAu
  rw [D.unitScale_angle hv0 hP0] at hAv
  rw [D.unitScale_angle hv0 hQ0] at hBv
  rw [D.unitScale_angle hw0 hQ0,D.unitScale_inverse_length hw0] at hBw
  have htri₁ := DiskCovering.N21.Lower.Classification.RadialEndpoint.angle_triangle hu0 hP0 hv0
  have htri₂ := DiskCovering.N21.Lower.Classification.RadialEndpoint.angle_triangle hv0 hQ0 hw0
  rw [angle_symm P v] at htri₁
  rw [angle_symm Q w] at htri₂
  let ear := C.edgeShare i+C.edgeShare j
  have hiShare : C.edgeShare i=angle u v/(2*Real.pi) := by
    change signedAngle u v/(2*Real.pi)=_
    rw [signedAngle_of_pos huvCross]
  have hjShare : C.edgeShare j=angle v w/(2*Real.pi) := by
    change signedAngle v w/(2*Real.pi)=_
    rw [signedAngle_of_pos hvwCross]
  have hear : 2*ear=(angle u v+angle v w)/Real.pi := by
    dsimp [ear]
    rw [hiShare,hjShare]
    field_simp [Real.pi_ne_zero]

  have houter : 2*ear ≤ angle u P/Real.pi+angle v P/Real.pi+
      angle v Q/Real.pi+angle w Q/Real.pi := by
    rw [hear]
    have hh := div_le_div_of_nonneg_right (add_le_add htri₁ htri₂) Real.pi_pos.le
    simpa only [add_div,add_assoc] using hh
  have hinterior : 2*ear ≤ Real.arcsin (D.rho/length u)/Real.pi+
      Real.arcsin (D.rho/length w)/Real.pi := by
    rw [hear,hangleAdd]
    simpa only [add_div] using div_le_div_of_nonneg_right hinner Real.pi_pos.le
  have hα : 0 ≤ (DiskCovering.N21.Lower.Classification.B14EarGrid.alpha : ℝ) := by norm_num [DiskCovering.N21.Lower.Classification.B14EarGrid.alpha]
  have hβ : 0 ≤ 1-(DiskCovering.N21.Lower.Classification.B14EarGrid.alpha : ℝ) := by norm_num [DiskCovering.N21.Lower.Classification.B14EarGrid.alpha]
  have houter' := mul_le_mul_of_nonneg_left houter hα
  have hinner' := mul_le_mul_of_nonneg_left hinterior hβ
  have hearPrice : ear+(DiskCovering.N21.Lower.Classification.B14EarGrid.price : ℝ)*(a+b) ≤
      (DiskCovering.N21.Lower.Classification.B14EarGrid.cA : ℝ)+(DiskCovering.N21.Lower.Classification.B14EarGrid.cB : ℝ) := by
    push_cast at hAu hAv hBv hBw
    nlinarith
  have hij : i ≠ j := by
    intro heq
    have he := congrArg Fin.val heq
    have hi := i.isLt
    dsimp [j] at he
    rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at he
    have hmod := congrArg (fun n : ℕ => (i.val + 1) % n) hk
    rw [hmod] at he
    have hi' : i.val < 6 := hi.trans_eq hk
    omega
  let S : Finset (Fin C.cycle.length) := Finset.univ \ {i,j}
  let ordinary := ∑ t ∈ S, C.edgeShare t
  let support := ∑ t : Fin C.cycle.length, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support t).owner
  have hcard : S.card=4 := by
    dsimp [S]
    rw [Finset.card_sdiff_of_subset
      (Finset.subset_univ ({i,j} : Finset (Fin C.cycle.length)))]
    simp [hk,hij]
  have hshareSplit : ordinary=(∑ t, C.edgeShare t)-ear := by
    dsimp [ordinary,S]
    rw [Finset.sum_sdiff_eq_sub
      (Finset.subset_univ ({i,j} : Finset (Fin C.cycle.length)))]
    simp [ear,hij]
  have harcSplit : (∑ t ∈ S, (Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support t).owner)=support-(a+b) := by
    dsimp [S]
    rw [Finset.sum_sdiff_eq_sub
      (Finset.subset_univ ({i,j} : Finset (Fin C.cycle.length)))]
    simp [support,a,b,hij]
  have hcover : 1 ≤ ordinary+ear := by
    have h := C.edge_share_sum_lower hR
    linarith
  have hordinaryLine (t : Fin C.cycle.length) :
      C.edgeShare t+(DiskCovering.N21.Lower.Classification.B14EarGrid.price : ℝ)*(Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support t).owner ≤
        (DiskCovering.N21.Lower.Classification.B14EarGrid.cF : ℝ) := by
    have hd := D.actual_arc_capacity_domain hR (C.support t).owner
    have hf := DiskCovering.N21.Lower.Classification.B14EarGrid.F_line ((Energy.Analytic.RadialStrictVoronoiCover.arc D) (C.support t).owner)
      ⟨hd.1,hd.2,by simp⟩
    linarith [C.edge_share_le_single hR t]
  have hord := Finset.sum_le_sum (fun t (_ : t ∈ S) => hordinaryLine t)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hord
  have hconst : (∑ _t ∈ S, (DiskCovering.N21.Lower.Classification.B14EarGrid.cF : ℝ)) = 4*(DiskCovering.N21.Lower.Classification.B14EarGrid.cF : ℝ) := by
    simp [hcard]
  rw [hconst,harcSplit] at hord
  change ordinary+(DiskCovering.N21.Lower.Classification.B14EarGrid.price : ℝ)*(support-(a+b)) ≤ _ at hord
  have hprice : ordinary+ear+(DiskCovering.N21.Lower.Classification.B14EarGrid.price : ℝ)*support ≤
      4*(DiskCovering.N21.Lower.Classification.B14EarGrid.cF : ℝ)+(DiskCovering.N21.Lower.Classification.B14EarGrid.cA : ℝ)+(DiskCovering.N21.Lower.Classification.B14EarGrid.cB : ℝ) := by
    nlinarith only [hord, hearPrice]
  have hsupport : 1-8*(DiskCovering.N21.Lower.Classification.B14EarGrid.A : ℝ) ≤ support := by
    have hs := C.selected_edge_arc_lower hR hfull Finset.univ
    have hcap : (boundaryArcCap : ℝ) ≤ (DiskCovering.N21.Lower.Classification.B14EarGrid.A : ℝ) := by
      norm_num [boundaryArcCap,DiskCovering.N21.Lower.Classification.B14EarGrid.A]
    have hucard : (Finset.univ : Finset (Fin C.cycle.length)).card=6 := by simp [hk]
    rw [hucard,hB] at hs
    norm_num only [Nat.reduceSub,Nat.cast_ofNat] at hs
    change 1-8*(boundaryArcCap : ℝ) ≤ support at hs
    linarith
  exact DiskCovering.N21.Lower.Classification.B14EarGrid.exclude_priced_ear ordinary ear support hcover hsupport hprice

end ActualAngularCycle
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
