module

public import DiskCovering.N22.Lower.Classification.GeneralMarkedVertex
public import DiskCovering.N22.Lower.Classification.ActualRadialResources
public import DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives
public import DiskCovering.N22.Lower.Geometry.FiniteBoundaryArcCapacity
meta import DiskCovering.N22.Lower.Classification.GeneralMarkedVertex
meta import DiskCovering.N22.Lower.Classification.ActualRadialResources
meta import DiskCovering.N22.Lower.Residual.Compact.RectanglePrimitives
meta import DiskCovering.N22.Lower.Geometry.FiniteBoundaryArcCapacity

@[expose] public section

/-! The common disk of a true owner fan.  Membership is witnessed by
actual Voronoi faces, and the packed intervals are the original boundary
responsibility arcs. The selected owners need not form one circular block. -/

namespace DiskCovering.N22.Lower.Classification
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Radial.BoundaryArcCapacity
open DiskCovering.N22.Lower.Geometry.FiniteBoundaryArcCapacity
open scoped BigOperators
noncomputable section

def fanArcCap : ℚ := 27468083/100000000
def fanAtTwoCap : ℚ := 266038089/1000000000

theorem fan_sine_check :
    3*Residual.ScalarPointCertificate.rationalU≤
      (Residual.Compact.RectanglePrimitives.sine fanArcCap).lo := by native_decide

theorem fan_at_two_cosine_check :
    (Residual.Compact.RectanglePrimitives.cosine fanAtTwoCap).hi≤
      (1-5*Residual.ScalarPointCertificate.rationalU^2)/
        (4*Residual.ScalarPointCertificate.rationalU) := by native_decide

theorem asin_three_U_le_fanArcCap : Real.arcsin (3*DiskCovering.N22.Lower.Residual.U)/Real.pi≤(fanArcCap:ℝ) := by
  apply Residual.Compact.RectanglePrimitives.asin_upper
    (by norm_num [fanArcCap]) (by norm_num [DiskCovering.N22.Lower.Residual.U])
  have hh : (3:ℝ)*(Residual.ScalarPointCertificate.rationalU:ℝ)≤
      ((Residual.Compact.RectanglePrimitives.sine fanArcCap).lo:ℝ) := by
    exact_mod_cast fan_sine_check
  simpa [Residual.ScalarPointCertificate.rationalU,DiskCovering.N22.Lower.Residual.U] using hh

theorem fanAtTwo_cosine_le :
    Real.cos (Real.pi*(fanAtTwoCap:ℝ))≤(1-5*DiskCovering.N22.Lower.Residual.U^2)/(4*DiskCovering.N22.Lower.Residual.U) := by
  have hc := (Residual.Compact.RectanglePrimitives.cosine_sound fanAtTwoCap
    (by norm_num [fanAtTwoCap])).2
  have hh : ((Residual.Compact.RectanglePrimitives.cosine fanAtTwoCap).hi:ℝ)≤
      (1-5*DiskCovering.N22.Lower.Residual.U^2)/(4*DiskCovering.N22.Lower.Residual.U) := by
    have h : ((Residual.Compact.RectanglePrimitives.cosine fanAtTwoCap).hi:ℝ)≤
        (1-5*(Residual.ScalarPointCertificate.rationalU:ℝ)^2)/
          (4*(Residual.ScalarPointCertificate.rationalU:ℝ)) := by
      exact_mod_cast fan_at_two_cosine_check
    simpa [Residual.ScalarPointCertificate.rationalU,DiskCovering.N22.Lower.Residual.U] using h
  exact hc.trans hh

namespace StrictVoronoiCover

variable (D : StrictVoronoiCover)

def OwnerFanAt (x : Fin D.m) (S : Finset (Fin D.B)) : Prop :=
  ∀ o∈S,∃ f : D.Face,x∈f.val ∧ D.boundary.owner o∈f.val

def boundaryLoAngle (o : Fin D.B) : ℝ := 2*Real.pi*D.boundary.turns o.castSucc
def boundaryHiAngle (o : Fin D.B) : ℝ := 2*Real.pi*D.boundary.turns o.succ

theorem boundary_angle_difference (o : Fin D.B) :
    D.boundaryHiAngle o-D.boundaryLoAngle o=2*Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  dsimp [boundaryHiAngle,boundaryLoAngle,Energy.Analytic.RadialStrictVoronoiCover.arc]
  ring

theorem boundary_angle_order (o : Fin D.B) : D.boundaryLoAngle o≤D.boundaryHiAngle o := by
  have h := (Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) o
  have he := D.boundary_angle_difference o
  nlinarith [Real.pi_pos]

theorem boundary_angle_short (o : Fin D.B) :
    D.boundaryHiAngle o-D.boundaryLoAngle o≤Real.pi/3 := by
  have h := D.halfArc_lt_pi_div_six o
  rw [(Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)] at h
  rw [D.boundary_angle_difference]
  linarith

theorem unitPoint_boundary_div (_D : StrictVoronoiCover) (a : ℝ) : unitPoint a=boundaryPoint (a/(2*Real.pi)) := by
  have he : 2*Real.pi*(a/(2*Real.pi))=a := by field_simp [Real.pi_ne_zero]
  simp [unitPoint,polarPoint,boundaryPoint,he]

theorem boundary_angle_disjoint {i j : Fin D.B} (hij : i≠j) :
    CircleInteriorsDisjoint (D.boundaryLoAngle i) (D.boundaryHiAngle i)
      (D.boundaryLoAngle j) (D.boundaryHiAngle j) := by
  intro u hu v hv heq
  have hpos : 0<2*Real.pi := by positivity
  have hu' : u/(2*Real.pi)∈Set.Ioo (D.boundary.turns i.castSucc) (D.boundary.turns i.succ) := by
    constructor
    · apply (lt_div_iff₀ hpos).mpr
      simpa only [boundaryLoAngle,mul_comm] using hu.1
    · apply (div_lt_iff₀ hpos).mpr
      simpa only [boundaryHiAngle,mul_comm] using hu.2
  have hv' : v/(2*Real.pi)∈Set.Ioo (D.boundary.turns j.castSucc) (D.boundary.turns j.succ) := by
    constructor
    · apply (lt_div_iff₀ hpos).mpr
      simpa only [boundaryLoAngle,mul_comm] using hv.1
    · apply (div_lt_iff₀ hpos).mpr
      simpa only [boundaryHiAngle,mul_comm] using hv.2
  exact D.open_arcs_disjoint hij hu' hv'
    ((D.unitPoint_boundary_div u).symm.trans (heq.trans (D.unitPoint_boundary_div v)))

theorem ownerFan_neighbor_length {x : Fin D.m} {S : Finset (Fin D.B)}
    (hfan : D.OwnerFanAt x S) {o : Fin D.B} (ho : o∈S) :
    length (vsub (D.center x) (D.center (D.boundary.owner o)))≤2*DiskCovering.N22.Lower.Residual.U := by
  obtain ⟨f,hx,hO⟩ := hfan o ho
  have hswap (p q : Point) : sqDist p q=sqDist q p := by dsimp [sqDist]; ring
  have hx' : sqDist (D.center x) (D.witness f)≤D.rho^2 := by
    rw [hswap]
    exact D.witness_rods f hx
  have ho' : sqDist (D.center (D.boundary.owner o)) (D.witness f)≤D.rho^2 := by
    rw [hswap]
    exact D.witness_rods f hO
  have hdist := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hx' ho'
  have hl : length (vsub (D.center x) (D.center (D.boundary.owner o)))≤2*D.rho := by
    apply length_le_of_sq_le (by linarith [D.radius_nonneg])
    change sqDist (D.center x) (D.center (D.boundary.owner o)) ≤ (2*D.rho)^2
    nlinarith only [hdist]
  linarith [D.rho_lt_U]

theorem ownerFan_pin_distances {x : Fin D.m} {S : Finset (Fin D.B)}
    (hfan : D.OwnerFanAt x S) {o : Fin D.B} (ho : o∈S) :
    sqDist (D.center x) (unitPoint (D.boundaryLoAngle o))≤9*DiskCovering.N22.Lower.Residual.U^2 ∧
      sqDist (D.center x) (unitPoint (D.boundaryHiAngle o))≤9*DiskCovering.N22.Lower.Residual.U^2 := by
  have hU : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hneighbor := D.ownerFan_neighbor_length hfan ho
  have hrod := D.anchor_rods o
  have hu (t : ℝ) (hpin : sqDist (boundaryPoint t) (D.center (D.boundary.owner o))≤D.rho^2) :
      sqDist (D.center x) (boundaryPoint t)≤9*DiskCovering.N22.Lower.Residual.U^2 := by
    have hp := length_le_of_sq_le (p := vsub (boundaryPoint t) (D.center (D.boundary.owner o)))
      D.radius_nonneg hpin
    have ht := length_vsub_triangle (D.center x) (D.center (D.boundary.owner o)) (boundaryPoint t)
    rw [length_vsub_swap (D.center (D.boundary.owner o)) (boundaryPoint t)] at ht
    have hlen : length (vsub (D.center x) (boundaryPoint t))≤3*DiskCovering.N22.Lower.Residual.U := by
      linarith [D.rho_lt_U]
    have hn := length_nonneg (vsub (D.center x) (boundaryPoint t))
    have hs := length_sq (vsub (D.center x) (boundaryPoint t))
    change length (vsub (D.center x) (boundaryPoint t))^2=sqDist (D.center x) (boundaryPoint t) at hs
    nlinarith
  constructor
  · simpa [boundaryLoAngle,unitPoint,polarPoint,boundaryPoint] using
      hu (D.boundary.turns o.castSucc) hrod.1
  · simpa [boundaryHiAngle,unitPoint,polarPoint,boundaryPoint] using
      hu (D.boundary.turns o.succ) hrod.2

theorem owner_fan_arc_sum_le {x : Fin D.m} {S : Finset (Fin D.B)}
    (hx : 0<length (D.center x)) (hfan : D.OwnerFanAt x S) :
    (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(fanArcCap:ℝ) := by
  have h := finite_arc_lengths_le S D.boundaryLoAngle D.boundaryHiAngle hx
    (r := (3/2)*DiskCovering.N22.Lower.Residual.U) (by norm_num [DiskCovering.N22.Lower.Residual.U]) (by norm_num [DiskCovering.N22.Lower.Residual.U])
    (fun o _ => D.boundary_angle_order o) (fun o _ => D.boundary_angle_short o)
    (fun o ho => by nlinarith [(D.ownerFan_pin_distances hfan ho).1])
    (fun o ho => by nlinarith [(D.ownerFan_pin_distances hfan ho).2])
    (fun i _ j _ hij => D.boundary_angle_disjoint hij)
  have heq : (∑ o∈S,(D.boundaryHiAngle o-D.boundaryLoAngle o))=
      2*Real.pi*(∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    simp only [D.boundary_angle_difference,Finset.mul_sum]
  rw [heq] at h
  have hb : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤Real.arcsin (3*DiskCovering.N22.Lower.Residual.U)/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    have ht : 2*((3/2:ℝ)*DiskCovering.N22.Lower.Residual.U)=3*DiskCovering.N22.Lower.Residual.U := by ring
    rw [ht] at h
    nlinarith
  exact hb.trans asin_three_U_le_fanArcCap

private theorem cosine_bound_at_small_center {p : Point} {φ θ : ℝ}
    (hp : 0<length p) (hp2 : length p≤2*DiskCovering.N22.Lower.Residual.U)
    (hrep : p=polarPoint (length p) φ)
    (hd : sqDist p (unitPoint θ)≤9*DiskCovering.N22.Lower.Residual.U^2) :
    (1-5*DiskCovering.N22.Lower.Residual.U^2)/(4*DiskCovering.N22.Lower.Residual.U)≤Real.cos (θ-φ) := by
  have hU : 0<DiskCovering.N22.Lower.Residual.U := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hU13 : 13*DiskCovering.N22.Lower.Residual.U^2<1 := by norm_num [DiskCovering.N22.Lower.Residual.U]
  have hdot : dot p (unitPoint θ)=length p*Real.cos (θ-φ) := by
    have h := dot_polarPoint (length p) 1 φ θ
    rw [← hrep] at h
    simpa only [unitPoint,mul_one] using h
  have hid : sqDist p (unitPoint θ)=length p^2+1-2*length p*Real.cos (θ-φ) := by
    rw [sqDist_eq,unitPoint_sqNorm,← length_sq p,hdot]
    ring
  rw [hid] at hd
  have hfactor : 0≤(2*DiskCovering.N22.Lower.Residual.U-length p)*(2-18*DiskCovering.N22.Lower.Residual.U^2-4*DiskCovering.N22.Lower.Residual.U*length p) := by
    apply mul_nonneg (by linarith)
    nlinarith
  have hscaled := mul_le_mul_of_nonneg_left hd (by positivity : 0≤2*DiskCovering.N22.Lower.Residual.U)
  have hmul : length p*(1-5*DiskCovering.N22.Lower.Residual.U^2)≤
      length p*(4*DiskCovering.N22.Lower.Residual.U*Real.cos (θ-φ)) := by nlinarith
  have hcancel := (mul_le_mul_iff_right₀ hp).mp hmul
  exact (div_le_iff₀ (by positivity : 0<4*DiskCovering.N22.Lower.Residual.U)).mpr (by nlinarith)

theorem owner_fan_arc_sum_le_at_two {x : Fin D.m} {S : Finset (Fin D.B)}
    (hx : 0<length (D.center x)) (hx2 : length (D.center x)≤2*DiskCovering.N22.Lower.Residual.U)
    (hfan : D.OwnerFanAt x S) : (∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤(fanAtTwoCap:ℝ) := by
  have hrod (o : Fin D.B) (ho : o∈S) := D.ownerFan_pin_distances hfan ho
  have hrep (o : Fin D.B) (ho : o∈S) :
      D.center x=polarPoint (length (D.center x)) (angleLift (D.center x) (D.boundaryLoAngle o)) := by
    apply angleLift_represents
    apply projection_pos_of_close (r := (3/2)*DiskCovering.N22.Lower.Residual.U)
      (by norm_num [DiskCovering.N22.Lower.Residual.U]) (by norm_num [DiskCovering.N22.Lower.Residual.U])
    nlinarith [(hrod o ho).1]
  have h := finite_arc_lengths_le_of_cos S D.boundaryLoAngle D.boundaryHiAngle hx
    (r := (3/2)*DiskCovering.N22.Lower.Residual.U) (β := Real.pi*(fanAtTwoCap:ℝ))
    (by norm_num [DiskCovering.N22.Lower.Residual.U]) (by norm_num [DiskCovering.N22.Lower.Residual.U])
    (mul_nonneg Real.pi_pos.le (by norm_num [fanAtTwoCap]))
    (by norm_num [fanAtTwoCap]; nlinarith [Real.pi_pos])
    (fun o _ => D.boundary_angle_order o) (fun o _ => D.boundary_angle_short o)
    (fun o ho => by nlinarith [(hrod o ho).1])
    (fun o ho => by nlinarith [(hrod o ho).2])
    (fun o ho => fanAtTwo_cosine_le.trans
      (cosine_bound_at_small_center hx hx2 (hrep o ho) (hrod o ho).1))
    (fun o ho => fanAtTwo_cosine_le.trans
      (cosine_bound_at_small_center hx hx2 (hrep o ho) (hrod o ho).2))
    (fun i _ j _ hij => D.boundary_angle_disjoint hij)
  have heq : (∑ o∈S,(D.boundaryHiAngle o-D.boundaryLoAngle o))=
      2*Real.pi*(∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o) := by
    simp only [D.boundary_angle_difference,Finset.mul_sum]
  rw [heq] at h
  nlinarith [Real.pi_pos]

theorem complement_arc_bound (S : Finset (Fin D.B)) :
    (∑ o∈Finset.univ\S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o)≤((D.B-S.card:ℕ):ℝ)*DiskCovering.N22.Lower.Residual.arcCap := by
  calc
    _ ≤ ∑ _o∈Finset.univ\S,DiskCovering.N22.Lower.Residual.arcCap := by
      apply Finset.sum_le_sum
      intro o _
      simpa [DiskCovering.N22.Lower.Residual.arcCap,boundaryArcCap] using (D.arc_lt_cap o).le
    _ = _ := by
      rw [Finset.sum_const,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp

theorem fan_selected_arc_lower (S : Finset (Fin D.B)) :
    1-((D.B-S.card:ℕ):ℝ)*DiskCovering.N22.Lower.Residual.arcCap≤∑ o∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) o := by
  have h := D.complement_arc_bound S
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ _),(Energy.Analytic.RadialStrictVoronoiCover.arc_sum D)] at h
  linarith

theorem large_owner_fan_impossible (_hB : D.B=13 ∨ D.B=14)
    {x : Fin D.m} {S : Finset (Fin D.B)}
    (hx : 0<length (D.center x)) (hfan : D.OwnerFanAt x S) (hcard : 8+S.card≥D.B) : False := by
  have hlow := D.fan_selected_arc_lower S
  have hhigh := D.owner_fan_arc_sum_le hx hfan
  have hrest : D.B-S.card≤8 := by omega
  have hrestR : ((D.B-S.card:ℕ):ℝ)≤8 := by exact_mod_cast hrest
  have hmul := mul_le_mul_of_nonneg_right hrestR
    (show 0≤DiskCovering.N22.Lower.Residual.arcCap by norm_num [DiskCovering.N22.Lower.Residual.arcCap])
  norm_num [DiskCovering.N22.Lower.Residual.arcCap,fanArcCap] at hhigh hlow hmul
  linarith

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

theorem d1_five_owner_fan_impossible (hB : D.B=13) (i : Fin C.cycle.length)
    (S : Finset (Fin D.B)) (hcard : 5≤S.card)
    (hfan : D.OwnerFanAt (C.cycle.vertex i) S) : False :=
  D.large_owner_fan_impossible (Or.inl hB) (C.vertex_length_pos i) hfan (by omega)

theorem d3_six_owner_fan_impossible (hB : D.B=14) (i : Fin C.cycle.length)
    (S : Finset (Fin D.B)) (hcard : 6≤S.card)
    (hfan : D.OwnerFanAt (C.cycle.vertex i) S) : False :=
  D.large_owner_fan_impossible (Or.inr hB) (C.vertex_length_pos i) hfan (by omega)

theorem d1_four_owner_fan_vertex_far (hB : D.B=13) (i : Fin C.cycle.length)
    (S : Finset (Fin D.B)) (hcard : S.card=4)
    (hfan : D.OwnerFanAt (C.cycle.vertex i) S) :
    2*DiskCovering.N22.Lower.Residual.U<length (C.edgeStart i) := by
  by_contra! hsmall
  have hlo := D.fan_selected_arc_lower S
  have hhi := D.owner_fan_arc_sum_le_at_two (C.vertex_length_pos i) hsmall hfan
  have hsub : D.B - S.card = 9 := by omega
  rw [hsub] at hlo
  norm_num [DiskCovering.N22.Lower.Residual.arcCap,fanAtTwoCap] at hlo hhi
  linarith

end ActualAngularCycle
end StrictVoronoiCover


end
end DiskCovering.N22.Lower.Classification
