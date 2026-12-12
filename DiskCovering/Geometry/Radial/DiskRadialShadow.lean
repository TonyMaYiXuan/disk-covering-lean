module

public import DiskCovering.Geometry.Radial.BoundaryIntervalCover
public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
public import DiskCovering.Geometry.Basic.CoverStability
public import DiskCovering.Geometry.Radial.SmallCarrierRadial

@[expose] public section

/-! The actual radial shadow of a disk avoiding the origin lies in one
short direction arc. This is a pointwise Euclidean theorem, followed by a
finite circle-cover budget; it supplies the geometric content of F and G. -/
namespace DiskCovering.Geometry.Radial.DiskRadialShadow
open DiskCovering.Geometry.Basic (blend cross dot length length_sq sqNorm sqNorm_nonneg vsmul vsub)
open scoped BigOperators
open DiskCovering.Geometry.UnitDiskVoronoi Wheel.RelativeBoundaryAngle Wheel.PolarChordDistance
noncomputable section

theorem ray_dot_positive {p e : Point} {R t : ℝ}
    (he : sqNorm e=1) (hR : 0 ≤ R) (houtside : R<length p) (ht : 0<t)
    (hd : sqDist (vsmul t e) p ≤ R^2) : 0<dot e p := by
  have hid : sqDist (vsmul t e) p=t^2+(length p)^2-2*t*dot e p := by
    rw [length_sq]
    have he' : e.1^2+e.2^2=1 := he
    dsimp [sqDist,vsmul,dot,sqNorm]
    nlinarith only [congrArg (fun x : ℝ => t^2*x) he']
  have hsq : R^2 < (length p)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr houtside)
      (show 0<length p+R by linarith)]
  by_contra hn
  have hp : t*dot e p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hn)
  nlinarith only [hd,hid,hsq,sq_nonneg t,hp]

theorem ray_cross_bound {p e : Point} {R t : ℝ}
    (he : sqNorm e=1) (hR : 0 ≤ R)
    (hd : sqDist (vsmul t e) p ≤ R^2) : |cross e p| ≤ R := by
  have hframe := Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq e p
  rw [he,one_mul] at hframe
  have hid : sqDist (vsmul t e) p=(t-dot e p)^2+(cross e p)^2 := by
    have he' : e.1^2+e.2^2=1 := he
    have hbase : sqDist (vsmul t e) p=t^2+sqNorm p-2*t*dot e p := by
      dsimp [sqDist,vsmul,dot,sqNorm]
      nlinarith only [congrArg (fun x : ℝ => t^2*x) he']
    rw [hbase]
    nlinarith only [hframe]
  rw [hid] at hd
  apply abs_le.mpr
  constructor <;> nlinarith only [hd,sq_nonneg (t-dot e p),hR]

theorem polar_turn {p : Point} (hp : 0<length p) :
    ∃ φ ∈ Set.Icc (0:ℝ) 1, p=vsmul (length p) (boundaryPoint φ) := by
  let u := vsmul ((length p)⁻¹) p
  have hu : sqNorm u=1 := by
    have hs := length_sq p
    unfold sqNorm at hs
    dsimp [u,vsmul,sqNorm]
    have hn := ne_of_gt hp
    field_simp [hn]
    nlinarith only [hs]
  obtain ⟨φ,hφ,hpoint⟩ := exists_boundary_turn_param hu
  refine ⟨φ,hφ,?_⟩
  rw [hpoint]
  apply Prod.ext <;> simp [u,vsmul,ne_of_gt hp]

/-- The short arc is chosen once from p, independently of all rays which
meet the disk. Thus all edges with the same guarding disk use one arc. -/
theorem exists_arc (p : Point) (R : ℝ) (hR : 0≤R) (houtside : R<length p) :
    ∃ φ ∈ Set.Icc (0:ℝ) 1, ∀ (e : Point) (t : ℝ),
      sqNorm e=1 → 0<t → sqDist (vsmul t e) p ≤ R^2 →
      ∃ u ∈ Set.Icc (φ-Real.arcsin (R/length p)/(2*Real.pi))
        (φ+Real.arcsin (R/length p)/(2*Real.pi)), boundaryPoint u=e := by
  have hp : 0<length p := lt_of_le_of_lt hR houtside
  obtain ⟨φ,hφ,hpφ⟩ := polar_turn hp
  refine ⟨φ,hφ,?_⟩
  intro e t he ht hd
  let Q : ℝ := 2*Real.pi*φ
  have hunit : unitPoint Q=boundaryPoint φ := by simp [Q,unitPoint,polarPoint,boundaryPoint]
  have hlen : length e=1 := by simp [length,he]
  have hdot := ray_dot_positive he hR houtside ht hd
  have hdotScale : dot e p=length p*dot (unitPoint Q) e := by
    conv_lhs => arg 2; rw [hpφ]
    rw [hunit]
    dsimp [dot,vsmul]
    ring
  have hprojection : 0<dot (unitPoint Q) e := by
    rw [hdotScale] at hdot
    exact (mul_pos_iff_of_pos_left hp).mp hdot
  have hcross := ray_cross_bound he hR hd
  have hcscale : cross e p= -(length p*cross (unitPoint Q) e) := by
    conv_lhs => arg 2; rw [hpφ]
    rw [hunit]
    dsimp [cross,vsmul]
    ring
  have hs : |relativeSine e Q| ≤ R/length p := by
    rw [relativeSine,hlen,div_one]
    rw [hcscale,abs_neg,abs_mul,abs_of_pos hp] at hcross
    exact (le_div_iff₀ hp).mpr (by simpa only [mul_comm] using hcross)
  have hlow := Real.arcsin_le_arcsin (abs_le.mp hs).1
  have hhigh := Real.arcsin_le_arcsin (abs_le.mp hs).2
  rw [Real.arcsin_neg] at hlow
  have hangle : -Real.arcsin (R/length p) ≤ angleLift e Q-Q ∧
      angleLift e Q-Q ≤ Real.arcsin (R/length p) := by
    dsimp [angleLift]
    constructor <;> linarith
  let u := angleLift e Q/(2*Real.pi)
  have hpi : 0<2*Real.pi := by positivity
  have huQ : 2*Real.pi*u=angleLift e Q := by dsimp [u]; field_simp [hpi.ne']
  have hud : u-φ=(angleLift e Q-Q)/(2*Real.pi) := by
    dsimp [u,Q]
    field_simp [Real.pi_ne_zero]
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · have hm := div_le_div_of_nonneg_right hangle.1 hpi.le
    rw [← hud,neg_div] at hm
    linarith
  · have hm := div_le_div_of_nonneg_right hangle.2 hpi.le
    rw [← hud] at hm
    linarith
  · have hr := angleLift_represents hprojection
    rw [hlen] at hr
    simpa only [boundaryPoint,huQ,polarPoint,one_mul] using hr.symm

theorem halfwidth_range (p : Point) (R : ℝ) (hR : 0≤R) (houtside : R<length p) :
    0 ≤ Real.arcsin (R/length p)/(2*Real.pi) ∧
      Real.arcsin (R/length p)/(2*Real.pi) ≤ 1/4 := by
  have hp : 0<length p := lt_of_le_of_lt hR houtside
  have harc0 : 0≤Real.arcsin (R/length p) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin (div_nonneg hR hp.le)
  refine ⟨div_nonneg harc0 (by positivity),?_⟩
  apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
  linarith [(Real.arcsin_mem_Icc (R/length p)).2]

/-- An arbitrary finite family of actual disks avoiding zero cannot cover
all radial directions unless its sharp short-arc budget is at least one. -/
theorem direction_budget {ι : Type*} [Fintype ι]
    (p : ι → Point) (R : ι → ℝ) (hR : ∀ i, 0≤R i)
    (houtside : ∀ i, R i<length (p i))
    (hcover : ∀ e : Point, sqNorm e=1 →
      ∃ i, ∃ t : ℝ, 0<t ∧ sqDist (vsmul t e) (p i) ≤ (R i)^2) :
    1 ≤ ∑ i, Real.arcsin (R i/length (p i))/Real.pi := by
  classical
  choose φ hφ harc using fun i => exists_arc (p i) (R i) (hR i) (houtside i)
  let w : ι → ℝ := fun i => Real.arcsin (R i/length (p i))/(2*Real.pi)
  have hbudget := DiskCovering.Geometry.Radial.FiniteIntervalCover.circle_length_budget
    (fun i => φ i-w i) (fun i => φ i+w i)
    (fun i => by
      have hw := halfwidth_range (p i) (R i) (hR i) (houtside i)
      dsimp [w]
      refine ⟨?_,?_,?_⟩ <;> linarith [(hφ i).1,(hφ i).2,hw.1,hw.2])
    (by
      intro t
      obtain ⟨i,s,hs,hd⟩ := hcover (boundaryPoint t) (boundaryPoint_sqNorm t)
      obtain ⟨u,hu,he⟩ := harc i (boundaryPoint t) s (boundaryPoint_sqNorm t) hs hd
      exact ⟨i,u,hu,he.symm⟩)
  convert hbudget using 1
  apply Finset.sum_congr rfl
  intro i _
  dsimp [w]
  field_simp [Real.pi_ne_zero]
  ring

theorem blend_in_disk {p a b : Point} {R s : ℝ}
    (hs0 : 0≤s) (hs1 : s≤1)
    (ha : sqDist a p≤R^2) (hb : sqDist b p≤R^2) :
    sqDist (blend s a b) p≤R^2 := by
  have hid : sqDist (blend s a b) p =
      s*sqDist a p+(1-s)*sqDist b p-s*(1-s)*sqDist a b := by
    dsimp [sqDist,blend]
    ring
  have h1 := mul_le_mul_of_nonneg_left ha hs0
  have h2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hs1)
  have h3 := mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs1)) (sqNorm_nonneg (vsub a b))
  change 0≤s*(1-s)*sqDist a b at h3
  rw [hid]
  linarith

/-- Convexity of a single disk contradicts a full radial edge cover when
the disk avoids zero. This handles repeated guards without an assumed
origin-in-polygon or a winding statement. -/
theorem one_disk_impossible (edges : List (Point × Point)) (p : Point) (R : ℝ)
    (hR : 0≤R) (houtside : R<length p)
    (hcover : DiskCovering.Geometry.Radial.SmallCarrierRadial.RadialCover edges)
    (hends : ∀ e ∈ edges, sqDist e.1 p≤R^2 ∧ sqDist e.2 p≤R^2) : False := by
  have hb := direction_budget (fun _ : Fin 1 => p) (fun _ => R)
    (fun _ => hR) (fun _ => houtside) (by
      intro e he
      obtain ⟨t,ht,edge,hedge,hseg⟩ := hcover e he
      obtain ⟨s,hs,hpoint⟩ := hseg
      refine ⟨0,t,ht,?_⟩
      rw [hpoint]
      exact blend_in_disk hs.1 hs.2 (hends edge hedge).1 (hends edge hedge).2)
  simp only [Fin.sum_univ_one] at hb
  have hu : Real.arcsin (R/length p)/Real.pi≤1/2 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [(Real.arcsin_mem_Icc (R/length p)).2]
  linarith

end
end DiskCovering.Geometry.Radial.DiskRadialShadow
