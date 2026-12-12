module

public import DiskCovering.N29.Lower.B18.Support
public import DiskCovering.Geometry.Basic.SignedAngle
meta import DiskCovering.N29.Lower.B18.Support

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (shell shell_lower)
open Geometry.Basic (cross dot dot_self length length_sq length_vsub_triangle sqNorm unitDisk_iff vsmul)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section

def radial (p : Point) := (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*length p
def anchor (p : Point) := vsmul ((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)/length p) p
def turn (w : Fin 9→Point) (i : Fin 9) := Geometry.Basic.SignedAngle.value (w i) (w (finRotate 9 i))
def step (v : ℝ) := Real.arcsin (1/(v-1))
def angleCap (same : Bool) : ℚ := if same then 578/1000 else 8192/10000

theorem ray {p z : Point} {r : ℝ} (hr : 0≤r) (far : r<length z) (hit : sqDist p z≤r^2) :
    |Geometry.Basic.SignedAngle.value p z|≤Real.arcsin (r/length z) := by
  have zp := hr.trans_lt far
  have pp := Geometry.Rod.AngularWitness.endpoint_length_pos hr far hit
  have prod := mul_pos pp zp
  have proj := Geometry.Rod.AngularWitness.rod_projection hr far hit
  rw [Geometry.Basic.VectorAngle.gram p z] at proj
  rw [Geometry.Basic.SignedAngle.abs_value]
  by_contra! bad
  have hc := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arcsin_nonneg.mpr (div_nonneg hr zp.le)) (angle_mem_Icc _ _).2 bad
  exact (not_lt_of_ge proj) (mul_lt_mul_of_pos_left hc prod)

private theorem principal {n m : ℕ} {d : Fin n→Point} {v : Fin m→Fin n} {a : Lifts m}
    (G : NineGeometry d v a) (pos : ∀ i,0<length (d (v i))) (i : Fin m) (short : |(a i).val|≤82/100) :
    Geometry.Basic.SignedAngle.value (d (v i)) (d (v (finRotate m i)))=(a i).val := by
  let A := Geometry.Basic.SignedAngle.value (d (v i)) (d (v (finRotate m i)))
  have hA : |A|=|(a i).val| := (Geometry.Basic.SignedAngle.abs_value _ _).trans (lift_angle G pos i).symm
  have hsin : Real.sin A=Real.sin (a i).val := mul_left_cancel₀ (mul_pos (pos i) (pos _)).ne'
    ((Geometry.Basic.SignedAngle.cross_value _ _).symm.trans (G.2.1 i))
  have bounds {t : ℝ} (h : |t|≤82/100) : t∈Set.Icc (-(Real.pi/2)) (Real.pi/2) := by
    rcases abs_le.mp h with ⟨lo,hi⟩; constructor <;> linarith [Real.pi_gt_three]
  exact Real.strictMonoOn_sin.injOn (bounds (hA.trans_le short)) (bounds short) hsin

theorem anchor_leg {w : Point} (hw : 0<length w) :
    sqDist (vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) w) (anchor w)=((DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-radial w)^2 := by
  have e (a b : ℝ) : sqDist (vsmul a w) (vsmul b w)=(a-b)^2*length w^2 := by
    rw [length_sq]; dsimp [vsmul,sqDist,sqNorm]; ring
  unfold anchor radial
  rw [e]; field_simp [hw.ne']; ring

theorem anchor_lengths {w : Point} (hw : 0<length w) : length (anchor w)=(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) := by
  unfold anchor
  rw [length_vsmul_nonneg _ _ (div_nonneg (by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]) hw.le),div_mul_cancel₀ _ hw.ne']

theorem anchor_angles {p z : Point} (hp : 0<length p) (hz : 0<length z) :
    dot (anchor p) (anchor z)=(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)^2*Real.cos (Geometry.Basic.SignedAngle.value p z) ∧
    cross (anchor p) (anchor z)=(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)^2*Real.sin (Geometry.Basic.SignedAngle.value p z) := by
  have g (a b : ℝ) : dot (vsmul a p) (vsmul b z)=a*b*dot p z := by dsimp [vsmul,dot]; ring
  have c (a b : ℝ) : cross (vsmul a p) (vsmul b z)=a*b*cross p z := by dsimp [vsmul,cross]; ring
  unfold anchor
  rw [g,c,Geometry.Basic.SignedAngle.cross_value,Geometry.Basic.SignedAngle.gram_value]
  constructor <;> field_simp [hp.ne',hz.ne']

/-- The nine anchors are obtained from the very same nine actual exterior
face witnesses. Both changes of the shell walk preserve the signed sum
by strict common half-planes, even if some original turns are negative. -/
def PhysicalPorts {n : ℕ} (d : Fin n→Point) (r : ℝ) (v o : Fin 9→Fin n) : Prop :=
  ∃ w : Fin 9→Point,(∑ i,turn w i)=2*Real.pi ∧ ∀ i,
      inUnitDisk (w i) ∧ sqDist (d (v i)) (w i)≤r^2 ∧ sqDist (d (v (finRotate 9 i))) (w i)≤r^2 ∧
      sqDist (d (o i)) (w i)≤r^2 ∧ 0<length (w i) ∧
      (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) ∧
      sqDist (vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (w i)) (anchor (w i))≤(1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-radial (d (o i)))^2 ∧
      |turn w i|≤step (radial (d (o i)))+step (radial (d (o (finRotate 9 i)))) ∧
      |turn w i|≤(angleCap (decide (o i=o (finRotate 9 i))):ℝ)

theorem original_ports {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) :
    PhysicalPorts d r v o := by
  let next := finRotate 9
  let s := fun i => d (v i)
  let y := fun i => d (o i)
  let q : ℝ := DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q
  have hr := cover_radius_pos L.covering
  have hq : 0<q := by norm_num [q,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]
  have qr : q*r≤1 := ((lt_div_iff₀ hr).mp (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.scaled_target hr hu)).le
  have small : r<2/9 := hu.trans_lt (by norm_num [Root.cap])
  have shell (i) : 1-3*r≤length (s i) := shell_lower D L.covering W
    (P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
  have near (i) : r<length (s i) := by linarith [shell i]
  have pos (i) := hr.trans (near i)
  have outer (i) := DiskCovering.N29.Lower.Classification.NineDisk.far hr.le (o i) (W.positive_touch (P.2.2.1 i))
  have lo (i) : q-1≤radial (y i) := by
    unfold radial; dsimp [y]; nlinarith only [mul_le_mul_of_nonneg_left (outer i) hq.le,qr]
  have hi (i) : radial (y i)≤q := by
    have hh : length (y i)≤1 := by nlinarith [length_sq (y i),(unitDisk_iff _).mp (L.inside (o i))]
    simpa only [radial,mul_one] using mul_le_mul_of_nonneg_left hh hq.le
  have source (i) : ∃ w,inUnitDisk w ∧ sqDist (s i) w≤r^2 ∧ sqDist (s (next i)) w≤r^2 ∧ sqDist (y i) w≤r^2 := by
    obtain ⟨w,hw,legs⟩ := D.face_rods L.covering (P.2.2.2 i)
    have hnext : next i = i + 1 := by simp [next]
    exact ⟨w,hw,(legs _ (by simp)).1,(legs _ (by simp [hnext])).1,(legs _ (by simp)).1⟩
  choose w inp sL sR oL using source
  have reach (i) : length (y i)≤r+length (w i) := by
    have h := length_vsub_triangle (y i) (w i) (0,0)
    rw [length_vsub_zero,length_vsub_zero] at h
    linarith only [h,length_le_radius_of_sqDist_le hr.le (oL i)]
  have far (i) : r<length (w i) := by have hh := outer i; change 1-r≤length (y i) at hh; linarith [reach i]
  have proj (i) : r/length (w i)≤1/(radial (y i)-1) := by
    have f : 0<radial (y i)-1 := by have h := lo i; norm_num [q,DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q] at h; linarith
    apply (div_le_div_iff₀ (hr.trans (far i)) f).mpr
    have h := mul_le_mul_of_nonneg_left (reach i) hq.le
    have z : radial (y i)-1≤q*length (w i) := by dsimp [radial]; nlinarith only [h,qr]
    nlinarith only [mul_le_mul_of_nonneg_left z hr.le,mul_le_mul_of_nonneg_right qr (hr.trans (far i)).le]
  let left (i) := Geometry.Basic.SignedAngle.value (s i) (w i)
  let right (i) := Geometry.Basic.SignedAngle.value (w i) (s (next i))
  have addS (i) : left i+right i=(a i).val := by
    apply (Geometry.Basic.SignedAngle.value_add_of_halfPlane (w:=w i) (Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (near i)
      (by rw [sqDist_swap]; exact sL i)) (by rw [dot_self,←length_sq]; exact sq_pos_of_pos (hr.trans (far i))) (Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le
      (near _) (by rw [sqDist_swap]; exact sR i))).trans
    exact principal G pos i (step_limit (D:=D) L W hu P G pos i)
  have addW (i) : right i+left (next i)=turn w i := Geometry.Basic.SignedAngle.value_add_of_halfPlane (w:=s (next i))
    (Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (far i) (sR i))
    (by rw [dot_self,←length_sq]; exact sq_pos_of_pos (pos _))
    (Geometry.Basic.SignedAngle.dot_pos_of_common_disk hr.le (far _) (sL (next i)))
  have leftCap (i) : |left i|≤step (radial (y i)) := (ray hr.le (far i) (sL i)).trans (Real.arcsin_le_arcsin (proj i))
  have rightCap (i) : |right i|≤step (radial (y i)) := by
    change |Geometry.Basic.SignedAngle.value _ _|≤_
    rw [Geometry.Basic.SignedAngle.abs_value,angle_symm,←Geometry.Basic.SignedAngle.abs_value]
    exact (ray hr.le (far i) (sR i)).trans (Real.arcsin_le_arcsin (proj i))
  refine ⟨w,?_,fun i => ?_⟩
  · have eqn := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => addS i)
    simp only [Finset.sum_add_distrib] at eqn
    simp_rw [←addW]; rw [Finset.sum_add_distrib,Equiv.sum_comp next left,add_comm,eqn,G.1]
  · have top (i) : step (radial (y i))≤4096/10000 := by
      have h := Exact.Interval.InverseTrigUpper.asin_sound DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.fixed_angles.1 (x:=1/(radial (y i)-1)) (by
        push_cast; apply one_div_le_one_div_of_le (by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q]) (by linarith [lo i]))
      norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.stepHalf] at h
      unfold step
      rw [one_div]
      linarith
    have stepSum : |turn w i|≤step (radial (y i))+step (radial (y (next i))) := by
      rw [←addW]; exact (abs_add_le _ _).trans (add_le_add (rightCap i) (leftCap _))
    refine ⟨inp i,sL i,sR i,oL i,hr.trans (far i),lo i,hi i,?_,stepSum,?_⟩
    · rw [anchor_leg (hr.trans (far i))]
      apply pow_le_pow_left₀ _ _ 2
      · have h : length (w i)≤1 := by nlinarith [length_sq (w i),(unitDisk_iff _).mp (inp i)]
        unfold radial; nlinarith only [mul_le_mul_of_nonneg_left h hq.le]
      · unfold radial; nlinarith only [mul_le_mul_of_nonneg_left (reach i) hq.le,qr]
    · by_cases same : o i=o (next i)
      · have yfar : r<length (y i) := by have h := outer i; change 1-r≤length (y i) at h; linarith
        have hit : sqDist (w (next i)) (y i)≤r^2 := by rw [sqDist_swap,show y i=y (next i) by exact congrArg d same]; exact oL _
        have h := Geometry.Rod.AngularWitness.common_witness_angle hr.le yfar (by rw [sqDist_swap]; exact oL i) hit
        have rat : r/length (y i)≤((1/(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1):ℚ):ℝ) := by
          push_cast; apply (div_le_div_iff₀ (hr.trans yfar) (by norm_num [DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q])).mpr
          have base := outer i; change 1-r≤length (y i) at base; nlinarith only [base,qr]
        have cc := Exact.Interval.InverseTrigUpper.asin_sound (upper:=1/(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q-1)) (angle:=289/1000) (by native_decide) rat
        change |Geometry.Basic.SignedAngle.value _ _|≤(angleCap (decide (o i=o (next i))):ℝ)
        simp only [same,decide_true,angleCap,ite_true,Geometry.Basic.SignedAngle.abs_value]
        push_cast at cc ⊢; linarith only [cc,h]
      · change _≤(angleCap (decide (o i=o (next i))):ℝ)
        simp [same,angleCap]; linarith only [stepSum,top i,top (next i)]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports
