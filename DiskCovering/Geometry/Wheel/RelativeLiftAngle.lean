module

public import DiskCovering.Geometry.CentralPatch.DiskRayCone
public import DiskCovering.Geometry.Basic.VectorAngle

@[expose] public section

/-!
Compatibility of the actual unoriented vector angle with the explicit
half-plane angle lift. The positive scaling lemmas retain the same actual
coordinate vectors, so a normalized unit-radius disk estimate can be used
on the original segment without postulating a compatible angle selection.
-/

namespace DiskCovering.Geometry.Wheel.RelativeLiftAngle
open DiskCovering.Geometry.Basic (dot length length_nonneg length_sq sqNorm sqNorm_nonneg vsmul)

open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance
noncomputable section

theorem length_smul {a : ℝ} (ha : 0≤a) (p : Point) :
    length (vsmul a p)=a*length p := by
  have heq : length (vsmul a p)^2=(a*length p)^2 := by
    rw [mul_pow, length_sq, length_sq]
    dsimp [sqNorm,vsmul]
    ring
  have hp := length_nonneg (vsmul a p)
  have hprod := mul_nonneg ha (length_nonneg p)
  nlinarith

theorem dot_smul (a b : ℝ) (p q : Point) :
    dot (vsmul a p) (vsmul b q)=a*b*dot p q := by
  dsimp [dot,vsmul]
  ring

theorem angle_smul {a b : ℝ} {p q : Point}
    (ha : 0<a) (hb : 0<b) (hp : 0<length p) (hq : 0<length q) :
    Basic.VectorAngle.angle (vsmul a p) (vsmul b q)=Basic.VectorAngle.angle p q := by
  unfold Basic.VectorAngle.angle
  rw [length_smul ha.le, length_smul hb.le, dot_smul]
  congr 1
  field_simp [ha.ne', hb.ne', hp.ne', hq.ne']

theorem dot_phase (w p : Point) (hw : 0<length w) :
    dot w p=length w*dot (unitPoint (CentralPatch.DiskRayCone.phase w)) p := by
  have hrep := CentralPatch.DiskRayCone.phase_rep w hw
  have hx := congrArg Prod.fst hrep
  have hy := congrArg Prod.snd hrep
  change w.1=length w*Real.cos (CentralPatch.DiskRayCone.phase w) at hx
  change w.2=length w*Real.sin (CentralPatch.DiskRayCone.phase w) at hy
  dsimp [dot,unitPoint,polarPoint]
  rw [hx,hy]
  ring

/-- Any point in a disk avoiding the origin is strictly in the disk
center's forward half-plane. This includes every point of a physical edge.
-/
theorem projection_pos_of_disk {w p : Point} {R : ℝ}
    (hR : 0≤R) (hw : R<length w) (hp : sqDist p w≤R^2) :
    0<dot (unitPoint (CentralPatch.DiskRayCone.phase w)) p := by
  have hL : 0<length w := hR.trans_lt hw
  have hidentity : sqDist p w=sqNorm p+(length w)^2-2*dot w p := by
    rw [length_sq]
    dsimp [sqDist,sqNorm,dot]
    ring
  have hsq : R^2<(length w)^2 := by
    have hprod := mul_pos (sub_pos.mpr hw)
      (show 0<length w+R by linarith)
    nlinarith
  have hdot : 0<dot w p := by nlinarith [sqNorm_nonneg p]
  rw [dot_phase w p hL] at hdot
  exact (mul_pos_iff_of_pos_left hL).mp hdot

theorem angle_unit_eq_abs_lift {p : Point} {a : ℝ}
    (hp : 0<dot (unitPoint a) p) :
    Basic.VectorAngle.angle (unitPoint a) p=|angleLift p a-a| := by
  have hwindow := angleLift_mem p a
  have habs : |angleLift p a-a|≤Real.pi := by
    apply abs_le.mpr
    constructor <;> linarith [hwindow.1,hwindow.2,Real.pi_pos]
  have hcos : Real.cos (angleLift p a-a)=dot (unitPoint a) p/length p := by
    have heq : angleLift p a-a=Real.arcsin (relativeSine p a) := by
      dsimp [angleLift]
      ring
    rw [heq]
    exact relative_cos hp
  have habscos : Real.cos |angleLift p a-a|=Real.cos (angleLift p a-a) := by
    by_cases h : 0≤angleLift p a-a
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h), Real.cos_neg]
  calc
    Basic.VectorAngle.angle (unitPoint a) p =
        Real.arccos (dot (unitPoint a) p/length p) := by
      simp only [Basic.VectorAngle.angle, unitPoint_length, one_mul]
    _ = Real.arccos (Real.cos |angleLift p a-a|) := by rw [habscos,hcos]
    _ = |angleLift p a-a| := Real.arccos_cos (abs_nonneg _) habs

theorem angle_eq_abs_lift {w p : Point} (hw : 0<length w)
    (hp : 0<dot (unitPoint (CentralPatch.DiskRayCone.phase w)) p) :
    Basic.VectorAngle.angle w p=|angleLift p (CentralPatch.DiskRayCone.phase w)-CentralPatch.DiskRayCone.phase w| := by
  have hp0 := length_pos_of_projection hp
  have heq : Basic.VectorAngle.angle w p=
      Basic.VectorAngle.angle (unitPoint (CentralPatch.DiskRayCone.phase w)) p := by
    unfold Basic.VectorAngle.angle
    rw [dot_phase w p hw, unitPoint_length, one_mul]
    congr 1
    field_simp [hw.ne',hp0.ne']
  exact heq.trans (angle_unit_eq_abs_lift hp)

theorem angle_eq_abs_lift_of_disk {w p : Point} {R : ℝ}
    (hR : 0≤R) (hw : R<length w) (hp : sqDist p w≤R^2) :
    Basic.VectorAngle.angle w p=|angleLift p (CentralPatch.DiskRayCone.phase w)-CentralPatch.DiskRayCone.phase w| :=
  angle_eq_abs_lift (hR.trans_lt hw) (projection_pos_of_disk hR hw hp)


end
end DiskCovering.Geometry.Wheel.RelativeLiftAngle
