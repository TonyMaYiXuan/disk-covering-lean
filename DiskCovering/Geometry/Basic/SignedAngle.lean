module

public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
The principal signed angle of actual nonzero planar vectors.  A common open
half-plane supplies compatible real lifts, proved by the arctangent branch.
In particular three centers outside the origin disk, with one common disk
witness, have EXACT zero total signed turn.  This does not assume a winding
number or infer zero from separate absolute angle estimates.
-/

namespace DiskCovering.Geometry.Basic.SignedAngle

open DiskCovering.Geometry.Basic.VectorAngle Wheel.PolarChordDistance FiniteComplex.FiniteSectorPacking
noncomputable section

def value (p q : Point) : ℝ :=
  if 0≤cross p q then angle p q else -angle p q
def turn (p q : Point) : ℝ := value p q/(2*Real.pi)

theorem abs_value (p q : Point) : |value p q|=angle p q := by
  unfold value
  split_ifs <;> simp [abs_of_nonneg (angle_mem_Icc p q).1]

theorem abs_turn (p q : Point) : |turn p q|=angle p q/(2*Real.pi) := by
  rw [turn,abs_div,abs_value,abs_of_pos (by positivity : 0<2*Real.pi)]

theorem cos_value (p q : Point) : Real.cos (value p q)=Real.cos (angle p q) := by
  unfold value
  split_ifs <;> simp only [Real.cos_neg]

theorem gram_value (p q : Point) :
    dot p q=length p*length q*Real.cos (value p q) := by
  rw [cos_value]
  exact gram p q

theorem cross_value (p q : Point) :
    cross p q=length p*length q*Real.sin (value p q) := by
  unfold value
  split_ifs with h
  · exact cross_eq_of_nonneg h
  · rw [Real.sin_neg]
    have hh:=cross_eq_of_nonpos (le_of_not_ge h)
    nlinarith

/-- The physical second endpoint is recovered by the principal SIGNED
angle, including negative turns.  No chosen argument of q is supplied. -/
theorem second_endpoint_phase {p q : Point} {a : ℝ}
    (hp : 0<length p) (hrep : p=polarPoint (length p) a) :
    q=polarPoint (length q) (a+value p q) := by
  have hx : sqNorm p*q.1=dot p q*p.1-cross p q*p.2 := by
    dsimp [sqNorm,dot,cross]
    ring
  have hy : sqNorm p*q.2=dot p q*p.2+cross p q*p.1 := by
    dsimp [sqNorm,dot,cross]
    ring
  have hpx : p.1=length p*Real.cos a := congrArg Prod.fst hrep
  have hpy : p.2=length p*Real.sin a := congrArg Prod.snd hrep
  apply Prod.ext
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    calc
      _ = dot p q*p.1-cross p q*p.2 := by simpa only [length_sq] using hx
      _ = _ := by
        rw [gram_value,cross_value,hpx,hpy]
        simp only [polarPoint,Real.cos_add]
        ring
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
    calc
      _ = dot p q*p.2+cross p q*p.1 := by simpa only [length_sq] using hy
      _ = _ := by
        rw [gram_value,cross_value,hpx,hpy]
        simp only [polarPoint,Real.sin_add]
        ring

theorem rotation_dot (q : Rotation) (p v : Point) :
    dot (q.apply p) (q.apply v)=dot p v := by
  have hh := congrArg (fun z : ℝ => z*dot p v) q.unit
  dsimp [DiskCovering.Geometry.Basic.Rotation.apply,dot] at *
  nlinarith

theorem rotation_cross (q : Rotation) (p v : Point) :
    cross (q.apply p) (q.apply v)=cross p v := by
  have hh := congrArg (fun z : ℝ => z*cross p v) q.unit
  dsimp [DiskCovering.Geometry.Basic.Rotation.apply,cross] at *
  nlinarith

theorem rotation_angle (q : Rotation) (p v : Point) :
    angle (q.apply p) (q.apply v)=angle p v := by
  simp only [angle,rotation_dot,length,q.sqNorm_apply]

theorem rotation_value (q : Rotation) (p v : Point) :
    value (q.apply p) (q.apply v)=value p v := by
  simp only [value,rotation_cross,rotation_angle]

def axisPhase (p : Point) : ℝ := Real.arctan (p.2/p.1)

theorem axisPhase_mem (p : Point) :
    axisPhase p∈Set.Ioo (-(Real.pi/2)) (Real.pi/2) :=
  ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩

theorem axisPhase_rep {p : Point} (hp : 0<p.1) :
    p=polarPoint (length p) (axisPhase p) := by
  have hlen : 0<length p := by
    apply Real.sqrt_pos.mpr
    dsimp [sqNorm]
    nlinarith [sq_nonneg p.2]
  have hnorm := length_sq p
  have hroot : Real.sqrt (1+(p.2/p.1)^2)=length p/p.1 := by
    have hs := Real.sq_sqrt (by positivity : 0≤1+(p.2/p.1)^2)
    have he : (length p/p.1)^2=1+(p.2/p.1)^2 := by
      field_simp [hp.ne']
      dsimp [sqNorm] at hnorm
      nlinarith
    have hr := Real.sqrt_nonneg (1+(p.2/p.1)^2)
    have hpq := div_pos hlen hp
    nlinarith
  apply Prod.ext
  · simp only [polarPoint,axisPhase,Real.cos_arctan,hroot]
    field_simp [hp.ne',hlen.ne']
  · simp only [polarPoint,axisPhase,Real.sin_arctan,hroot]
    field_simp [hp.ne',hlen.ne']

theorem value_of_polar_lifts {p q : Point} {α β : ℝ}
    (hp : 0<length p) (hq : 0<length q)
    (hprep : p=polarPoint (length p) α) (hqrep : q=polarPoint (length q) β)
    (hδ : β-α∈Set.Ioo (-Real.pi) Real.pi) : value p q=β-α := by
  have hdot : dot p q=length p*length q*Real.cos (β-α) := by
    calc
      _ = dot (polarPoint (length p) α) (polarPoint (length q) β) :=
        congrArg₂ dot hprep hqrep
      _ = _ := dot_polarPoint _ _ _ _
  have hcos : Real.cos (angle p q)=Real.cos (β-α) := by
    apply mul_left_cancel₀ (ne_of_gt (mul_pos hp hq))
    exact (gram p q).symm.trans hdot
  have habs : |β-α|≤Real.pi := by
    apply abs_le.mpr
    exact ⟨hδ.1.le,hδ.2.le⟩
  have hangle : angle p q=|β-α| := by
    have he : Real.cos (angle p q)=Real.cos |β-α| := by
      simpa only [Real.cos_abs] using hcos
    have hh := congrArg Real.arccos he
    rwa [Real.arccos_cos (angle_mem_Icc p q).1 (angle_mem_Icc p q).2,
      Real.arccos_cos (abs_nonneg _) habs] at hh
  have hcross : cross p q=length p*length q*Real.sin (β-α) := by
    calc
      _ = cross (polarPoint (length p) α) (polarPoint (length q) β) :=
        congrArg₂ cross hprep hqrep
      _ = _ := cross_polar _ _ _ _
  by_cases hpos : 0≤β-α
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi hpos hδ.2.le
    have hc : 0≤cross p q := by rw [hcross]; positivity
    simp [value,hc,hangle,abs_of_nonneg hpos]
  · have hneg : β-α<0 := lt_of_not_ge hpos
    have hs : Real.sin (β-α)<0 := by
      have hh := Real.sin_pos_of_pos_of_lt_pi
        (show 0< -(β-α) by linarith) (show -(β-α)<Real.pi by linarith [hδ.1])
      rw [Real.sin_neg] at hh
      linarith
    have hc : cross p q<0 := by rw [hcross]; exact mul_neg_of_pos_of_neg (mul_pos hp hq) hs
    simp [value,not_le_of_gt hc,hangle,abs_of_neg hneg]

theorem value_eq_axisPhase_sub {p q : Point} (hp : 0<p.1) (hq : 0<q.1) :
    value p q=axisPhase q-axisPhase p := by
  have hpLen : 0<length p := by
    apply Real.sqrt_pos.mpr
    dsimp [sqNorm]
    nlinarith [sq_nonneg p.2]
  have hqLen : 0<length q := by
    apply Real.sqrt_pos.mpr
    dsimp [sqNorm]
    nlinarith [sq_nonneg q.2]
  apply value_of_polar_lifts hpLen hqLen (axisPhase_rep hp) (axisPhase_rep hq)
  have ha := axisPhase_mem p
  have hb := axisPhase_mem q
  rcases ha with ⟨ha1,ha2⟩
  rcases hb with ⟨hb1,hb2⟩
  constructor <;> linarith

theorem align_first {w p : Point} (hw : 0<sqNorm w) :
    ((DiskCovering.Geometry.Basic.Rotation.align w hw).apply p).1=dot w p/length w := by
  dsimp [DiskCovering.Geometry.Basic.Rotation.apply,DiskCovering.Geometry.Basic.Rotation.align,dot,length]
  ring

theorem norm_pos_of_dot_pos {w p : Point} (h : 0<dot w p) : 0<sqNorm w := by
  have hd := dot_le_length_mul w p
  have hw := length_nonneg w
  have hp := length_nonneg p
  have hwpos : 0<length w := by
    by_contra! hh
    have he : length w=0 := le_antisymm hh hw
    rw [he,zero_mul] at hd
    linarith
  nlinarith [length_sq w]

theorem value_eq_halfPlane_sub {w p q : Point}
    (hwp : 0<dot w p) (hwq : 0<dot w q) :
    let rot := DiskCovering.Geometry.Basic.Rotation.align w (norm_pos_of_dot_pos hwp)
    value p q=axisPhase (rot.apply q)-axisPhase (rot.apply p) := by
  dsimp only
  let rot := DiskCovering.Geometry.Basic.Rotation.align w (norm_pos_of_dot_pos hwp)
  have hl : 0<length w := Real.sqrt_pos.mpr (norm_pos_of_dot_pos hwp)
  have hp : 0<(rot.apply p).1 := by rw [align_first]; exact div_pos hwp hl
  have hq : 0<(rot.apply q).1 := by rw [align_first]; exact div_pos hwq hl
  have hh := value_eq_axisPhase_sub hp hq
  rwa [rotation_value] at hh

theorem triangle_zero_of_halfPlane {w p q t : Point}
    (hp : 0<dot w p) (hq : 0<dot w q) (ht : 0<dot w t) :
    value p q+value q t+value t p=0 := by
  let rot := DiskCovering.Geometry.Basic.Rotation.align w (norm_pos_of_dot_pos hp)
  have hw : 0<length w := Real.sqrt_pos.mpr (norm_pos_of_dot_pos hp)
  have hpx : 0<(rot.apply p).1 := by rw [align_first]; exact div_pos hp hw
  have hqx : 0<(rot.apply q).1 := by rw [align_first]; exact div_pos hq hw
  have htx : 0<(rot.apply t).1 := by rw [align_first]; exact div_pos ht hw
  have h₀ := value_eq_axisPhase_sub hpx hqx
  have h₁ := value_eq_axisPhase_sub hqx htx
  have h₂ := value_eq_axisPhase_sub htx hpx
  rw [rotation_value] at h₀ h₁ h₂
  linarith

/-- A common strict half-plane removes the antipodal ambiguity. -/
theorem value_antisymm_of_halfPlane {w p q : Point}
    (hp : 0<dot w p) (hq : 0<dot w q) : value p q= -value q p := by
  let rot := DiskCovering.Geometry.Basic.Rotation.align w (norm_pos_of_dot_pos hp)
  have hw : 0<length w := Real.sqrt_pos.mpr (norm_pos_of_dot_pos hp)
  have hpx : 0<(rot.apply p).1 := by rw [align_first]; exact div_pos hp hw
  have hqx : 0<(rot.apply q).1 := by rw [align_first]; exact div_pos hq hw
  have h₀ := value_eq_axisPhase_sub hpx hqx
  have h₁ := value_eq_axisPhase_sub hqx hpx
  rw [rotation_value] at h₀ h₁
  linarith

theorem value_add_of_halfPlane {w p q t : Point}
    (hp : 0<dot w p) (hq : 0<dot w q) (ht : 0<dot w t) :
    value p q+value q t=value p t := by
  have hh := triangle_zero_of_halfPlane hp hq ht
  have he := value_antisymm_of_halfPlane ht hp
  linarith

theorem turn_add_of_halfPlane {w p q t : Point}
    (hp : 0<dot w p) (hq : 0<dot w q) (ht : 0<dot w t) :
    turn p q+turn q t=turn p t := by
  unfold turn
  rw [←add_div,value_add_of_halfPlane hp hq ht]

theorem turn_antisymm_of_halfPlane {w p q : Point}
    (hp : 0<dot w p) (hq : 0<dot w q) : turn p q= -turn q p := by
  unfold turn
  rw [value_antisymm_of_halfPlane hp hq,neg_div]

theorem dot_pos_of_common_disk {w p : Point} {r : ℝ}
    (hr : 0≤r) (hp : r<length p) (hwp : sqDist w p≤r^2) : 0<dot w p := by
  have he : sqDist w p=sqNorm w+sqNorm p-2*dot w p := by
    dsimp [sqDist,sqNorm,dot]
    ring
  rw [he] at hwp
  have hs := length_sq p
  have hprod := mul_pos (sub_pos.mpr hp) (show 0<length p+r by linarith)
  nlinarith [sqNorm_nonneg w]

/-- The same actual witness supplies a common branch for all three sides.
No equal-distance assumption is needed for this particular consequence. -/
theorem triangle_turn_zero_of_common_witness {w p q t : Point} {r : ℝ}
    (hr : 0≤r) (hp : r<length p) (hq : r<length q) (ht : r<length t)
    (hwp : sqDist w p≤r^2) (hwq : sqDist w q≤r^2) (hwt : sqDist w t≤r^2) :
    turn p q+turn q t+turn t p=0 := by
  have hh := triangle_zero_of_halfPlane
    (dot_pos_of_common_disk hr hp hwp) (dot_pos_of_common_disk hr hq hwq)
    (dot_pos_of_common_disk hr ht hwt)
  unfold turn
  rw [←add_div,←add_div,hh,zero_div]

theorem turn_antisymm_of_common_witness {w p q : Point} {r : ℝ}
    (hr : 0≤r) (hp : r<length p) (hq : r<length q)
    (hwp : sqDist w p≤r^2) (hwq : sqDist w q≤r^2) : turn p q= -turn q p := by
  have hp' := dot_pos_of_common_disk hr hp hwp
  have hq' := dot_pos_of_common_disk hr hq hwq
  let rot := DiskCovering.Geometry.Basic.Rotation.align w (norm_pos_of_dot_pos hp')
  have hw : 0<length w := Real.sqrt_pos.mpr (norm_pos_of_dot_pos hp')
  have hpx : 0<(rot.apply p).1 := by rw [align_first]; exact div_pos hp' hw
  have hqx : 0<(rot.apply q).1 := by rw [align_first]; exact div_pos hq' hw
  have h₀ := value_eq_axisPhase_sub hpx hqx
  have h₁ := value_eq_axisPhase_sub hqx hpx
  rw [rotation_value] at h₀ h₁
  unfold turn
  rw [h₀,h₁]
  ring


end
end DiskCovering.Geometry.Basic.SignedAngle
