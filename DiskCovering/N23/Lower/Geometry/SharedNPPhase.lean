module

public import DiskCovering.N23.Lower.Geometry.SharedEarCollision
public import DiskCovering.N23.Lower.Geometry.SharedOwnerLens
public import DiskCovering.N23.Lower.Geometry.VariableShadow
public import DiskCovering.N23.Lower.Geometry.SharedEarPhaseExact
public import DiskCovering.N23.Lower.Geometry.SharedNPPhaseCheck
public import DiskCovering.Geometry.Radial.RadialCapCore

@[expose] public section

/-! The common shallow point and the two original shared-edge witnesses
give the seven-root N/P packet. A near shared point uses their original
midpoint lens; a far shared point strengthens the chord-splitting radius.
The same true root chord phase supplies both split aperture losses. -/
namespace DiskCovering.N23.Lower.Geometry.SharedNPPhase
open Root (U U_pos)
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.Geometry.Basic.VectorAngle
open DiskCovering.N23.Lower.Geometry.SharedEarShadow
noncomputable section

def eta : ℝ := 123/1000
def loss : ℝ := 63/1000
def lensSpan : ℝ := 16403123749/12500000000
def shift (close : Bool) : ℝ := if close then 0 else 1/10
def near (close : Bool) (z : ℝ) : ℝ :=
  if close then DiskCovering.N23.Lower.Geometry.VariableShadow.value lensSpan z else basicCapacity .G U z
def packet (close : Bool) (z b : ℝ) : ℝ :=
  pricedEnvelope .E U (2*eta) z/2+near close z/2+
    DiskCovering.N23.Lower.Geometry.SharedEarJoint.value (3/2-shift close/2) z b/2+normal b/4

theorem loss_lower {σ l : ℝ} (hσ : 1<σ) (hl : 2<l) (hsum : σ+l<97/20) :
    loss ≤ (2*Real.arcsin (3/(σ+l))-Real.arcsin (1/l))/(4*Real.pi) := by
  have hs := Energy.SupportCapacity.TangentCertificate.checkSinPi_sound DiskCovering.N23.Lower.Geometry.SharedNPPhaseCheck.loss_sine_checked
  norm_num only [Rat.cast_div,Rat.cast_ofNat] at hs
  have hgate : (DiskCovering.N23.Lower.Geometry.SharedNPPhaseData.lossSine.hi : ℝ)<60/97 := by
    have hcast := (Rat.cast_lt (K:=ℝ)).mpr DiskCovering.N23.Lower.Geometry.SharedNPPhaseCheck.loss_sine_gate
    norm_num only [Rat.cast_div, Rat.cast_one, Rat.cast_zero, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add, Rat.cast_sub, Rat.cast_pow] at hcast ⊢
    exact hcast
  have hsum0 : 0<σ+l := by linarith only [hσ,hl]
  have hratio : (60/97 : ℝ)≤3/(σ+l) := by
    apply (le_div_iff₀ hsum0).mpr
    linarith only [hsum]
  have ha := Real.arcsin_le_arcsin ((hs.2.trans hgate.le).trans hratio)
  rw [Real.arcsin_sin (by nlinarith only [Real.pi_pos])
    (by nlinarith only [Real.pi_pos])] at ha
  have hr : 1/l≤(1/2 : ℝ) := (div_le_iff₀ (show 0<l by linarith only [hl])).mpr (by linarith only [hl])
  have hb := Real.arcsin_le_arcsin hr
  rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])] at hb
  apply (le_div_iff₀ (show 0<4*Real.pi by positivity)).mpr
  unfold loss
  nlinarith only [ha,hb,Real.pi_pos]

theorem near_lens_angle {O S Y H W₀ W₁ : Point} {t : ℝ}
    (ht : 3<t) (hO : U*t≤length O) (hS : length S/U≤t-2+1/10)
    (hW₀O : sqDist W₀ O≤U^2) (hW₀S : sqDist W₀ S≤U^2) (hW₀Y : sqDist W₀ Y≤U^2)
    (hW₁O : sqDist W₁ O≤U^2) (hW₁S : sqDist W₁ S≤U^2) (hW₁H : sqDist W₁ H≤U^2) :
    angle Y H≤2*Real.arcsin (lensSpan/(t-1)) := by
  let M := edgeMidpoint O S
  have hOS := edgeLength_le_of_common_disk U_pos.le hW₀O hW₀S
  have hS' : length S≤U*(t-2+1/10) := by
    have h := (div_le_iff₀ U_pos).mp hS
    nlinarith only [h]
  have hsep : (19/10 : ℝ)*U≤edgeLength O S := by
    have h := length_lower_of_near hO (le_refl (edgeLength O S))
    linarith only [h,hS']
  have hmid (W : Point) (ho : sqDist W O≤U^2) (hs : sqDist W S≤U^2) :
      length (vsub W M)≤U*(lensSpan-1) := by
    have hh := midpoint_lens_square ho hs
    have hsq := (sq_le_sq₀ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 19/10) U_pos.le) (length_nonneg _)).mpr hsep
    change ((19/10 : ℝ)*U)^2 ≤ (edgeLength O S)^2 at hsq
    have hconst : (39/400 : ℝ)≤(lensSpan-1)^2 := by norm_num [lensSpan]
    have hscaled := mul_le_mul_of_nonneg_left hconst (sq_nonneg U)
    have hlen := length_sq (vsub W M)
    change (length (vsub W M))^2=sqDist W M at hlen
    change sqDist W M+(edgeLength O S/2)^2≤U^2 at hh
    apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg U_pos.le (by norm_num [lensSpan]))).mp
    nlinarith only [hh,hsq,hscaled,hlen]
  have htip (W X : Point) (ho : sqDist W O≤U^2) (hs : sqDist W S≤U^2)
      (hx : sqDist W X≤U^2) : sqDist M X≤(U*lensSpan)^2 := by
    have hm := hmid W ho hs
    have hr := length_le_of_sq_le U_pos.le (show sqNorm (vsub W X) ≤ U^2 from hx)
    have htri := length_vsub_triangle M W X
    rw [length_vsub_swap M W] at htri
    have hlen : length (vsub M X)≤U*lensSpan := by linarith only [hm,hr,htri]
    have hh := (sq_le_sq₀ (length_nonneg _) (mul_nonneg U_pos.le (by norm_num [lensSpan]))).mpr hlen
    change sqNorm (vsub M X) ≤ _
    rwa [← length_sq]
  have hMO : length (vsub O M)≤U := by
    have he : sqDist O M=sqDist O S/4 := by
      dsimp only [M, edgeMidpoint, sqDist, vsub]
      ring
    have hs := (sq_le_sq₀ (length_nonneg _) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le)).mpr hOS
    rw [length_sq] at hs
    change sqDist O S ≤ _ at hs
    apply length_le_of_sq_le U_pos.le
    change sqDist O M≤U^2
    rw [he]
    linarith only [hs]
  have hM : U*(t-1)≤length M := by
    have h := length_lower_of_near hO hMO
    linarith only [h]
  have hc : 0≤lensSpan ∧ lensSpan<2 := by norm_num [lensSpan]
  have hfar : U*lensSpan<U*(t-1) := mul_lt_mul_of_pos_left (by linarith only [hc.2,ht]) U_pos
  have hv := disk_view_bound (mul_nonneg U_pos.le hc.1) hfar hM
    (htip W₀ Y hW₀O hW₀S hW₀Y) (htip W₁ H hW₁O hW₁S hW₁H)
  rw [mul_div_mul_left lensSpan (t-1) U_pos.ne'] at hv
  change angle Y H/(2*Real.pi)≤Real.arcsin (lensSpan/(t-1))/Real.pi at hv
  have hh := (div_le_iff₀ (show 0<2*Real.pi by positivity)).mp hv
  have he : Real.arcsin (lensSpan/(t-1))/Real.pi*(2*Real.pi)=
      2*Real.arcsin (lensSpan/(t-1)) := by field_simp [Real.pi_ne_zero]
  rwa [he] at hh

theorem chord_split_closed {A B : Point} {p q : ℝ}
    (hp : 0≤p) (hq : 0≤q) (hA : p<length A) (hB : q<length B)
    (hAB : edgeLength A B≤p+q) :
    angle A B≤Real.arcsin (p/length A)+Real.arcsin (q/length B) := by
  by_cases hpos : 0<p+q
  · exact DiskCovering.N23.Lower.Geometry.SharedEarCone.chord_split_angle hp hq hpos hA hB hAB
  have hp0 : p=0 := by linarith only [hp,hq,hpos]
  have hq0 : q=0 := by linarith only [hp,hq,hpos]
  have hlen : edgeLength A B=0 := by
    have hn : 0 ≤ edgeLength A B := length_nonneg _
    linarith only [hAB,hp0,hq0,hn]
  have hsq : sqDist A B=0 := by
    change sqNorm (vsub A B)=0
    rw [←length_sq]
    change edgeLength A B ^ 2 = 0
    rw [hlen]
    norm_num
  have he := (DiskCovering.Geometry.Radial.RadialCapCore.sqDist_eq_zero_iff A B).mp hsq
  have hB0 : 0<length B := by simpa only [hq0] using hB
  have hdot : dot B B=length B*length B := by
    have hh := length_sq B
    dsimp only [dot,sqNorm] at hh ⊢
    nlinarith only [hh]
  have hself : angle B B=0 := by
    unfold angle
    rw [hdot,div_self (mul_ne_zero hB0.ne' hB0.ne'),Real.arccos_one]
  rw [he,hp0,hq0]
  simp only [hself,zero_div,Real.arcsin_zero,add_zero,le_refl]

theorem aperture_loss {σ l u : ℝ} (hσ : 1<σ) (_hσ₂ : σ<2) (hl : 2<l)
    (hu : u∈Set.Icc (0 : ℝ) 1) :
    let p := 3*σ/(σ+l)
    let q := 2-p
    Real.arcsin (u*p/σ)+Real.arcsin ((1+u*q)/l) ≤
      2*Real.arcsin (3/(σ+l))-(1-u)*
        (2*Real.arcsin (3/(σ+l))-Real.arcsin (1/l)) := by
  dsimp only
  let p := 3*σ/(σ+l)
  let q := 2-p
  have hd : 3<σ+l := by linarith only [hσ,hl]
  have hd0 : 0<σ+l := by linarith only [hd]
  have hσ0 : 0<σ := by linarith only [hσ]
  have hl0 : 0<l := by linarith only [hl]
  have hχ : 3/(σ+l)∈Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos (by norm_num) hd0).le,(div_le_one hd0).mpr hd.le⟩
  have hν : 1/l∈Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos (by norm_num) hl0).le,(div_le_one hl0).mpr (by linarith only [hl])⟩
  have h₀ := DiskCovering.N23.Lower.Geometry.SharedEarPhase.arcsin_mix (show (0 : ℝ)∈Set.Icc 0 1 by norm_num) hχ hu
  have h₁ := DiskCovering.N23.Lower.Geometry.SharedEarPhase.arcsin_mix hν hχ hu
  simp only [mul_zero,zero_add,Real.arcsin_zero] at h₀
  have he₀ : u*p/σ=u*(3/(σ+l)) := by
    dsimp only [p]
    field_simp [hσ0.ne',hd0.ne']
  have he₁ : (1+u*q)/l=(1-u)*(1/l)+u*(3/(σ+l)) := by
    dsimp only [q,p]
    field_simp [hl0.ne',hd0.ne']
    ring
  change Real.arcsin (u*p/σ)+Real.arcsin ((1+u*q)/l)≤_
  rw [he₀,he₁]
  nlinarith only [h₀,h₁]

theorem two_paths {O Y S H B W : Point} {r p q dS dB v w : ℝ}
    (hr : 0<r) (hp : 0≤p) (hq : 0≤q) (hdS : p<dS) (hdB : r+q<dB)
    (hS : dS≤length S) (hW : dB≤length W)
    (hO : 2*r<length O) (hOY : sqDist O Y≤(2*r)^2)
    (hOS : sqDist O S≤(2*r)^2) (hOH : sqDist O H≤(2*r)^2)
    (hWH : sqDist W H≤r^2) (hWB : sqDist W B≤r^2)
    (hSB : edgeLength S B≤p+q) (hYS : viewShare Y S≤v)
    (hYH : angle Y H≤2*Real.pi*w)
    (hear : DiskCovering.Geometry.Basic.SignedAngle.turn S H+DiskCovering.Geometry.Basic.SignedAngle.turn H B=DiskCovering.Geometry.Basic.SignedAngle.turn S B) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B| ≤
      v/2+w/2+(Real.arcsin (p/dS)+Real.arcsin ((r+q)/dB)+Real.arcsin (r/dB))/(4*Real.pi) := by
  have hpi : 0<2*Real.pi := by positivity
  have hS0 : 0<dS := by linarith only [hp,hdS]
  have hBnear := length_lower_of_near (le_refl (length W)) (length_le_of_sq_le hr.le hWB)
  have hBq : q<length B := by linarith only [hBnear,hW,hdB]
  have hchord := chord_split_closed hp hq (hdS.trans_le hS) hBq hSB
  have hratioS := Real.arcsin_le_arcsin (div_le_div_of_nonneg_left hp hS0 hS)
  have hfirst := abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.turn Y S) (DiskCovering.Geometry.Basic.SignedAngle.turn S B)
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at hfirst
  have hfirst' : |DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B|≤v+angle S B/(2*Real.pi) :=
    hfirst.trans (add_le_add_left hYS _)
  have hfirst'' := (le_div_iff₀ hpi).mp (show
    |DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B|≤(2*Real.pi*v+angle S B)/(2*Real.pi) by
      convert hfirst' using 1; field_simp [Real.pi_ne_zero])
  have hturn := DiskCovering.N23.Lower.Geometry.SharedEarCone.merge_turns (show 0≤2*r by positivity) hO hOY hOS hOH
  have hmerged : DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B=
      DiskCovering.Geometry.Basic.SignedAngle.turn Y H+DiskCovering.Geometry.Basic.SignedAngle.turn H B := by rw [←hear,←add_assoc,hturn]
  have hsecond := abs_add_le (DiskCovering.Geometry.Basic.SignedAngle.turn Y H) (DiskCovering.Geometry.Basic.SignedAngle.turn H B)
  rw [←hmerged,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,←add_div] at hsecond
  have hsecond' := (le_div_iff₀ hpi).mp hsecond
  have hHW : angle H W≤Real.arcsin (r/dB) := by
    rw [angle_symm H W]
    exact (div_le_div_iff_of_pos_right hpi).mp
      (disk_center_view_bound hr.le (by linarith only [hdB,hq]) hW hWH)
  have hcone := DiskCovering.N23.Lower.Geometry.SharedEarCone.angle_add_aperture_le hr hq (hdB.trans_le hW) hWB
  have hratioB := Real.arcsin_le_arcsin (div_le_div_of_nonneg_left (by positivity : 0≤r+q)
    (show 0<dB by linarith only [hr,hq,hdB]) hW)
  have hpath := DiskCovering.N23.Lower.Geometry.DiskConeInclusion.angle_triangle H B W
  apply (mul_le_mul_iff_of_pos_right (show 0<4*Real.pi by positivity)).mp
  have he : (v/2+w/2+(Real.arcsin (p/dS)+Real.arcsin ((r+q)/dB)+
      Real.arcsin (r/dB))/(4*Real.pi))*(4*Real.pi)=
      2*Real.pi*v+2*Real.pi*w+Real.arcsin (p/dS)+Real.arcsin ((r+q)/dB)+Real.arcsin (r/dB) := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [he]
  nlinarith only [hfirst'',hsecond',hchord,hratioS,hYH,hHW,hcone,hratioB,hpath]

theorem packet_bound {O Y S H B W₀ W₁ Wb : Point} {z b p q : ℝ}
    (close : Bool) (hz : z∈physicalDomain U) (hb : b∈physicalDomain U)
    (hp : p∈Set.Icc (0 : ℝ) (1/2)) (hq : q∈Set.Icc (0 : ℝ) (1/2))
    (hO : U*radialT U z≤length O)
    (hS : if close then length S/U≤radialT U z-2+1/10 else
      radialT U z-2+1/10≤length S/U)
    (hWb : U*(radialT U b-1)≤length Wb)
    (hOY : sqDist O Y≤(2*U)^2) (hOS : sqDist O S≤(2*U)^2)
    (hOH : sqDist O H≤(2*U)^2)
    (hW₀O : sqDist W₀ O≤U^2) (hW₀S : sqDist W₀ S≤U^2) (hW₀Y : sqDist W₀ Y≤U^2)
    (hW₁O : sqDist W₁ O≤U^2) (hW₁S : sqDist W₁ S≤U^2) (hW₁H : sqDist W₁ H≤U^2)
    (hWbH : sqDist Wb H≤U^2) (hWbB : sqDist Wb B≤U^2)
    (hSB : edgeLength S B≤2*U*Real.sin (Real.pi*q))
    (hnormal : viewShare Y S≤E U z p)
    (hear : DiskCovering.Geometry.Basic.SignedAngle.turn S H+DiskCovering.Geometry.Basic.SignedAngle.turn H B=DiskCovering.Geometry.Basic.SignedAngle.turn S B) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn Y S+DiskCovering.Geometry.Basic.SignedAngle.turn S B|-eta*p-eta*q ≤
      packet close z b-eta/2+DiskCovering.N23.Lower.Geometry.SharedEarPhase.phaseMaximum eta loss := by
  let t := radialT U z
  let l := radialT U b-1
  let σ := t-2+shift close
  let u := Real.sin (Real.pi*q)
  let dS := 3*σ/(σ+l)
  let dB := 2-dS
  have ht : 3<t := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hz).2.2.1
  have htup : t<31/8 := (DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hz).2.1
  have hl : 2<l := by dsimp only [l]; linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb).2.2.1]
  have hlup : l<23/8 := by dsimp only [l]; linarith only [(DiskCovering.N23.Lower.Geometry.EarCurvature.closed_radial hb).2.1]
  have hshift : 0≤shift close ∧ shift close≤1/10 := by cases close <;> norm_num [shift]
  have hσ : 1<σ := by dsimp only [σ]; linarith only [ht,hshift.1]
  have hσ₂ : σ<2 := by dsimp only [σ]; linarith only [htup,hshift.2]
  have hsum : σ+l<97/20 := by dsimp only [σ]; linarith only [htup,hlup,hshift.2]
  have hsum0 : 0<σ+l := by linarith only [hσ,hl]
  have hSrad : U*σ≤length S := by
    cases hc : close
    · simp only [hc,Bool.false_eq_true,ite_false] at hS
      have hh := (le_div_iff₀ U_pos).mp hS
      dsimp only [σ,t]
      simp only [hc,shift,Bool.false_eq_true,ite_false]
      nlinarith only [hh]
    · have hh := length_lower_of_near hO (length_le_of_sq_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le)
        (show sqNorm (vsub O S) ≤ (2*U)^2 from hOS))
      dsimp only [σ,t]
      simp [hc,shift]
      nlinarith only [hh]
  have hu : u∈Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hq.1)
      (by nlinarith only [Real.pi_pos,hq.2]),Real.sin_le_one _⟩
  have hdS0 : 0≤dS := div_nonneg (by linarith only [hσ]) hsum0.le
  have hdS2 : dS<2 := by
    apply (div_lt_iff₀ hsum0).mpr
    nlinarith only [hσ₂,hl]
  have hdB0 : 0≤dB := by dsimp only [dB]; linarith only [hdS2]
  have hdSσ : dS<σ := by
    apply (div_lt_iff₀ hsum0).mpr
    nlinarith only [hσ,hl]
  have hdBl : 1+dB<l := by
    have he : (1+dB)*(σ+l)=3*l := by
      dsimp only [dB,dS]
      field_simp [hsum0.ne']
      ring
    have hh := mul_pos (show 0<l by linarith only [hl])
      (show 0<σ+l-3 by linarith only [hσ,hl])
    apply (mul_lt_mul_iff_of_pos_right hsum0).mp
    nlinarith only [he,hh]
  have huS : u*dS<σ := (mul_le_of_le_one_left hdS0 hu.2).trans_lt hdSσ
  have huB : 1+u*dB<l := by
    have h := mul_le_of_le_one_left hdB0 hu.2
    linarith only [h,hdBl]
  have hmerged : angle Y H≤2*Real.pi*near close z := by
    cases hc : close
    · have hfar : 2*U<U*t := by
        have he := mul_lt_mul_of_pos_left (show 2<t by linarith only [ht]) U_pos
        simpa only [mul_comm U 2] using he
      have hv := disk_view_bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) U_pos.le) hfar hO hOY hOH
      have he : 2*U/(U*t)=2/t := by field_simp [U_pos.ne',show t≠0 by linarith only [ht]]
      rw [he] at hv
      change angle Y H/(2*Real.pi)≤Real.arcsin (2/t)/Real.pi at hv
      have hh := (div_le_iff₀ (show 0<2*Real.pi by positivity)).mp hv
      have he' : Real.arcsin (2/t)/Real.pi*(2*Real.pi)=
          2*Real.pi*(Real.arcsin (2/t)/Real.pi) := by ring
      rw [he'] at hh
      norm_num [near,hc,basicCapacity,profile,Energy.SupportCapacity.BasicKind.shift,Energy.SupportCapacity.BasicKind.span,t] at hh ⊢
      exact hh
    · simp only [hc,ite_true] at hS
      have hh := near_lens_angle ht hO hS hW₀O hW₀S hW₀Y hW₁O hW₁S hW₁H
      change angle Y H≤2*Real.pi*DiskCovering.N23.Lower.Geometry.VariableShadow.value lensSpan z
      unfold DiskCovering.N23.Lower.Geometry.VariableShadow.value profile
      have he : 2*Real.pi*(Real.arcsin (lensSpan/(radialT U z-1))/Real.pi)=
          2*Real.arcsin (lensSpan/(radialT U z-1)) := by field_simp [Real.pi_ne_zero]
      rwa [he]
  have hgeom := two_paths U_pos (mul_nonneg U_pos.le (mul_nonneg hu.1 hdS0))
    (mul_nonneg U_pos.le (mul_nonneg hu.1 hdB0))
    (mul_lt_mul_of_pos_left huS U_pos)
    (show U+U*(u*dB)<U*l by nlinarith only [mul_lt_mul_of_pos_left huB U_pos])
    hSrad hWb (show 2*U<length O by nlinarith only [hO,ht,U_pos])
    hOY hOS hOH hWbH hWbB
    (show edgeLength S B≤U*(u*dS)+U*(u*dB) by
      have he : U*(u*dS)+U*(u*dB)=2*U*u := by dsimp only [dB]; ring
      rw [he]; exact hSB) hnormal hmerged hear
  have hratS : U*(u*dS)/(U*σ)=u*dS/σ := mul_div_mul_left _ _ U_pos.ne'
  have hratB : (U+U*(u*dB))/(U*l)=(1+u*dB)/l := by
    rw [show U+U*(u*dB)=U*(1+u*dB) by ring]
    exact mul_div_mul_left _ _ U_pos.ne'
  have hratN : U/(U*l)=1/l := by simpa only [mul_one] using mul_div_mul_left 1 l U_pos.ne'
  rw [hratS,hratB,hratN] at hgeom
  have hap := aperture_loss hσ hσ₂ hl hu
  change Real.arcsin (u*dS/σ)+Real.arcsin ((1+u*dB)/l)≤_ at hap
  have hscale := div_le_div_of_nonneg_right hap (show 0≤4*Real.pi by positivity)
  have hloss := mul_le_mul_of_nonneg_left (loss_lower hσ hl hsum) (sub_nonneg.mpr hu.2)
  have hn := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E hz
    (show 2*eta∈Set.Icc (0 : ℝ) (3/10) by norm_num [eta]) hp
  let w := 1/2-q
  have hw : w∈Set.Icc (0 : ℝ) (1/2) := by dsimp only [w]; constructor <;> linarith only [hq.1,hq.2]
  have hphase := DiskCovering.N23.Lower.Geometry.SharedEarPhase.exact_phase_maximum
    (show 0<loss by norm_num [loss]) (show 0≤eta by norm_num [eta])
    (show eta≤Real.pi*loss by have hp : (3 : ℝ)<Real.pi := Real.pi_gt_three; norm_num [eta,loss] at *; linarith) hw
  have hcos : Real.cos (Real.pi*w)=u := by
    dsimp only [w,u]
    rw [show Real.pi*(1/2-q)=Real.pi/2-Real.pi*q by ring,
      Real.cos_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]
    ring
  rw [hcos] at hphase
  have hjoint : DiskCovering.N23.Lower.Geometry.SharedEarJoint.value (3/2-shift close/2) z b=
      Real.arcsin (3/(σ+l))/Real.pi := by
    have he : (3/2 : ℝ)/(DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean (3/2-shift close/2) z b-0)=3/(σ+l) := by
      have hm : DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean (3/2-shift close/2) z b-0=(σ+l)/2 := by
        dsimp only [DiskCovering.N23.Lower.Geometry.SharedEarJoint.mean,DiskCovering.N23.Lower.Geometry.SharedEarJoint.radial,σ,l,t]
        ring
      rw [hm]
      field_simp [hsum0.ne']
    unfold DiskCovering.N23.Lower.Geometry.SharedEarJoint.value profile
    rw [he]
  have hnarrow : normal b=Real.arcsin (1/l)/Real.pi := by
    simp [normal, basicCapacity, profile, Energy.SupportCapacity.BasicKind.shift, Energy.SupportCapacity.BasicKind.span, l]
  unfold packet
  rw [hjoint,hnarrow]
  dsimp only [w] at hphase
  have he₁ : (Real.arcsin (u*dS/σ)+Real.arcsin ((1+u*dB)/l)+Real.arcsin (1/l))/(4*Real.pi)=
      (Real.arcsin (u*dS/σ)+Real.arcsin ((1+u*dB)/l))/(4*Real.pi)+
        Real.arcsin (1/l)/Real.pi/4 := by ring
  have he₂ : (2*Real.arcsin (3/(σ+l))-(1-u)*(2*Real.arcsin (3/(σ+l))-Real.arcsin (1/l)))/(4*Real.pi)=
      Real.arcsin (3/(σ+l))/Real.pi/2-
        (1-u)*((2*Real.arcsin (3/(σ+l))-Real.arcsin (1/l))/(4*Real.pi)) := by ring
  rw [he₁] at hgeom
  rw [he₂] at hscale
  nlinarith only [hgeom,hscale,hloss,hn,hphase]

end
end DiskCovering.N23.Lower.Geometry.SharedNPPhase
