module

public import DiskCovering.N14.Lower.Classification.Fan5Scalar
public import DiskCovering.Geometry.CentralPatch.AffineCarrier
public import DiskCovering.Geometry.Radial.DiskRadialShadow
public import DiskCovering.Geometry.Radial.BoundaryPhase
public import DiskCovering.Energy.Analytic.DirectResidual

@[expose] public section

/-! The actual, possibly asymmetric, three-witness geometry of a long fan.
The same midpoint and half-edge are retained in both anchor constraints.
No symmetric realization, independent optimization of edges, positive
root slack, or winding number is assumed. -/
namespace DiskCovering.N14.Lower.Classification.Fan5Witness
open Geometry.Basic (InTriangle blend blend_sqNorm dot dot_le_length_mul length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_nonneg sqNorm_pos vadd vsmul vsub)
open DiskCovering.N14.Lower.Classification.Fan5Scalar Geometry.Radial.SmallCarrierRadial
open scoped BigOperators
noncomputable section

theorem direction_bound {s c k z P Q : ℝ}
    (hs : 99/100 < s ∧ s ≤ 1) (hc : 0 < c ∧ c < 1/8)
    (hunit : c^2+s^2=1)
    (hk : s-2*radiusMajorant ≤ k ∧ k ≤ radiusMajorant)
    (hz : z ≤ 1) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hPsq : P^2=4*radiusMajorant^2-k^2+c^2-
      2*c*Real.sqrt (4*radiusMajorant^2-k^2)*z)
    (hQsq : Q^2=4*radiusMajorant^2-k^2-s^2+2*s*k*z) :
    P+Q ≤ Real.sqrt (4*radiusMajorant^2-k^2)-c+
      Real.sqrt (4*radiusMajorant^2-(s-k)^2) := by
  let U := radiusMajorant
  let L := Real.sqrt (4*U^2-k^2)
  let Q0 := Real.sqrt (4*U^2-(s-k)^2)
  have hU := radiusMajorant_pos
  have hUthird := radiusMajorant_lt_one_third
  have hklo : 97/300 < k := by linarith [hs.1,hk.1]
  have hk0 : 0 < k := by linarith
  have hsk0 : 0 < s*k := mul_pos (by linarith [hs.1]) hk0
  have hk2 := pow_le_pow_left₀ hk0.le hk.2 2
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L^2=4*U^2-k^2 := Real.sq_sqrt (by nlinarith [sq_nonneg U])
  have hLU : U ≤ L := nonneg_square_le hU.le hL0 (by nlinarith only [hL2,hk2,sq_nonneg U])
  have hLup : L ≤ 2*U := nonneg_square_le hL0 (by positivity)
    (by nlinarith only [hL2,sq_nonneg k])
  have hcL : c*L ≤ 1/12 := by
    have h := mul_le_mul hc.2.le hLup hL0 (by norm_num : (0 : ℝ) ≤ 1/8)
    nlinarith only [h,hUthird]
  have hsk : 1/12 < s*k := by
    have h1 := mul_lt_mul_of_pos_right hs.1 hk0
    have h2 := mul_lt_mul_of_pos_left hklo (by norm_num : (0 : ℝ) < 99/100)
    linarith
  have hskup : s*k ≤ U := by
    have h := mul_le_mul hs.2 hk.2 hk0.le (by norm_num : (0 : ℝ) ≤ 1)
    simpa using h
  have hz0 := sub_nonneg.mpr hz
  have hQrad : 0 ≤ 4*U^2-(s-k)^2 := by
    have hpos := mul_nonneg hsk0.le hz0
    nlinarith only [hQsq,sq_nonneg Q,hpos]
  have hQ0 : 0 ≤ Q0 := Real.sqrt_nonneg _
  have hQ02 : Q0^2=4*U^2-(s-k)^2 := Real.sq_sqrt hQrad
  have hbase : 0 < L-c := by
    have hUnum : (33/100 : ℝ) < U := by norm_num [U,radiusMajorant,radiusMajorantRat]
    linarith [hc.2]
  have hQle : Q ≤ Q0 := nonneg_square_le hQ hQ0 (by
    have hpos := mul_nonneg hsk0.le hz0
    nlinarith only [hQsq,hQ02,hpos])
  have hbaseQ : Q0 ≤ L-c := nonneg_square_le hQ0 hbase.le (by
    nlinarith only [hL2,hQ02,hunit,hcL,hskup,hUthird])
  have hbaseP : L-c ≤ P := nonneg_square_le hbase.le hP (by
    have hpos := mul_nonneg (mul_nonneg hc.1.le hL0) hz0
    nlinarith only [hPsq,hL2,hpos])
  have hexchange : P^2-(L-c)^2 ≤ Q0^2-Q^2 := by
    have hpos := mul_nonneg (show 0 ≤ s*k-c*L by linarith) hz0
    nlinarith only [hPsq,hQsq,hL2,hQ02,hpos]
  exact square_exchange hQ hQle hbaseQ hbaseP hexchange

theorem edge_length_bound {s k : ℝ}
    (hs : 99/100 < s) (hk : 0 ≤ k ∧ k ≤ radiusMajorant)
    (hreal : 0 ≤ 4*radiusMajorant^2-(s-k)^2) :
    Real.sqrt (4*radiusMajorant^2-k^2)+
      Real.sqrt (4*radiusMajorant^2-(s-k)^2) ≤
    Real.sqrt 3*radiusMajorant+
      Real.sqrt (4*radiusMajorant^2-(s-radiusMajorant)^2) := by
  let U := radiusMajorant
  let A := Real.sqrt (4*U^2-k^2)
  let B := Real.sqrt (4*U^2-(s-k)^2)
  let C := Real.sqrt 3*U
  let D := Real.sqrt (4*U^2-(s-U)^2)
  have hU := radiusMajorant_pos
  have hUthird := radiusMajorant_lt_one_third
  have hsu : 0 < s-2*U := by linarith
  have hk2 := pow_le_pow_left₀ hk.1 hk.2 2
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) hU.le
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hA2 : A^2=4*U^2-k^2 := Real.sq_sqrt (by nlinarith [sq_nonneg U])
  have hB2 : B^2=4*U^2-(s-k)^2 := Real.sq_sqrt hreal
  have hC2 : C^2=3*U^2 := by dsimp [C]; rw [mul_pow,Real.sq_sqrt (by norm_num)]
  have hsquares := pow_le_pow_left₀ (show 0 ≤ s-U by linarith)
    (show s-U ≤ s-k by linarith [hk.2]) 2
  have hD2 : D^2=4*U^2-(s-U)^2 := Real.sq_sqrt (by linarith only [hsquares,hreal])
  have hAC : C ≤ A := nonneg_square_le hC0 hA0 (by nlinarith only [hA2,hC2,hk2])
  have hDB : B ≤ D := nonneg_square_le hB0 hD0 (by nlinarith only [hB2,hD2,hsquares])
  have hCD : D ≤ C := nonneg_square_le hD0 hC0 (by
    have hpos := mul_nonneg (show 0 ≤ s by linarith) hsu.le
    nlinarith only [hC2,hD2,hpos])
  have hex : A^2-C^2 ≤ D^2-B^2 := by
    have hpos := mul_nonneg (sub_nonneg.mpr hk.2)
      (show 0 ≤ s-U-k by linarith [hk.2])
    nlinarith only [hA2,hB2,hC2,hD2,hpos]
  exact square_exchange hB0 hDB hCD hAC hex

/-- If the radial shadows of the original three avoiding disks cover all
directions, their actual centers contain the origin in their convex hull.
This is a finite halfplane separation argument, not an angle-sum premise. -/
theorem triangle_of_radial_disks (w : Fin 3 → Point) (r : ℝ)
    (hr : 0 ≤ r) (hout : ∀ i, r < length (w i))
    (hcover : ∀ e : Point, sqNorm e=1 →
      ∃ i t, 0<t ∧ sqDist (vsmul t e) (w i) ≤ r^2) :
    InTriangle (w 0) (w 1) (w 2) (0,0) := by
  classical
  let points : Finset Point := Finset.univ.image w
  have hmem : (0,0) ∈ convexHull ℝ (↑points : Set Point) := by
    by_contra hn
    obtain ⟨f,a,hzero,hsep⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ (↑points : Set Point))
      (points.finite_toSet.isClosed_convexHull ℝ) hn
    have hf0 : f (0,0)=0 := by change f 0=0; exact f.map_zero
    have ha : 0<a := by simpa only [hf0] using hzero
    have hfi (i : Fin 3) : 0<f (w i) := by
      have h := hsep (w i) (subset_convexHull ℝ _
        (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
      linarith only [ha,h]
    let d : Point := (-f (1,0),-f (0,1))
    have fcoords (p : Point) : f p=p.1*f (1,0)+p.2*f (0,1) := by
      have he : p=p.1 • ((1,0) : Point)+p.2 • ((0,1) : Point) := by ext <;> simp
      calc
        f p=f (p.1 • ((1,0) : Point)+p.2 • ((0,1) : Point)) := congrArg f he
        _=p.1*f (1,0)+p.2*f (0,1) := by simp only [map_add,map_smul,smul_eq_mul]
    have hdot (i : Fin 3) : dot d (w i)= -f (w i) := by
      rw [fcoords]
      dsimp [d,dot]
      ring
    have hd : d ≠ (0,0) := by
      intro hz
      have h := hdot 0
      rw [hz] at h
      simp only [dot,zero_mul,add_zero] at h
      linarith [hfi 0]
    have hdlen : 0<length d := Real.sqrt_pos.mpr (sqNorm_pos d hd)
    let e := vsmul ((length d)⁻¹) d
    have he : sqNorm e=1 := by
      have h := length_sq d
      change length d^2=d.1^2+d.2^2 at h
      dsimp [e,vsmul,sqNorm]
      field_simp [hdlen.ne']
      nlinarith only [h]
    obtain ⟨i,t,ht,hrod⟩ := hcover e he
    have hpositive := Geometry.Radial.DiskRadialShadow.ray_dot_positive he hr (hout i) ht hrod
    have hedot : dot e (w i)= -(f (w i)/length d) := by
      calc
        dot e (w i)=(length d)⁻¹*dot d (w i) := by dsimp [e,dot,vsmul]; ring
        _= -(f (w i)/length d) := by rw [hdot]; ring
    rw [hedot] at hpositive
    have hn := div_pos (hfi i) hdlen
    linarith
  have heq : (↑points : Set Point)={w 0,w 1,w 2} := by
    ext p
    simp only [points,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and,
      Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  rw [heq] at hmem
  exact inTriangle_of_mem_convexHull hmem

private theorem origin_not_segment {p q : Point} {U b : ℝ}
    (_hU : 0<U) (hb : 0 ≤ b ∧ b ≤ 1)
    (hp : U^2 < sqNorm p) (hq : U^2 < sqNorm q)
    (hd : sqDist p q ≤ 4*U^2) : blend b p q ≠ (0,0) := by
  intro hz
  have hid := blend_sqNorm b p q
  dsimp only [sqNorm] at hp hq
  rw [hz] at hid
  norm_num [sqNorm] at hid
  have hweight : 0 ≤ b*(1-b) := mul_nonneg hb.1 (sub_nonneg.mpr hb.2)
  have hdist := mul_le_mul_of_nonneg_left hd hweight
  have hquad := mul_nonneg (sq_nonneg (b-1/2)) (sq_nonneg U)
  by_cases hb0 : b=0
  · subst b
    norm_num at hid
    nlinarith only [hid,hq,sq_nonneg U]
  · have hbp : 0<b := by
      rcases lt_or_eq_of_le hb.1 with h | h
      · exact h
      · exact (hb0 h.symm).elim
    have hpw := mul_pos hbp (sub_pos.mpr hp)
    have hqw := mul_nonneg (sub_nonneg.mpr hb.2) (sub_pos.mpr hq).le
    nlinarith only [hid,hdist,hquad,hpw,hqw]

/-- The actual barycentric coordinates produce an opposite ray through
the same endpoint segment.  Endpoint coefficients are allowed to vanish. -/
theorem opposite_ray {p q w : Point} {U : ℝ} (hU : 0<U)
    (hp : U^2 < sqNorm p) (hq : U^2 < sqNorm q) (hw : 0 < sqNorm w)
    (hd : sqDist p q ≤ 4*U^2) (htri : InTriangle p q w (0,0)) :
    ∃ α scale : ℝ, -1 ≤ α ∧ α ≤ 1 ∧ 0 ≤ scale ∧
      w=vsmul (-scale) (vadd (vsmul (1/2) (vadd p q))
        (vsmul α (vsmul (1/2) (vsub p q)))) := by
  obtain ⟨b,hb,hs,hx,hy⟩ := htri
  simp [Fin.sum_univ_succ] at hs hx hy
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have hb2pos : 0<b 2 := by
    by_contra hn
    have hz : b 2=0 := le_antisymm (le_of_not_gt hn) hb2
    have hsum : b 0+b 1=1 := by linarith
    have hpoint : blend (b 0) p q=(0,0) := by
      apply Prod.ext <;> dsimp [blend]
      · linear_combination hx-q.1*hsum-w.1*hz
      · linear_combination hy-q.2*hsum-w.2*hz
    exact origin_not_segment hU ⟨hb0,by linarith⟩ hp hq hd hpoint
  have hsumpos : 0<b 0+b 1 := by
    by_contra hn
    have hz0 : b 0=0 := by linarith
    have hz1 : b 1=0 := by linarith
    have hz2 : b 2=1 := by linarith
    rw [hz0,hz1,hz2] at hx hy
    norm_num at hx hy
    dsimp [sqNorm] at hw
    nlinarith
  let α := (b 0-b 1)/(b 0+b 1)
  let scale := (b 0+b 1)/b 2
  refine ⟨α,scale,?_,?_,div_nonneg hsumpos.le hb2,?_⟩
  · apply (le_div_iff₀ hsumpos).2
    linarith
  · apply (div_le_iff₀ hsumpos).2
    linarith
  · apply Prod.ext
    · calc
        w.1= -(b 0*p.1+b 1*q.1)/b 2 := by
          apply (eq_div_iff hb2pos.ne').2
          nlinarith only [hx]
        _= _ := by
          dsimp [α,scale,vsmul,vadd,vsub]
          field_simp [hsumpos.ne',hb2pos.ne']
          ring
    · calc
        w.2= -(b 0*p.2+b 1*q.2)/b 2 := by
          apply (eq_div_iff hb2pos.ne').2
          nlinarith only [hy]
        _= _ := by
          dsimp [α,scale,vsmul,vadd,vsub]
          field_simp [hsumpos.ne',hb2pos.ne']
          ring

/-- Two-point barycentric variance and the ordinary reverse triangle
inequality give the third-radius bound in any orthogonal direction. -/
theorem third_le_normal_distance {m v w n : Point} {α scale L U k : ℝ}
    (hα : -1 ≤ α ∧ α ≤ 1) (hscale : 0 ≤ scale)
    (hw : w=vsmul (-scale) (vadd m (vsmul α v)))
    (hplus : sqDist w (vadd m v) ≤ 4*U^2)
    (hminus : sqDist w (vsub m v) ≤ 4*U^2)
    (hv : sqNorm v=k^2) (hL : L^2=4*U^2-k^2)
    (hn : sqNorm n=1) (hort : dot n v=0) :
    length w ≤ length (vsub (vsmul L n) m) := by
  let z := vadd m (vsmul α v)
  have hcol : length (vsub w z)=length w+length z := by
    have he : vsub w z=vsmul (-(scale+1)) z := by
      rw [hw]
      apply Prod.ext <;> dsimp [z,vsub,vadd,vsmul] <;> ring
    rw [he,Energy.Analytic.DirectResidual.length_vsmul,hw,Energy.Analytic.DirectResidual.length_vsmul,
      abs_neg,abs_of_nonneg (show 0 ≤ scale+1 by linarith),abs_neg,abs_of_nonneg hscale]
    change (scale+1)*length z=scale*length z+length z
    ring
  have hvariance : ((1+α)/2)*sqDist w (vadd m v)+((1-α)/2)*sqDist w (vsub m v) =
      sqDist w z+(1-α^2)*sqNorm v := by
    dsimp [z,sqDist,sqNorm,vadd,vsub,vsmul]
    ring
  have hp := mul_le_mul_of_nonneg_left hplus (show 0 ≤ (1+α)/2 by linarith [hα.1])
  have hm := mul_le_mul_of_nonneg_left hminus (show 0 ≤ (1-α)/2 by linarith [hα.2])
  have hd : sqDist w z=(length w+length z)^2 := by
    change sqNorm (vsub w z)=_
    rw [← length_sq (vsub w z),hcol]
  have hnlen : length (vadd (vsmul L n) (vsmul α v))^2=L^2+α^2*k^2 := by
    rw [length_sq]
    dsimp [vadd,vsmul,sqNorm,dot] at hn hort hv ⊢
    linear_combination L^2*hn+2*L*α*hort+α^2*hv
  have hsq : (length w+length z)^2 ≤
      length (vadd (vsmul L n) (vsmul α v))^2 := by
    rw [hd,hv] at hvariance
    nlinarith only [hp,hm,hvariance,hnlen,hL]
  have hbound := nonneg_square_le (add_nonneg (length_nonneg _) (length_nonneg _))
    (length_nonneg _) hsq
  have htriangle := Energy.Analytic.DirectResidual.length_add (vsub (vsmul L n) m) z
  have he : vadd (vsub (vsmul L n) m) z=vadd (vsmul L n) (vsmul α v) := by
    apply Prod.ext <;> dsimp [z,vadd,vsub,vsmul] <;> ring
  rw [he] at htriangle
  linarith

/-- The complete asymmetric witness lemma.  Both anchor inequalities
refer to the same two actual witnesses, and the third witness is kept in
their original triangle. -/
theorem three_witness_upper {p q w : Point} {s c : ℝ}
    (hs : 99/100 < s ∧ s ≤ 1) (hc : 0 < c ∧ c < 1/8)
    (hunit : c^2+s^2=1)
    (hp : radiusMajorant^2 < sqNorm p) (hq : radiusMajorant^2 < sqNorm q)
    (hw : 0 < sqNorm w) (htri : InTriangle p q w (0,0))
    (hpq : sqDist p q ≤ 4*radiusMajorant^2)
    (hwp : sqDist w p ≤ 4*radiusMajorant^2)
    (hwq : sqDist w q ≤ 4*radiusMajorant^2)
    (hap : sqDist p (c,s) ≤ 4*radiusMajorant^2)
    (haq : sqDist q (c,-s) ≤ 4*radiusMajorant^2) :
    length w ≤ Real.sqrt 3*radiusMajorant-c+
      Real.sqrt (4*radiusMajorant^2-(s-radiusMajorant)^2) := by
  let U := radiusMajorant
  let m := vsmul (1/2) (vadd p q)
  let v := vsmul (1/2) (vsub p q)
  let k := length v
  have hk0 : 0 ≤ k := length_nonneg _
  have hv : sqNorm v=k^2 := (length_sq v).symm
  have hpv : p=vadd m v := by apply Prod.ext <;> dsimp [m,v,vadd,vsub,vsmul] <;> ring
  have hqv : q=vsub m v := by apply Prod.ext <;> dsimp [m,v,vadd,vsub,vsmul] <;> ring
  have hpqv : sqDist p q=4*sqNorm v := by dsimp [v,sqDist,sqNorm,vsmul,vsub]; ring
  have hkU : k ≤ U := nonneg_square_le hk0 radiusMajorant_pos.le (by
    rw [hpqv,hv] at hpq
    nlinarith only [hpq])
  have hparallelogram : sqDist p (c,s)+sqDist q (c,-s)=
      2*(sqDist m (c,0)+sqDist v (0,s)) := by
    dsimp [m,v,sqDist,vadd,vsub,vsmul]
    ring
  have hanchor : sqDist m (c,0)+sqDist v (0,s) ≤ 4*U^2 := by
    nlinarith only [hap,haq,hparallelogram]
  have hmx : 0 ≤ sqDist m (c,0) := by
    change 0 ≤ sqNorm (vsub m (c,0))
    exact sqNorm_nonneg _
  have hvy : s-2*U ≤ v.2 := by
    have hx := sq_nonneg v.1
    have hcoord : (s-v.2)^2 ≤ (2*U)^2 := by
      have hanchor' := hanchor
      have hmx' : 0 ≤ (m.1-c)^2+m.2^2 := by positivity
      dsimp [sqDist] at hanchor'
      nlinarith only [hanchor',hmx',hx]
    by_contra hn
    have hlt := lt_of_not_ge hn
    have hpos := mul_pos (show 0 < s-v.2-2*U by linarith)
      (show 0 < s-v.2+2*U by linarith [radiusMajorant_pos])
    nlinarith only [hcoord,hpos]
  have hvyk : v.2 ≤ k := by
    have h := dot_le_length_mul ((0,1) : Point) v
    simpa [dot,length,sqNorm,k] using h
  have hklo : s-2*U ≤ k := hvy.trans hvyk
  have hkpos : 0<k := by linarith [hs.1,radiusMajorant_lt_one_third]
  let L := Real.sqrt (4*U^2-k^2)
  let n : Point := (v.2/k,-v.1/k)
  let z := v.2/k
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  have hksq := pow_le_pow_left₀ hk0 hkU 2
  have hL2 : L^2=4*U^2-k^2 := Real.sq_sqrt (by nlinarith [sq_nonneg U])
  have hn : sqNorm n=1 := by
    dsimp [n,sqNorm]
    have hv' : v.1^2+v.2^2=k^2 := hv
    field_simp [hkpos.ne']
    nlinarith only [hv']
  have hort : dot n v=0 := by
    dsimp [n,dot]
    field_simp [hkpos.ne']
    ring
  have hz : z ≤ 1 := (div_le_one hkpos).2 hvyk
  have hvz : v.2=k*z := by dsimp [z]; field_simp [hkpos.ne']
  obtain ⟨α,scale,hα0,hα1,hscale,hopp⟩ := opposite_ray radiusMajorant_pos hp hq hw hpq
    htri
  have hnormal : length w ≤ length (vsub (vsmul L n) m) := by
    apply third_le_normal_distance ⟨hα0,hα1⟩ hscale hopp
    · rw [← hpv]
      exact hwp
    · rw [← hqv]
      exact hwq
    · exact hv
    · exact hL2
    · exact hn
    · exact hort
  let P := length (vsub (vsmul L n) (c,0))
  let Q := Real.sqrt (L^2-s^2+2*s*k*z)
  have hvsq : sqDist v (0,s)=k^2+s^2-2*s*k*z := by
    have he : sqDist v (0,s)=sqNorm v+s^2-2*s*v.2 := by dsimp [sqDist,sqNorm]; ring
    rw [he,hv,hvz]
    ring
  have hQrad : 0 ≤ L^2-s^2+2*s*k*z := by
    rw [hvsq] at hanchor
    nlinarith only [hanchor,hmx,hL2]
  have hQ2 : Q^2=L^2-s^2+2*s*k*z := Real.sq_sqrt hQrad
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hmQ : length (vsub m (c,0)) ≤ Q := by
    apply length_le_of_sq_le hQ0
    change sqDist m (c,0) ≤ Q^2
    rw [hvsq] at hanchor
    nlinarith only [hanchor,hQ2,hL2]
  have htriangle := length_vsub_triangle (vsmul L n) (c,0) m
  rw [length_vsub_swap (c,0) m] at htriangle
  have htotal : length w ≤ P+Q := by linarith only [hnormal,htriangle,hmQ]
  have hP2 : P^2=4*U^2-k^2+c^2-2*c*L*z := by
    change length (vsub (vsmul L n) (c,0))^2=_
    rw [length_sq]
    have he : sqNorm (vsub (vsmul L n) (c,0))=L^2*sqNorm n+c^2-2*c*L*n.1 := by
      dsimp [sqNorm,vsub,vsmul]
      ring
    rw [he,hn,mul_one,hL2]
  have hdir := direction_bound hs hc hunit ⟨hklo,hkU⟩ hz
    (length_nonneg _) hQ0 hP2 (by nlinarith only [hQ2,hL2])
  have hreal : 0 ≤ 4*U^2-(s-k)^2 := by
    have hz0 := sub_nonneg.mpr hz
    have hsk := mul_nonneg (show 0 ≤ s by linarith [hs.1]) hk0
    have hprod := mul_nonneg hsk hz0
    nlinarith only [hQrad,hL2,hprod]
  have hlength := edge_length_bound hs.1 ⟨hk0,hkU⟩ hreal
  linarith only [htotal,hdir,hlength]

/-- Actual long-fan consumer after a common isometry has put the two
outer anchors at (cos πH,±sin πH).  The common rotation preserves all
input witnesses and distances.  The physical opposite responsibility arc
is consumed directly by the whole-domain scalar theorem. -/
theorem excludes {p q w : Point} {H a : ℝ}
    (hH : DiskCovering.N14.Lower.Classification.Fan5Scalar.Domain H) (ha : DiskCovering.N14.Lower.Classification.CapacityScalar.Physical radiusMajorant a)
    (hbudget : 1-H-4*responsibilityCap ≤ a)
    (hp : radiusMajorant^2 < sqNorm p) (hq : radiusMajorant^2 < sqNorm q)
    (hw : 0 < sqNorm w) (htri : InTriangle p q w (0,0))
    (hpq : sqDist p q ≤ 4*radiusMajorant^2)
    (hwp : sqDist w p ≤ 4*radiusMajorant^2)
    (hwq : sqDist w q ≤ 4*radiusMajorant^2)
    (hap : sqDist p (DiskCovering.N14.Lower.Classification.Fan5Scalar.C H,DiskCovering.N14.Lower.Classification.Fan5Scalar.S H) ≤ 4*radiusMajorant^2)
    (haq : sqDist q (DiskCovering.N14.Lower.Classification.Fan5Scalar.C H,-DiskCovering.N14.Lower.Classification.Fan5Scalar.S H) ≤ 4*radiusMajorant^2)
    (hlower : DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant a-radiusMajorant ≤ length w) : False := by
  have he := DiskCovering.N14.Lower.Classification.Fan5Scalar.domain_enclosures hH
  have hupper := three_witness_upper ⟨he.2.1,he.2.2.1⟩
    ⟨by linarith [he.2.2.2.1],he.2.2.2.2⟩ (DiskCovering.N14.Lower.Classification.Fan5Scalar.unit H)
    hp hq hw htri hpq hwp hwq hap haq
  exact DiskCovering.N14.Lower.Classification.Fan5Scalar.excludes hH ha hbudget hupper hlower

theorem triangle_rotate {p q w : Point} (θ : ℝ)
    (h : InTriangle p q w (0,0)) :
    InTriangle (Geometry.UnitDiskVoronoi.rotatePoint θ p) (Geometry.UnitDiskVoronoi.rotatePoint θ q)
      (Geometry.UnitDiskVoronoi.rotatePoint θ w) (0,0) := by
  obtain ⟨b,hb,hs,hx,hy⟩ := h
  refine ⟨b,hb,hs,?_,?_⟩
  · simp [Fin.sum_univ_succ] at hx hy ⊢
    dsimp [Geometry.UnitDiskVoronoi.rotatePoint]
    linear_combination Real.cos (2*Real.pi*θ)*hx-Real.sin (2*Real.pi*θ)*hy
  · simp [Fin.sum_univ_succ] at hx hy ⊢
    dsimp [Geometry.UnitDiskVoronoi.rotatePoint]
    linear_combination Real.sin (2*Real.pi*θ)*hx+Real.cos (2*Real.pi*θ)*hy

theorem excludes_rotated {p q w : Point} {H a β : ℝ}
    (hH : DiskCovering.N14.Lower.Classification.Fan5Scalar.Domain H) (ha : DiskCovering.N14.Lower.Classification.CapacityScalar.Physical radiusMajorant a)
    (hbudget : 1-H-4*responsibilityCap ≤ a)
    (hp : radiusMajorant^2 < sqNorm p) (hq : radiusMajorant^2 < sqNorm q)
    (hw : 0 < sqNorm w) (htri : InTriangle p q w (0,0))
    (hpq : sqDist p q ≤ 4*radiusMajorant^2)
    (hwp : sqDist w p ≤ 4*radiusMajorant^2)
    (hwq : sqDist w q ≤ 4*radiusMajorant^2)
    (hap : sqDist p (Geometry.UnitDiskVoronoi.boundaryPoint (β+H/2)) ≤ 4*radiusMajorant^2)
    (haq : sqDist q (Geometry.UnitDiskVoronoi.boundaryPoint (β-H/2)) ≤ 4*radiusMajorant^2)
    (hlower : DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant a-radiusMajorant ≤ length w) : False := by
  let rot := Geometry.UnitDiskVoronoi.rotatePoint (-β)
  have hplus : rot (Geometry.UnitDiskVoronoi.boundaryPoint (β+H/2))=
      (DiskCovering.N14.Lower.Classification.Fan5Scalar.C H,DiskCovering.N14.Lower.Classification.Fan5Scalar.S H) := by
    dsimp only [rot]
    rw [Geometry.UnitDiskVoronoi.rotatePoint_boundaryPoint]
    have he : β+H/2+(-β)=H/2 := by ring
    rw [he]
    apply Prod.ext <;> dsimp [Geometry.UnitDiskVoronoi.boundaryPoint,DiskCovering.N14.Lower.Classification.Fan5Scalar.C,DiskCovering.N14.Lower.Classification.Fan5Scalar.S]
    all_goals congr 1; ring
  have hminus : rot (Geometry.UnitDiskVoronoi.boundaryPoint (β-H/2))=
      (DiskCovering.N14.Lower.Classification.Fan5Scalar.C H,-DiskCovering.N14.Lower.Classification.Fan5Scalar.S H) := by
    dsimp only [rot]
    rw [Geometry.UnitDiskVoronoi.rotatePoint_boundaryPoint]
    have he : β-H/2+(-β)= -(H/2) := by ring
    rw [he]
    have he' : 2*Real.pi* -(H/2)= -(Real.pi*H) := by ring
    simp [Geometry.UnitDiskVoronoi.boundaryPoint,DiskCovering.N14.Lower.Classification.Fan5Scalar.C,DiskCovering.N14.Lower.Classification.Fan5Scalar.S,he']
  apply excludes hH ha hbudget
    (p := rot p) (q := rot q) (w := rot w)
  · simpa [rot,Geometry.UnitDiskVoronoi.sqNorm_rotatePoint] using hp
  · simpa [rot,Geometry.UnitDiskVoronoi.sqNorm_rotatePoint] using hq
  · simpa [rot,Geometry.UnitDiskVoronoi.sqNorm_rotatePoint] using hw
  · exact triangle_rotate (-β) htri
  · simpa [rot,Geometry.Radial.BoundaryPhase.sqDist_rotatePoint] using hpq
  · simpa [rot,Geometry.Radial.BoundaryPhase.sqDist_rotatePoint] using hwp
  · simpa [rot,Geometry.Radial.BoundaryPhase.sqDist_rotatePoint] using hwq
  · rw [← hplus]
    simpa [rot,Geometry.Radial.BoundaryPhase.sqDist_rotatePoint] using hap
  · rw [← hminus]
    simpa [rot,Geometry.Radial.BoundaryPhase.sqDist_rotatePoint] using haq
  · simpa [rot,length,Geometry.UnitDiskVoronoi.sqNorm_rotatePoint] using hlower

/-- Fully geometric consumer: radial coverage comes from the original
three BII disks and the endpoint rods use their original witnesses.
Neither origin-in-triangle nor an asymmetric scalar bound is an input. -/
theorem excludes_of_radial {w : Fin 3 → Point} {ρ H a β : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < radiusMajorant)
    (hH : DiskCovering.N14.Lower.Classification.Fan5Scalar.Domain H) (ha : DiskCovering.N14.Lower.Classification.CapacityScalar.Physical radiusMajorant a)
    (hbudget : 1-H-4*responsibilityCap ≤ a)
    (hout : ∀ i, radiusMajorant^2 < sqNorm (w i))
    (hcover : ∀ e : Point, sqNorm e=1 →
      ∃ i t, 0<t ∧ sqDist (vsmul t e) (w i) ≤ ρ^2)
    (hpq : sqDist (w 0) (w 1) ≤ 4*radiusMajorant^2)
    (hwp : sqDist (w 2) (w 0) ≤ 4*radiusMajorant^2)
    (hwq : sqDist (w 2) (w 1) ≤ 4*radiusMajorant^2)
    (hap : sqDist (w 0) (Geometry.UnitDiskVoronoi.boundaryPoint (β+H/2)) ≤ 4*radiusMajorant^2)
    (haq : sqDist (w 1) (Geometry.UnitDiskVoronoi.boundaryPoint (β-H/2)) ≤ 4*radiusMajorant^2)
    (hlower : DiskCovering.N14.Lower.Classification.CapacityScalar.t radiusMajorant a-radiusMajorant ≤ length (w 2)) : False := by
  have houtside (i : Fin 3) : ρ < length (w i) := by
    have hU : radiusMajorant < length (w i) := by
      by_contra hn
      have hsq := pow_le_pow_left₀ (length_nonneg _) (le_of_not_gt hn) 2
      rw [length_sq] at hsq
      linarith [hout i]
    exact hρ.trans hU
  have htri := triangle_of_radial_disks w ρ hρ0 houtside hcover
  apply excludes_rotated hH ha hbudget (hout 0) (hout 1)
    (lt_of_le_of_lt (sq_nonneg radiusMajorant) (hout 2)) htri
    hpq hwp hwq hap haq hlower

end
end DiskCovering.N14.Lower.Classification.Fan5Witness
