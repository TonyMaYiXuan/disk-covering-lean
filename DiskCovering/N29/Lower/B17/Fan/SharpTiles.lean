module

public import DiskCovering.N29.Lower.B17.Fan.ChordBank
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
section
/-! Validated radius-dependent handover angles on the 128 closed owner
intervals. Each interval uses its quadratic minimum, including a possible
interior tangency to the target circle. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs
open DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Exact.Interval.ScalarTrigInterval Exact.Interval

def window (i : Fin 128) : Bounds := ⟨ownerGrid 128 i.val,ownerGrid 128 (i.val+1)⟩
def clip (l h x : ℚ) := max l (min h x)
def valid (W : Bounds) (t : ℚ) := let C := (atPoint t).cos.hi; let z := clip W.lo W.hi (q*C)
  decide (0<W.lo ∧ W.lo≤W.hi ∧ 0≤t ∧ t≤1/2 ∧
    0≤q^2-1+z^2-2*q*C*z)

theorem sound {W : Bounds} {t : ℚ} (h : valid W t=true) {u : ℝ} (hu : Contains W u) :
    foot u≤Real.pi*(t:ℝ) := by
  obtain ⟨wp,order,tl,th,positive⟩ := of_decide_eq_true h
  let C := (atPoint t).cos.hi
  have trig := (sample_sound (t:=t) ⟨tl,th⟩).2.2
  have qp : (0:ℝ)<q := by norm_num [q]
  have up : 0<u := (show (0:ℝ)<W.lo by exact_mod_cast wp).trans_le hu.1
  have quad := quadratic_min (C:=(q:ℝ)*(C:ℝ)) hu.1 hu.2
  let z := clip W.lo W.hi (q*C)
  have raw : 0≤(q:ℝ)^2-1+(z:ℝ)^2-2*(q:ℝ)*(C:ℝ)*(z:ℝ) := by exact_mod_cast positive
  have e : (z:ℝ)=max (W.lo:ℝ) (min (W.hi:ℝ) ((q:ℝ)*(C:ℝ))) := by dsimp [z,clip];push_cast;rfl
  rw [←e] at quad
  have ratio : (C:ℝ)≤((q:ℝ)^2+u^2-1)/(2*(q:ℝ)*u) := (le_div_iff₀ (by positivity)).mpr (by nlinarith only [quad,raw])
  have cos := Real.arccos_le_arccos (trig.trans ratio)
  have m0 := mul_nonneg Real.pi_pos.le (show (0:ℝ)≤t by exact_mod_cast tl)
  have m1 := mul_le_mul_of_nonneg_left (show (t:ℝ)≤1 by exact_mod_cast (show t≤1 by linarith only [th])) Real.pi_pos.le
  simpa only [foot,Real.arccos_cos m0 (by simpa using m1)] using cos

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs
open DiskCovering.Exact.Certificate
def cutsPayload : CompactStream.Payload := ⟨128, String.intercalate "" [
    "0^8S*0^5bm2L/TMLkkHA097(G,vBTGL-ug4jXs3=v3f7]%H3Q[)tt1_OBrLV-PgRQ4M!t?#9%WTML-KLOePfyPB9:y[XV;0L$TP1IUJ6MQLu:a5S.32ki/#)",
    "3.M@-Z*FgB!aZ(o:4bLJLsLrxbHhVR.Ky$g)8o@g.P(Px#gth;2[G]Y0J.Q"
  ]⟩
def cuts : Array Nat := (cutsPayload.decode.getD #[]).map Int.toNat
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort
open Exact.Interval Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary

def fullShell (i : Fin 256) : Bounds := ⟨shellGrid 256 i.val,shellGrid 256 (i.val+1)⟩
def minShell (S U : Bounds) := max S.lo (U.lo-2)
def blank (S U : Bounds) := decide (441631/100000<S.lo ∨ S.hi<minShell S U ∨ U.hi+2<S.lo)
def cosMax (t : ℚ) := if t≤1/2 then (atPoint t).cos.hi else -(atPoint (1-t)).cos.lo

theorem cos_hi {t : ℚ} (lo : 0≤t) (hi : t≤1) : Real.cos (Real.pi*(t:ℝ))≤(cosMax t:ℝ) := by
  by_cases h : t≤1/2
  · rw [cosMax,ite_eq_left h]
    exact (sample_sound ⟨lo,h⟩).2.2
  · have r := (sample_sound (t:=1-t) ⟨sub_nonneg.mpr hi,by linarith only [lt_of_not_ge h]⟩).2.1
    have e : Real.pi*((1-t:ℚ):ℝ)=Real.pi-Real.pi*(t:ℝ) := by push_cast;ring
    rw [e,Real.cos_pi_sub] at r
    rw [cosMax,ite_eq_right h,Rat.cast_neg]
    simpa only [neg_neg] using neg_le_neg r

def guardAt (e : ℚ) (S U : Bounds) (A B v : ℚ) : Bool :=
  let l := minShell S U
  let ca := cosMax A
  let cb := cosMax B
  let z := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs.clip l S.hi (U.lo*ca)
  decide (0<S.lo ∧ 2<U.lo ∧ S.hi<U.lo ∧ S.hi*U.hi≤2*(price-eta) ∧
    0≤A ∧ A≤1/2 ∧ 0≤B ∧ B≤1 ∧
    2*U.lo*ca*z≤U.lo^2+z^2-4 ∧ 4*S.hi*cb≤U.lo^2-S.hi^2-4 ∧
    (price-eta)*piBounds.hi*A+e*piBounds.hi*B-l*U.lo*(atPoint A).sin.lo/2≤v)

def guard (S U : Bounds) (A B v : ℚ) : Bool := guardAt eta S U A B v

private theorem min_radius {s u a v : ℝ} (s0 : 0≤s) (u0 : 0≤u) (vr : v∈Set.Icc (0:ℝ) 2)
    (dist : v^2=(u-s)^2+2*u*s*(1-Real.cos a)) : |u-s|≤2 := by
  have x := mul_nonneg (show 0≤2*u*s by positivity) (sub_nonneg.mpr (Real.cos_le_one a))
  have y := (sq_le_sq₀ vr.1 (by norm_num : (0:ℝ)≤2)).mpr vr.2
  exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs];nlinarith only [dist,x,y])

theorem sharp_guard_for (e : ℚ) (he : 0≤e) {S U : Bounds} {A B v : ℚ} {s u g : ℝ} (checked : guardAt e S U A B v=true)
    (hs : Contains S s) (hu : Contains U u) (chart : DomainFor (e:ℝ) s u g) : |g|≤(v:ℝ) := by
  unfold guardAt at checked
  dsimp only at checked
  obtain ⟨s0,u2,inside,rate,al,ah,bl,bh,qa,qb,pay⟩ := of_decide_eq_true checked
  obtain ⟨a,b,V,ar,br,vr,xx,yy,rod,eq⟩ := chart.values
  have sp := (show (0:ℝ)<S.lo by exact_mod_cast s0).trans_le hs.1
  have up : (2:ℝ)<U.lo := by exact_mod_cast u2
  have σp : (0:ℝ)<U.lo := by linarith only [up]
  have inner : s<(U.lo:ℝ) := hs.2.trans_lt (by exact_mod_cast inside)
  have near := (_root_.abs_le.mp (min_radius sp.le (σp.le.trans hu.1) vr rod)).2
  have bound : (minShell S U:ℝ)≤s := by dsimp [minShell];push_cast;exact max_le hs.1 (by linarith only [near,hu.1])
  let h := (S.hi:ℝ)
  let σ := (U.lo:ℝ)
  let ca := (cosMax A:ℝ)
  let cb := (cosMax B:ℝ)
  let z := DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs.clip (minShell S U) S.hi (U.lo*cosMax A)
  have zval : (z:ℝ)=max (minShell S U:ℝ) (min h (σ*ca)) := by dsimp [z,DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanArcs.clip,h,σ,ca];push_cast;rfl
  have qm := quadratic_min (C:=σ*ca) bound hs.2
  rw [←zval] at qm
  have aa := cos_hi al (by linarith only [ah])
  have bb := cos_hi bl bh
  have q₁ : 2*σ*ca*(z:ℝ)≤σ^2+(z:ℝ)^2-4 := by
    have cast := (Rat.cast_le (K:=ℝ)).2 qa
    simpa only [σ,ca,z,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,Rat.cast_ofNat] using cast
  have qaR : 2*σ*s*Real.cos (Real.pi*(A:ℝ))≤σ^2+s^2-4 := by
    nlinarith only [q₁,qm,mul_le_mul_of_nonneg_left aa (show 0≤2*σ*s by positivity)]
  have q₂ : 4*h*cb≤σ^2-h^2-4 := by
    have cast := (Rat.cast_le (K:=ℝ)).2 qb
    simpa only [σ,h,cb,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat] using cast
  have dif := mul_nonneg (sub_nonneg.mpr hs.2) (show 0≤σ^2-4+s*h by
    nlinarith only [up,sq_nonneg (σ-2),mul_nonneg sp.le (sp.le.trans hs.2)])
  have qbR : 4*s*Real.cos (Real.pi*(B:ℝ))≤σ^2-s^2-4 := by
    apply le_of_mul_le_mul_left (a:=h) _ (sp.trans_le hs.2)
    nlinarith only [dif,mul_le_mul_of_nonneg_right q₂ sp.le,
      mul_le_mul_of_nonneg_left bb (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) sp.le) (sp.le.trans hs.2))]
  have ad0 := mul_nonneg Real.pi_pos.le (show (0:ℝ)≤A by exact_mod_cast al)
  have arange : (A:ℝ)≤1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).2 ah
  have ad1 := mul_le_mul_of_nonneg_left arange Real.pi_pos.le
  have bd0 := mul_nonneg Real.pi_pos.le (show (0:ℝ)≤B by exact_mod_cast bl)
  have bd1 := mul_le_mul_of_nonneg_left (show (B:ℝ)≤1 by exact_mod_cast bh) Real.pi_pos.le
  have ru := mul_le_mul hs.2 hu.2 (σp.le.trans hu.1) (sp.le.trans hs.2)
  have r' : (S.hi:ℝ)*(U.hi:ℝ)≤2*((price:ℝ)-(eta:ℝ)) := by exact_mod_cast rate
  have full := sharp_for (e:ℝ) (by exact_mod_cast he) sp inner hu.1 (by linarith only [r',ru]) ar br vr xx yy rod eq
    ⟨ad0,by linarith only [ad1]⟩ ⟨bd0,by linarith only [bd1]⟩ qaR qbR
  have sin := (sample_sound ⟨al,ah⟩).1.1
  have sin0 : (0:ℝ)≤(atPoint A).sin.lo := by change 0≤((max 0 _ : ℚ):ℝ);exact_mod_cast le_max_left (0:ℚ) _
  have low0 : (0:ℝ)≤minShell S U := by dsimp [minShell];push_cast;exact (show (0:ℝ)≤S.lo by exact_mod_cast s0.le).trans (le_max_left _ _)
  have hprod := mul_le_mul (mul_le_mul_of_nonneg_right bound σp.le) sin sin0 (mul_nonneg sp.le σp.le)
  have Aπ := mul_le_mul_of_nonneg_right pi_contains.2 (show (0:ℝ)≤A by exact_mod_cast al)
  have Bπ := mul_le_mul_of_nonneg_right pi_contains.2 (show (0:ℝ)≤B by exact_mod_cast bl)
  have qq : ((price:ℝ)-(eta:ℝ))*(piBounds.hi:ℝ)*(A:ℝ)+(e:ℝ)*(piBounds.hi:ℝ)*(B:ℝ)-
      (minShell S U:ℝ)*σ*((atPoint A).sin.lo:ℝ)/2≤(v:ℝ) := by
    have cast := (Rat.cast_le (K:=ℝ)).2 pay
    simpa only [σ,Rat.cast_mul,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat] using cast
  linarith only [full,qq,hprod,mul_le_mul_of_nonneg_left Aπ (show 0≤(price:ℝ)-(eta:ℝ) by norm_num [price,eta]),
    mul_le_mul_of_nonneg_left Bπ (show 0≤(e:ℝ) by exact_mod_cast he)]

theorem sharp_guard {S U : Bounds} {A B v : ℚ} {s u g : ℝ} (checked : guard S U A B v=true)
    (hs : Contains S s) (hu : Contains U u) (chart : EndpointDomain s u g) : |g|≤(v:ℝ) := sharp_guard_for eta (by norm_num [eta]) checked hs hu chart

theorem blank_impossible {S U : Bounds} {s u g e : ℝ} (h : blank S U=true) (sc : s≤441631/100000)
    (sp : 0≤s) (up : 0≤u) (hs : Contains S s) (hu : Contains U u) (chart : DomainFor e s u g) : False := by
  obtain ⟨a,b,v,_,_,vr,_,_,dist,_⟩ := chart.values
  obtain ⟨l,r⟩ := _root_.abs_le.mp (min_radius sp up vr dist)
  unfold blank at h
  rcases of_decide_eq_true h with h | h | h
  · have q : (441631/100000:ℝ)<S.lo := by
      simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_lt (K:=ℝ)).2 h
    linarith only [q,hs.1,sc]
  · have q : (S.hi:ℝ)<(minShell S U:ℝ) := by exact_mod_cast h
    have mx : (minShell S U:ℝ)≤s := by dsimp [minShell];push_cast;exact max_le hs.1 (by linarith only [r,hu.1])
    linarith only [q,mx,hs.2]
  · have q : (U.hi:ℝ)+2<S.lo := by exact_mod_cast h
    linarith only [q,l,hu.2,hs.1]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort
