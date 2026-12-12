module

public import DiskCovering.N26.Lower.Residual.StarTerminalArc

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Terminal
open DiskCovering.N26.Lower.Exact (workingUpper_pos)

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Radical DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Six Geometry.Circle.HarmonicCircleMass Geometry.Basic.VectorAngle DiskCovering.N26.Lower.Residual.Star.GroupCircle
open scoped Classical BigOperators
noncomputable section

structure Tariff extends Price where
  middle : ℚ

structure Position extends Source where
  common : Bool
  commonNear : common=true → near=true

def Tariff.cap (r : Tariff) (s : Position) := if s.repeated && s.common then r.middle else r.limit s.role

def Tariff.cost (r : Tariff) (s : Position) : ℝ :=
  let J := r.base.star s.toAssociation
  let φ := r.base.phi s.T
  let M := (r.group:ℝ)*wideMass (r.base.β:ℝ) (r.base.γ:ℝ) s.O s.delta (s.X^2)
  let owner := r.base.owner s.O
  if s.repeated then (1-(r.mix:ℝ))*angle s.w s.x+φ+(r.base.μ:ℝ)*J+
    (if s.common then (13:ℝ)/20*(owner+M) else (7:ℝ)/20*(owner+M)+(r.mix:ℝ)*aperture s.O s.T)
  else angle s.w s.x+φ+owner+(if s.guarded then (r.base.μ:ℝ) else (r.base.μ:ℝ)+(r.group:ℝ))*J

def terminalUp (o t : Bounds) : ℚ :=
  arccosUp ((o.lo^2+t.lo^2-4)/(2*o.hi*t.hi))

theorem terminalUp_sound {o t : Bounds} {O T : ℝ} (ol : 2<o.lo) (tl : 1<t.lo)
    (ho : Contains o O) (ht : Contains t T) : aperture O T≤(terminalUp o t:ℝ) := by
  apply arccosUp_sound
  push_cast
  have op := (show (2:ℝ)<o.lo by exact_mod_cast ol).trans_le ho.1
  have tp := (show (1:ℝ)<t.lo by exact_mod_cast tl).trans_le ht.1
  have opl : (0:ℝ)≤o.lo := by exact_mod_cast (show (0:ℚ)≤o.lo by linarith)
  have tpl : (0:ℝ)≤t.lo := by exact_mod_cast (show (0:ℚ)≤t.lo by linarith)
  have oh : 0<(o.hi:ℝ) := by linarith only [op,ho.2]
  have th : 0<(t.hi:ℝ) := by linarith only [tp,ht.2]
  have num : (o.lo:ℝ)^2+(t.lo:ℝ)^2-4≤O^2+T^2-4 := by
    nlinarith only [mul_self_le_mul_self opl ho.1,mul_self_le_mul_self tpl ht.1]
  have pos : 0≤O^2+T^2-4 := by
    nlinarith only [mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) op.le,sq_nonneg T]
  calc
    _ ≤ (O^2+T^2-4)/(2*(o.hi:ℝ)*(t.hi:ℝ)) := div_le_div_of_nonneg_right num (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left pos (by positivity)
      (by nlinarith only [mul_le_mul ho.2 ht.2 (by linarith : 0≤T) oh.le])

def Tariff.cell (r : Tariff) (t : Bounds) (v w l h : ℚ) : Bool :=
  let o : Bounds := ⟨l,h⟩
  let a := endpointUp o t
  let own := r.base.ownerUp o
  let sh := r.base.phiUp t
  let e := a+sh+own
  let P := own+r.group*w
  let base := (1-r.mix)*a+sh
  let last := base+(7:ℚ)/20*P+r.mix*terminalUp o t
  let mid := base+(13:ℚ)/20*P
  decide (t.hi<l-2 ∨ (2<l ∧ 1<t.lo ∧ e≤r.limit 2 ∧ last≤r.limit 4 ∧
    (2+r.base.hi<t.lo ∨ (e+(r.base.μ+r.group)*v≤r.limit 0 ∧ e+r.base.μ*v≤r.limit 1 ∧
      last+r.base.μ*v≤r.limit 3 ∧ mid+r.base.μ*v≤r.middle))))

theorem Tariff.cell_sound (r : Tariff) (good : r.good) {o t : Bounds} {v w : ℚ}
    (test : r.cell t v w o.lo o.hi=true) (s : Position) (ht : Contains t s.T) (ho : Contains o s.O)
    (hx : s.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ))
    (star : s.near=true → r.base.star s.toAssociation≤(v:ℝ)) (wide : r.covered s.toSource w) :
    r.cost s≤(r.cap s:ℝ) := by
  simp only [Tariff.cell,decide_eq_true_eq] at test
  rcases test with empty|⟨ol,tl,far,rep,near⟩
  · have e : (t.hi:ℝ)<(o.lo:ℝ)-2 := by exact_mod_cast empty
    linarith only [e,ht.2,ho.1,s.feasible]
  let O := r.base.ownerUp o
  let φ := r.base.phiUp t
  let e := endpointUp o t
  let P := O+r.group*w
  let b := (1-r.mix)*e+φ
  let q := b+7/20*P+r.mix*terminalUp o t
  let m := b+13/20*P
  have op := r.base.owner_sound good.1 (by linarith : 0<o.lo) ho
  have sh := r.base.phi_sound good.1 (by linarith : 0<t.lo) ht
  have a := endpointUp_sound ol tl
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right ho.1 1) workingUpper_pos.le).trans s.actual_w)
    (s.actual_t ▸ ht) s.actual_rod
  have g : (0:ℝ)≤r.group := by exact_mod_cast good.2.2.1
  have θ : (0:ℝ)≤r.mix := by exact_mod_cast good.2.2.2.1
  have one : 0≤1-(r.mix:ℝ) := sub_nonneg.mpr (by exact_mod_cast good.2.2.2.2)
  have μ : (0:ℝ)≤r.base.μ := by exact_mod_cast good.1.2.2.2.2.2.1
  have K := mul_le_mul_of_nonneg_left (terminalUp_sound ol tl ho ht) θ
  have E := mul_le_mul_of_nonneg_left a one
  unfold GroupCircle.Price.covered at wide
  have L : (1-(r.mix:ℝ))*angle s.w s.x+r.base.phi s.T+
      7/20*(r.base.owner s.O+(r.group:ℝ)*wideMass (r.base.β:ℝ) (r.base.γ:ℝ) s.O s.delta (s.X^2))+
      (r.mix:ℝ)*aperture s.O s.T≤(q:ℝ) := by
    change _ ≤ (((1-r.mix)*endpointUp o t+r.base.phiUp t+
      (7:ℚ)/20*(r.base.ownerUp o+r.group*w)+r.mix*terminalUp o t:ℚ):ℝ)
    push_cast; linarith only [E,sh,op,wide,K]
  have M : (1-(r.mix:ℝ))*angle s.w s.x+r.base.phi s.T+
      13/20*(r.base.owner s.O+(r.group:ℝ)*wideMass (r.base.β:ℝ) (r.base.γ:ℝ) s.O s.delta (s.X^2))≤(m:ℝ) := by
    change _ ≤ (((1-r.mix)*endpointUp o t+r.base.phiUp t+(13:ℚ)/20*(r.base.ownerUp o+r.group*w):ℚ):ℝ)
    push_cast; linarith only [E,sh,op,wide]
  have nor := add_le_add (add_le_add a sh) op
  have lf : (q:ℝ)≤(r.limit 4:ℝ) := by exact_mod_cast rep
  have nf : (e:ℝ)+(φ:ℝ)+(O:ℝ)≤(r.limit 2:ℝ) := by exact_mod_cast far
  cases hn : s.near with
  | false =>
    have hc : s.common=false := by cases hc : s.common <;> simp_all [s.commonNear]
    have zero : r.base.star s.toAssociation=0 := by simp [Six.Row.star,hn]
    cases hr : s.repeated <;> cases hg : s.guarded <;>
      simp only [Tariff.cost,Tariff.cap,GroupCircle.Source.role,hn,hc,hg,hr,zero,mul_zero,
        Bool.false_eq_true,ite_false,ite_true,Bool.and_false,add_zero] <;> linarith only [nor,nf,L,lf]
  | true =>
    rcases near with outside|⟨c0,c1,c3,c5⟩
    · have bad : 2+(r.base.hi:ℝ)<(t.lo:ℝ) := by exact_mod_cast outside
      linarith only [(s.bridge hn).2,(abs_le.mp s.projected).2,hx.2,ht.1,bad]
    have o0 : (e:ℝ)+(φ:ℝ)+(O:ℝ)+((r.base.μ:ℝ)+(r.group:ℝ))*(v:ℝ)≤(r.limit 0:ℝ) := by exact_mod_cast c0
    have o1 : (e:ℝ)+(φ:ℝ)+(O:ℝ)+(r.base.μ:ℝ)*(v:ℝ)≤(r.limit 1:ℝ) := by exact_mod_cast c1
    have o3 : (q:ℝ)+(r.base.μ:ℝ)*(v:ℝ)≤(r.limit 3:ℝ) := by exact_mod_cast c3
    have o5 : (m:ℝ)+(r.base.μ:ℝ)*(v:ℝ)≤(r.middle:ℝ) := by exact_mod_cast c5
    have paid := mul_le_mul_of_nonneg_left (star hn) μ
    have both := mul_le_mul_of_nonneg_left (star hn) (add_nonneg μ g)
    cases hr : s.repeated <;> cases hg : s.guarded <;> cases hc : s.common <;>
      simp only [Tariff.cost,Tariff.cap,GroupCircle.Source.role,hn,hg,hr,hc,
        Bool.false_eq_true,ite_false,ite_true,Bool.and_false,Bool.and_true] <;>
      linarith only [nor,o0,o1,L,M,o3,o5,paid,both]

end
end DiskCovering.N26.Lower.Residual.Star.Terminal
