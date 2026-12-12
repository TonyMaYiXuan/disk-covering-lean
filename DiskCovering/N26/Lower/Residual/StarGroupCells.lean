module

public import DiskCovering.N26.Lower.Residual.StarGroupEnvelope

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.GroupCircle
open DiskCovering.N26.Lower.Exact (workingUpper_pos)

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Radical DiskCovering.N26.Lower.Residual.Star.Envelope DiskCovering.N26.Lower.Residual.Star.Six Geometry.Circle.HarmonicCircleMass Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

structure Price where
  base : Row
  group : ℚ
  mix : ℚ
  limit : Fin 5 → ℚ

def Price.good (r : Price) : Prop :=
  r.base.positive ∧ r.base.β≤0 ∧ 0≤r.group ∧ 0≤r.mix ∧ r.mix≤1

instance (r : Price) : Decidable r.good := by unfold Price.good; infer_instance

structure Source extends Association where
  repeated : Bool
  guarded : Bool
  delta : ℝ
  separation : 2<delta
  projectedOwner : |O-delta|≤X

def Source.role (s : Source) : Fin 5 :=
  if s.repeated then (if s.near then 3 else 4) else if s.near then (if s.guarded then 1 else 0) else 2

def Price.cost (r : Price) (s : Source) : ℝ :=
  let J := r.base.star s.toAssociation
  let h := r.base.phi s.T
  let p := r.base.owner s.O
  let M := wideMass (r.base.β:ℝ) (r.base.γ:ℝ) s.O s.delta (s.X^2)
  if s.repeated then
    (1-(r.mix:ℝ))*angle s.w s.x+(r.mix:ℝ)*Real.arcsin (2/s.O)/2+h+p/2+
      (r.group:ℝ)*M/2+(r.base.μ:ℝ)*J
  else angle s.w s.x+h+p+(if s.guarded then (r.base.μ:ℝ) else (r.base.μ:ℝ)+(r.group:ℝ))*J

def Price.cell (r : Price) (t : Bounds) (v w lo hi : ℚ) : Bool :=
  let o : Bounds := ⟨lo,hi⟩
  let a := endpointUp o t
  let p := r.base.ownerUp o
  let h := r.base.phiUp t
  let e := a+h+p
  let f := (1-r.mix)*a+r.mix*radiusCap (lo/2)/2+h+p/2+r.group*w/2
  decide (t.hi<lo-2 ∨ (2<lo ∧ 1<t.lo ∧ e≤r.limit 2 ∧ f≤r.limit 4 ∧
    (2+r.base.hi<t.lo ∨ (e+(r.base.μ+r.group)*v≤r.limit 0 ∧
      e+r.base.μ*v≤r.limit 1 ∧ f+r.base.μ*v≤r.limit 3))))

private theorem far_not_near {r : Price} {t : Bounds} {s : Source}
    (ht : Contains t s.T) (hx : s.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ))
    (hn : s.near=true) (bad : 2+r.base.hi<t.lo) : False := by
  have lo : 2+(r.base.hi:ℝ)<(t.lo:ℝ) := by exact_mod_cast bad
  linarith only [(s.bridge hn).2,(abs_le.mp s.projected).2,hx.2,ht.1,lo]

theorem Price.cell_sound (r : Price) (good : r.good) {t o : Bounds} {v w : ℚ}
    (cell : r.cell t v w o.lo o.hi=true) (s : Source) (ht : Contains t s.T)
    (ho : Contains o s.O) (hx : s.X∈Set.Icc (r.base.lo:ℝ) (r.base.hi:ℝ))
    (star : s.near=true → r.base.star s.toAssociation≤(v:ℝ))
    (wide : (r.group:ℝ)*wideMass (r.base.β:ℝ) (r.base.γ:ℝ) s.O s.delta (s.X^2)≤(r.group:ℝ)*(w:ℝ)) :
    r.cost s≤(r.limit s.role:ℝ) := by
  simp only [Price.cell,decide_eq_true_eq] at cell
  rcases cell with bad|⟨ol,tl,far,rep,near⟩
  · have b : (t.hi:ℝ)<(o.lo:ℝ)-2 := by exact_mod_cast bad
    linarith only [b,ht.2,ho.1,s.feasible]
  have pos : (0:ℝ)<(o.lo:ℝ) := by exact_mod_cast (show (0:ℚ)<o.lo by linarith)
  have op := r.base.owner_sound good.1 (by linarith : 0<o.lo) ho
  have tp := r.base.phi_sound good.1 (by linarith : 0<t.lo) ht
  have a := endpointUp_sound ol tl
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right ho.1 1) workingUpper_pos.le).trans s.actual_w)
    (s.actual_t ▸ ht) s.actual_rod
  have angleO : Real.arcsin (2/s.O)≤(radiusCap (o.lo/2):ℝ) := by
    have cap := radiusCap_sound (show 1<o.lo/2 by linarith)
    have compare : 2/s.O≤1/((o.lo/2:ℚ):ℝ) := by
      push_cast
      rw [one_div_div]
      exact div_le_div_of_nonneg_left (by norm_num) pos ho.1
    exact (Real.arcsin_le_arcsin compare).trans cap
  let e := (endpointUp o t:ℝ)+(r.base.phiUp t:ℝ)+(r.base.ownerUp o:ℝ)
  let f := (1-(r.mix:ℝ))*(endpointUp o t:ℝ)+(r.mix:ℝ)*(radiusCap (o.lo/2):ℝ)/2+
    (r.base.phiUp t:ℝ)+(r.base.ownerUp o:ℝ)/2+(r.group:ℝ)*(w:ℝ)/2
  have e0 : angle s.w s.x+r.base.phi s.T+r.base.owner s.O≤e :=
    add_le_add (add_le_add a tp) op
  have θ₀ : (0:ℝ)≤r.mix := by exact_mod_cast good.2.2.2.1
  have θ₁ : (r.mix:ℝ)≤1 := by exact_mod_cast good.2.2.2.2
  have μ₀ : (0:ℝ)≤r.base.μ := by exact_mod_cast good.1.2.2.2.2.2.1
  have u₀ : (0:ℝ)≤r.group := by exact_mod_cast good.2.2.1
  have f0 : (1-(r.mix:ℝ))*angle s.w s.x+(r.mix:ℝ)*Real.arcsin (2/s.O)/2+
      r.base.phi s.T+r.base.owner s.O/2+
      (r.group:ℝ)*wideMass (r.base.β:ℝ) (r.base.γ:ℝ) s.O s.delta (s.X^2)/2≤f := by
    dsimp only [f]; linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr θ₁),
      mul_le_mul_of_nonneg_left angleO θ₀,tp,op,wide]
  have ef : e≤(r.limit 2:ℝ) := by dsimp [e]; exact_mod_cast far
  have ff : f≤(r.limit 4:ℝ) := by dsimp [f]; exact_mod_cast rep
  cases n : s.near with
  | false =>
    have zero : r.base.star s.toAssociation=0 := by simp [Six.Row.star,n]
    cases z : s.repeated with
    | false => simpa [Price.cost,Source.role,n,z,zero] using e0.trans ef
    | true => simpa [Price.cost,Source.role,n,z,zero] using f0.trans ff
  | true =>
    rcases near with out|⟨n0,n1,n3⟩
    · exact False.elim (far_not_near ht hx n out)
    have k0 : e+((r.base.μ:ℝ)+(r.group:ℝ))*(v:ℝ)≤(r.limit 0:ℝ) := by dsimp [e]; exact_mod_cast n0
    have k1 : e+(r.base.μ:ℝ)*(v:ℝ)≤(r.limit 1:ℝ) := by dsimp [e]; exact_mod_cast n1
    have k3 : f+(r.base.μ:ℝ)*(v:ℝ)≤(r.limit 3:ℝ) := by dsimp [f]; exact_mod_cast n3
    have paid := mul_le_mul_of_nonneg_left (star n) μ₀
    have both := mul_le_mul_of_nonneg_left (star n) (add_nonneg μ₀ u₀)
    cases z : s.repeated with
    | true => simp only [Price.cost,Source.role,z,n,ite_true]; linarith only [f0,k3,paid]
    | false =>
      cases h : s.guarded <;> simp only [Price.cost,Source.role,z,n,h,Bool.false_eq_true,ite_false,ite_true] <;>
        first | linarith only [e0,k0,both] | linarith only [e0,k1,paid]

end
end DiskCovering.N26.Lower.Residual.Star.GroupCircle
