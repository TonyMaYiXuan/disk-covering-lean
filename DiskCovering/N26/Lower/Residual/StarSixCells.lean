module

public import DiskCovering.N26.Lower.Residual.StarSixEnvelope

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.Six
open DiskCovering.N26.Lower.Exact (workingUpper_pos)

open DiskCovering.Exact.Interval DiskCovering.N26.Lower.Residual.Star.Radical DiskCovering.N26.Lower.Residual.Star.Envelope Geometry.Circle.HarmonicCircleMass Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

structure Row where
  lo : ℚ
  hi : ℚ
  β : ℚ
  γ : ℚ
  p : ℚ
  μ : ℚ
  w : Fin 4 → ℚ
  near : ℚ
  far : ℚ
  unused : ℚ

def radii (i : Fin 4) : ℚ := (27+i.val)/10

theorem radius_admissible (i : Fin 4) : 1<radii i ∧ 27/10≤radii i ∧ radii i≤3 := by
  fin_cases i <;> norm_num [radii]

def Row.phi (r : Row) (t : ℝ) : ℝ := ∑ i,(r.w i:ℝ)*testAperture (radii i:ℝ) t
def Row.phiUp (r : Row) (t : Bounds) : ℚ := ∑ i,r.w i*testUp (radii i) t
def Row.owner (r : Row) (o : ℝ) : ℝ := (r.p:ℝ)*testAperture (Q:ℝ) o+r.phi o
def Row.ownerUp (r : Row) (o : Bounds) : ℚ := r.p*testUp Q o+r.phiUp o
def Row.limit (r : Row) (n : Bool) : ℚ := if n then r.near else r.far

def Row.star (r : Row) (a : Association) : ℝ :=
  if a.near then capMass (r.β:ℝ) (r.γ:ℝ) a.T a.S (a.X^2) else 0

def Row.value (r : Row) (a : Association) : ℝ :=
  angle a.w a.x + r.phi a.T+(r.μ:ℝ)*r.star a+r.owner a.O

def Row.positive (r : Row) : Prop :=
  0≤r.lo ∧ r.lo≤r.hi ∧ r.hi≤E ∧ 0<r.γ ∧ 0≤r.p ∧ 0≤r.μ ∧
    (∀ i,0≤r.w i) ∧ 0≤1-r.γ*r.hi^2-r.β^2/(8*r.γ)

instance (r : Row) : Decidable r.positive := by unfold Row.positive; infer_instance

theorem Row.phi_sound (r : Row) (hp : r.positive) {t : Bounds} (p : 0<t.lo)
    {T : ℝ} (h : Contains t T) : r.phi T≤(r.phiUp t:ℝ) := by
  unfold Row.phi Row.phiUp
  push_cast
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (testUp_sound (radius_admissible i).1 p h) (by exact_mod_cast hp.2.2.2.2.2.2.1 i))

theorem Row.owner_sound (r : Row) (hp : r.positive) {o : Bounds} (p : 0<o.lo)
    {O : ℝ} (h : Contains o O) : r.owner O≤(r.ownerUp o:ℝ) := by
  unfold Row.owner Row.ownerUp
  push_cast
  have aperture := testUp_sound (R:=Q) (by norm_num [Q]) p h
  simp only [Q,Rat.cast_div,Rat.cast_ofNat] at aperture
  exact add_le_add (mul_le_mul_of_nonneg_left aperture
    (by exact_mod_cast hp.2.2.2.2.1)) (r.phi_sound hp p h)

def Row.cell (r : Row) (t : Bounds) (v lo hi : ℚ) : Bool :=
  let o : Bounds := ⟨lo,hi⟩
  let f := endpointUp o t+r.phiUp t+r.ownerUp o
  decide (t.hi<lo-2 ∨ (2<lo ∧ 1<t.lo ∧ f≤r.far ∧ (2+r.hi<t.lo ∨ f+r.μ*v≤r.near)))

def Row.checkT (r : Row) (t : Bounds) (v : ℚ) : Bool :=
  (decide (2+r.hi<t.lo) || Six.starCheck r.β r.γ r.lo r.hi t v) &&
    smallTree (r.cell t v) 21 (326/100) (427/100)

theorem Row.checkT_sound (r : Row) (hp : r.positive) {t : Bounds} {v : ℚ}
    (ok : r.checkT t v=true) (a : Association) (ht : Contains t a.T)
    (hx : a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) :
    r.value a≤(r.limit a.near:ℝ) := by
  obtain ⟨st,ot⟩ := Bool.and_eq_true_iff.mp ok
  have cant (hn : a.near=true) (bad : 2+r.hi<t.lo) : False := by
    have lo : 2+(r.hi:ℝ)<(t.lo:ℝ) := by exact_mod_cast bad
    linarith only [(a.bridge hn).2,(abs_le.mp a.projected).2,hx.2,ht.1,lo]
  have sc (hn : a.near=true) : r.star a≤(v:ℝ) := by
    rcases Bool.or_eq_true_iff.mp st with bad|good
    · exact False.elim (cant hn (of_decide_eq_true bad))
    · rw [Row.star,ite_eq_left hn]
      exact Six.starCheck_sound hp.2.2.2.1.le hp.1 good a ht hx hn
  apply (smallTree_sound (P:=fun O => O=a.O → r.value a≤(r.limit a.near:ℝ)) ?_ ot
    (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.o_range)) rfl
  intro lo hi box O hO eq
  subst O
  simp only [Row.cell,decide_eq_true_eq] at box
  rcases box with bad|⟨pos,tpos,far,near⟩
  · have u : (t.hi:ℝ)<(lo:ℝ)-2 := by exact_mod_cast bad
    linarith only [u,ht.2,hO.1,a.feasible]
  have loc := endpointUp_sound (o:=⟨lo,hi⟩) pos tpos
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right hO.1 1) workingUpper_pos.le).trans a.actual_w)
    (a.actual_t ▸ ht) a.actual_rod
  have hpT := r.phi_sound hp (by linarith : 0<t.lo) ht
  have hpO := r.owner_sound hp (by linarith : 0<lo) hO
  have base := add_le_add (add_le_add loc hpT) hpO
  have posM : (0:ℝ)≤r.μ := by exact_mod_cast hp.2.2.2.2.2.1
  cases hn : a.near with
  | false =>
    have f : (endpointUp ⟨lo,hi⟩ t:ℝ)+(r.phiUp t:ℝ)+(r.ownerUp ⟨lo,hi⟩:ℝ)≤(r.far:ℝ) := by exact_mod_cast far
    simpa [Row.value,Row.star,Row.limit,hn] using base.trans f
  | true =>
    rcases near with bad|good
    · exact False.elim (cant hn bad)
    · have n : (endpointUp ⟨lo,hi⟩ t:ℝ)+(r.phiUp t:ℝ)+(r.ownerUp ⟨lo,hi⟩:ℝ)+(r.μ:ℝ)*(v:ℝ)≤(r.near:ℝ) := by
        exact_mod_cast good
      simp only [Row.value,Row.limit,ite_true]
      linarith only [base,n,mul_le_mul_of_nonneg_left (sc hn) posM]

def Row.verifyTable (r : Row) : Table → ℚ → ℚ → Bool
  | .leaf v,l,h => r.checkT ⟨l,h⟩ (v/100000)
  | .split a b,l,h => r.verifyTable a l ((l+h)/2) && r.verifyTable b ((l+h)/2) h

theorem Row.verifyTable_sound (r : Row) (hp : r.positive) (f : Table) {l h : ℚ}
    (ok : r.verifyTable f l h=true) (a : Association) (ht : Contains ⟨l,h⟩ a.T)
    (hx : a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) : r.value a≤(r.limit a.near:ℝ) := by
  induction f generalizing l h with
  | leaf v => exact r.checkT_sound hp ok a ht hx
  | split left right ih jh =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases mid : a.T≤(((l+h)/2:ℚ):ℝ)
    · exact ih hl ⟨ht.1,mid⟩
    · exact jh hr ⟨le_of_not_ge mid,ht.2⟩

def Row.unusedCheck (r : Row) : Bool :=
  smallTree (fun l h => decide (0<l ∧ r.ownerUp ⟨l,h⟩≤r.unused)) 21 (326/100) (427/100)

def Row.total (r : Row) : ℚ := 1+r.p+r.μ+∑ i,r.w i
def Row.piLo : ℚ := 314159265358979323846/10^20

def Row.verify (r : Row) (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  decide (r.positive ∧ 6*r.near+2*r.far+9*r.unused<Row.piLo*r.total) &&
  r.unusedCheck &&
  match Exact.Certificate.CompactStream.parse p (readTable 22) with
  | some f => r.verifyTable f (126/100) (427/100)
  | none => false

theorem Row.local_bounds (r : Row) {p : Exact.Certificate.CompactStream.Payload} (ok : r.verify p=true) :
    r.positive ∧ 6*r.near+2*r.far+9*r.unused<Row.piLo*r.total ∧
    (∀ O : ℝ,O∈Set.Icc (326/100:ℝ) (427/100) → r.owner O≤(r.unused:ℝ)) ∧
    ∀ a : Association,a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ) → r.value a≤(r.limit a.near:ℝ) := by
  simp only [Row.verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hp,gap⟩,unused⟩,tree⟩ := ok
  refine ⟨hp,gap,?_,?_⟩
  · intro O hO
    apply smallTree_sound (P:=fun x => r.owner x≤(r.unused:ℝ)) (fun h x hx => ?_) unused
      (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using hO)
    obtain ⟨positive,bound⟩ := of_decide_eq_true h
    exact (r.owner_sound hp positive hx).trans (by exact_mod_cast bound)
  · intro a hx
    cases he : Exact.Certificate.CompactStream.parse p (readTable 22) with
    | none => simp [he] at tree
    | some f =>
      exact r.verifyTable_sound hp f (by simpa [he] using tree) a
        (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.t_range) hx

end
end DiskCovering.N26.Lower.Residual.Star.Six
