module

public import DiskCovering.N26.Lower.B16.Ring.AttachmentCostRows
public import DiskCovering.N26.Lower.Residual.StarSixBudget

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
open DiskCovering.N26.Lower.Exact (workingUpper_pos)
open DiskCovering.N26.Lower.Residual (price)

open Ring.Residual.B16Ring.AttachmentDomain Ring.Residual.B16Ring.AttachmentCosts DiskCovering.N26.Lower.Residual.Star DiskCovering.Exact.Interval DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Circle.HarmonicCircleMass
open DiskCovering.N26.Lower.Residual.Star.Envelope (Association Table smallTree smallTree_sound Q testUp endpointUp endpointUp_sound E readTable)
open scoped BigOperators Classical
noncomputable section

structure Row where
  lo : ℚ
  hi : ℚ
  price : Prices
  near : Nat
  far : Nat
  unused : Nat

def Row.starRow (r : Row) : DiskCovering.N26.Lower.Residual.Star.Six.Row :=
  ⟨r.lo,r.hi,r.price.linear,r.price.quadratic,0,0,fun _ => 0,0,0,0⟩

def Row.limit (r : Row) (n : Bool) : ℝ := if n then r.near else r.far

def Row.cell (r : Row) (t : Bounds) (v l h : ℚ) : Bool :=
  let p := r.price
  let f := 1000000*endpointUp ⟨l,h⟩ t + phiList p.circles t + ownUp p ⟨l,h⟩
  decide (t.hi<l-2 ∨ (2<l ∧ 1<t.lo ∧ f≤r.far ∧ (2+r.hi<t.lo ∨ f+p.star*v≤r.near)))

def Row.checkT (r : Row) (t : Bounds) (v : ℚ) : Bool :=
  (decide (2+r.hi<t.lo) || DiskCovering.N26.Lower.Residual.Star.Six.starCheck r.price.linear r.price.quadratic r.lo r.hi t v) &&
    smallTree (r.cell t v) 21 (326/100) (427/100)

theorem Row.checkT_sound (r : Row) (hp : r.starRow.positive)
    (meas : measuresOK r.price.circles=true) {t : Bounds} {v : ℚ}
    (ok : r.checkT t v=true) (a : Association) (ht : Contains t a.T)
    (hx : a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) :
    associationCost r.price a false≤r.limit a.near := by
  obtain ⟨sc,oc⟩ := Bool.and_eq_true_iff.mp ok
  have cant (hn : a.near=true) (out : 2+r.hi<t.lo) : False := by
    have lt : 2+(r.hi:ℝ)<(t.lo:ℝ) := by exact_mod_cast out
    linarith only [lt,(a.bridge hn).2,(abs_le.mp a.projected).2,hx.2,ht.1]
  apply (smallTree_sound (P:=fun o => o=a.O → associationCost r.price a false≤r.limit a.near) ?_ oc
    (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.o_range)) rfl
  intro l h checked o ho eq
  subst o
  simp only [Row.cell,decide_eq_true_eq] at checked
  rcases checked with bad|⟨op,tp,far,near⟩
  · have lt : (t.hi:ℝ)<(l:ℝ)-2 := by exact_mod_cast bad
    linarith only [lt,ht.2,ho.1,a.feasible]
  have ang := endpointUp_sound (o:=⟨l,h⟩) op tp
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right ho.1 1) workingUpper_pos.le).trans a.actual_w)
    (a.actual_t ▸ ht) a.actual_rod
  have shell := phi_sound r.price meas (by linarith only [tp] : 0<t.lo) ht
  have own := own_sound r.price meas (by linarith only [op] : 0<l) ho
  cases hn : a.near with
  | false =>
    have limit : 1000000*(endpointUp ⟨l,h⟩ t:ℝ)+(phiList r.price.circles t:ℝ)+
        (ownUp r.price ⟨l,h⟩:ℝ)≤(r.far:ℝ) := by exact_mod_cast far
    simp only [associationCost,Row.limit,hn,Bool.false_eq_true,ite_false,mul_zero,add_zero]
    linarith only [limit,ang,shell,own]
  | true =>
    have gamma : 0≤r.price.quadratic := hp.2.2.2.1.le
    have star : capMass (r.price.linear:ℝ) (r.price.quadratic:ℝ) a.T a.S (a.X^2)≤(v:ℝ) := by
      rcases Bool.or_eq_true_iff.mp sc with out|pass
      · exact False.elim (cant hn (of_decide_eq_true out))
      · exact DiskCovering.N26.Lower.Residual.Star.Six.starCheck_sound gamma hp.1 pass a ht hx hn
    have bound := near.resolve_left (fun h => cant hn h)
    have limit : 1000000*(endpointUp ⟨l,h⟩ t:ℝ)+(phiList r.price.circles t:ℝ)+
        (ownUp r.price ⟨l,h⟩:ℝ)+(r.price.star:ℝ)*(v:ℝ)≤(r.near:ℝ) := by exact_mod_cast bound
    have sm := mul_le_mul_of_nonneg_left star (Nat.cast_nonneg r.price.star : (0:ℝ)≤r.price.star)
    simp only [associationCost,Row.limit,hn,ite_true,Bool.false_eq_true,ite_false]
    linarith only [limit,ang,shell,own,sm]

def Row.eval (r : Row) : Table → ℚ → ℚ → Bool
  | .leaf v,l,h => r.checkT ⟨l,h⟩ ((v:ℚ)/1000000)
  | .split a b,l,h => r.eval a l ((l+h)/2) && r.eval b ((l+h)/2) h

theorem Row.eval_sound (r : Row) (hp : r.starRow.positive) (meas : measuresOK r.price.circles=true)
    (t : Table) {l h : ℚ} (ok : r.eval t l h=true) (a : Association) (ht : Contains ⟨l,h⟩ a.T)
    (hx : a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) : associationCost r.price a false≤r.limit a.near := by
  induction t generalizing l h with
  | leaf v => exact r.checkT_sound hp meas ok a ht hx
  | split left right ih jh =>
    obtain ⟨rl,rr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases s : a.T≤(((l+h)/2:ℚ):ℝ)
    · exact ih rl ⟨ht.1,s⟩
    · exact jh rr ⟨le_of_not_ge s,ht.2⟩

def Row.measure (r : Row) (q : Nat × Nat) : Prop :=
  40<q.1 ∧ r.hi≤(q.1:ℚ)/40-1 ∧ (q.1:ℚ)/40≤Q

instance (r : Row) (q : Nat × Nat) : Decidable (r.measure q) := by unfold Row.measure; infer_instance

def Row.ok (r : Row) (code : Exact.Certificate.CompactStream.Payload) : Bool :=
  match Exact.Certificate.CompactStream.parse code (readTable 22) with
  | none => false
  | some t =>
    decide (r.starRow.positive ∧ r.far≤r.near ∧
      (5*r.near+4*r.far+7*r.unused:ℚ)<piLower*(1000000+r.price.outer+r.price.star+weight r.price.circles)) &&
    r.price.circles.all (fun q => decide (r.measure q)) &&
    smallTree (fun l h => decide (0<l ∧ ownUp r.price ⟨l,h⟩≤r.unused)) 21 (326/100) (427/100) &&
    r.eval t (126/100) (427/100)

structure CircleInputs (r : Row) : Prop where
  positive : r.starRow.positive
  measures : ∀ q∈r.price.circles,r.measure q

structure Accepted (r : Row) : Prop extends CircleInputs r where
  higher : r.far≤r.near
  gap : (5*r.near+4*r.far+7*r.unused:ℚ)<
    piLower*(1000000+r.price.outer+r.price.star+weight r.price.circles)
  owner : ∀ o∈Set.Icc (326/100:ℝ) (427/100),Ring.Residual.B16Ring.AttachmentCosts.ownerCost r.price o≤(r.unused:ℝ)
  association : ∀ a : Association,a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ) → associationCost r.price a false≤r.limit a.near

theorem Row.accepted {r : Row} {c : Exact.Certificate.CompactStream.Payload} (ok : r.ok c=true) : Accepted r := by
  cases tree : Exact.Certificate.CompactStream.parse c (readTable 22) with
  | none => simp [Row.ok,tree] at ok
  | some t =>
    simp only [Row.ok,tree,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨pos,higher,gap⟩,meas⟩,owners⟩,cells⟩ := ok
    have good := fun q hq => of_decide_eq_true (List.all_eq_true.mp meas q hq)
    have valid : measuresOK r.price.circles=true :=
      List.all_eq_true.mpr (fun q hq => decide_eq_true ((good q hq).1))
    refine ⟨⟨pos,good⟩,higher,gap,?_,?_⟩
    · intro o ho
      apply smallTree_sound (P:=fun y => Ring.Residual.B16Ring.AttachmentCosts.ownerCost r.price y≤(r.unused:ℝ)) (fun chk y hy => ?_) owners
        (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using ho)
      obtain ⟨h,u⟩ := of_decide_eq_true chk
      exact (own_sound r.price valid h hy).trans (by exact_mod_cast u)
    · intro a hx
      exact r.eval_sound pos valid t cells a
        (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.t_range) hx

end
end DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
