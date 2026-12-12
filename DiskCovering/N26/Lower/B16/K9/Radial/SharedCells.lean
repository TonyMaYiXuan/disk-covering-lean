module

public import DiskCovering.N26.Lower.B16.K9.Radial.SharedWindow

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
open DiskCovering.N26.Lower.Residual (price)

open Ring.Residual.B16Ring.AttachmentDomain Ring.Residual.B16Ring.AttachmentCosts DiskCovering.N26.Lower.Residual.Star DiskCovering.Exact.Interval DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Circle.HarmonicCircleMass
open DiskCovering.N26.Lower.Residual.Star.Envelope (Association Table smallTree smallTree_sound Q readTable)
open scoped BigOperators Classical
noncomputable section

def Window (a : Association) (k : ℝ) : Prop := ∀ {o t : Bounds},2<o.lo →
  Contains o a.O → Contains t a.T → k≤(jointWindow o t:ℝ)

def sharedCost (r : Row) (a : Association) (k : ℝ) : ℝ :=
  1000000*k+circleCost r.price a.T+
  (r.price.star:ℝ)*(if a.near then capMass (r.price.linear:ℝ) (r.price.quadratic:ℝ) a.T a.S (a.X^2) else 0)+
  Ring.Residual.B16Ring.AttachmentCosts.ownerCost r.price a.O

def Row.sharedCell (r : Row) (t : Bounds) (v l h : ℚ) : Bool :=
  let p := r.price
  let f := 1000000*jointWindow ⟨l,h⟩ t + phiList p.circles t + ownUp p ⟨l,h⟩
  decide (t.hi<l-2 ∨ (2<l ∧ 1<t.lo ∧ f≤r.far ∧ (2+r.hi<t.lo ∨ f+p.star*v≤r.near)))

def Row.sharedT (r : Row) (t : Bounds) (v : ℚ) : Bool :=
  (decide (2+r.hi<t.lo) || DiskCovering.N26.Lower.Residual.Star.Six.starCheck r.price.linear r.price.quadratic r.lo r.hi t v) &&
    smallTree (r.sharedCell t v) 21 (326/100) (427/100)

theorem Row.sharedT_sound (r : Row) (hp : r.starRow.positive)
    (meas : measuresOK r.price.circles=true) {t : Bounds} {v : ℚ}
    (ok : r.sharedT t v=true) (a : Association) (ht : Contains t a.T)
    (hx : a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) :
    ∀ k : ℝ, Window a k →
    sharedCost r a k≤r.limit a.near := by
  intro k window
  obtain ⟨sc,oc⟩ := Bool.and_eq_true_iff.mp ok
  have cant (hn : a.near=true) (out : 2+r.hi<t.lo) : False := by
    have lt : 2+(r.hi:ℝ)<(t.lo:ℝ) := by exact_mod_cast out
    linarith only [lt,(a.bridge hn).2,(abs_le.mp a.projected).2,hx.2,ht.1]
  apply (smallTree_sound (P:=fun o => o=a.O → sharedCost r a k≤r.limit a.near) ?_ oc
    (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.o_range)) rfl
  intro l h checked o ho eq
  subst o
  simp only [Row.sharedCell,decide_eq_true_eq] at checked
  rcases checked with bad|⟨op,tp,far,near⟩
  · have lt : (t.hi:ℝ)<(l:ℝ)-2 := by exact_mod_cast bad
    linarith only [lt,ht.2,ho.1,a.feasible]
  have ang := window (o:=⟨l,h⟩) op ho ht
  have shell := phi_sound r.price meas (by linarith only [tp] : 0<t.lo) ht
  have own := own_sound r.price meas (by linarith only [op] : 0<l) ho
  cases hn : a.near with
  | false =>
    have limit : 1000000*(jointWindow ⟨l,h⟩ t:ℝ)+(phiList r.price.circles t:ℝ)+
        (ownUp r.price ⟨l,h⟩:ℝ)≤(r.far:ℝ) := by exact_mod_cast far
    simp only [sharedCost,Row.limit,hn,Bool.false_eq_true,ite_false,mul_zero,add_zero]
    linarith only [limit,ang,shell,own]
  | true =>
    have gamma : 0≤r.price.quadratic := hp.2.2.2.1.le
    have star : capMass (r.price.linear:ℝ) (r.price.quadratic:ℝ) a.T a.S (a.X^2)≤(v:ℝ) := by
      rcases Bool.or_eq_true_iff.mp sc with out|pass
      · exact False.elim (cant hn (of_decide_eq_true out))
      · exact DiskCovering.N26.Lower.Residual.Star.Six.starCheck_sound gamma hp.1 pass a ht hx hn
    have bound := near.resolve_left (fun h => cant hn h)
    have limit : 1000000*(jointWindow ⟨l,h⟩ t:ℝ)+(phiList r.price.circles t:ℝ)+
        (ownUp r.price ⟨l,h⟩:ℝ)+(r.price.star:ℝ)*(v:ℝ)≤(r.near:ℝ) := by exact_mod_cast bound
    have sm := mul_le_mul_of_nonneg_left star (Nat.cast_nonneg r.price.star : (0:ℝ)≤r.price.star)
    simp only [sharedCost,Row.limit,hn,ite_true]
    linarith only [limit,ang,shell,own,sm]

def Row.sharedEval (r : Row) : Table → ℚ → ℚ → Bool
  | .leaf v,l,h => r.sharedT ⟨l,h⟩ ((v:ℚ)/1000000)
  | .split a b,l,h => r.sharedEval a l ((l+h)/2) && r.sharedEval b ((l+h)/2) h

theorem Row.sharedEval_sound (r : Row) (hp : r.starRow.positive) (meas : measuresOK r.price.circles=true)
    (t : Table) {l h : ℚ} (ok : r.sharedEval t l h=true) (a : Association) (ht : Contains ⟨l,h⟩ a.T)
    (hx : a.X∈Set.Icc (r.lo:ℝ) (r.hi:ℝ)) (k : ℝ) (window : Window a k) : sharedCost r a k≤r.limit a.near := by
  induction t generalizing l h with
  | leaf v => exact r.sharedT_sound hp meas ok a ht hx k window
  | split left right ih jh =>
    obtain ⟨rl,rr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases s : a.T≤(((l+h)/2:ℚ):ℝ)
    · exact ih rl ⟨ht.1,s⟩
    · exact jh rr ⟨le_of_not_ge s,ht.2⟩


structure Shared where
  base : Row
  near : Nat
  far : Nat
  outerEnd : Nat

def Shared.special (g : Shared) : Row := {g.base with near:=g.near,far:=g.far}

def Shared.cap (g : Shared) : Nat :=
  8*g.base.unused+g.outerEnd+max (4*g.base.near+3*g.base.far+g.near) (5*g.base.near+2*g.base.far+g.far)

def Shared.ok (g : Shared) (code : Exact.Certificate.CompactStream.Payload) : Bool :=
  let r := g.base
  match Exact.Certificate.CompactStream.parse code (readTable 22) with
  | none => false
  | some t =>
    decide (r.starRow.positive ∧ r.far≤r.near ∧ (g.cap:ℚ)<
      piLower*(1000000+r.price.outer+r.price.star+weight r.price.circles)) &&
    r.price.circles.all (fun q => decide (r.measure q)) &&
    smallTree (fun l h => decide (0<l ∧ phiList r.price.circles ⟨l,h⟩≤g.outerEnd)) 21 (126/100) (427/100) &&
    smallTree (fun l h => decide (0<l ∧ ownUp r.price ⟨l,h⟩≤r.unused)) 21 (326/100) (427/100) &&
    r.eval t (126/100) (427/100) && g.special.sharedEval t (126/100) (427/100)

structure SharedBounds (g : Shared) : Prop extends CircleInputs g.base where
  higher : g.base.far≤g.base.near
  gap : (g.cap:ℚ)<piLower*(1000000+g.base.price.outer+g.base.price.star+weight g.base.price.circles)
  owner : ∀ o∈Set.Icc (326/100:ℝ) (427/100),Ring.Residual.B16Ring.AttachmentCosts.ownerCost g.base.price o≤(g.base.unused:ℝ)
  outer : ∀ t∈Set.Icc (126/100:ℝ) (427/100),circleCost g.base.price t≤(g.outerEnd:ℝ)
  ordinary : ∀ a : Association, a.X∈Set.Icc (g.base.lo:ℝ) (g.base.hi:ℝ) →
    associationCost g.base.price a false≤g.base.limit a.near
  common : ∀ a : Association, a.X∈Set.Icc (g.base.lo:ℝ) (g.base.hi:ℝ) →
    ∀ k : ℝ,Window a k → sharedCost g.special a k≤g.special.limit a.near

theorem Shared.accepted {g : Shared} {c : Exact.Certificate.CompactStream.Payload} (ok : g.ok c=true) : SharedBounds g := by
  cases tree : Exact.Certificate.CompactStream.parse c (readTable 22) with
  | none => simp [Shared.ok,tree] at ok
  | some t =>
    simp only [Shared.ok,tree,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨pos,higher,gap⟩,meas⟩,ends⟩,owners⟩,cells⟩,special⟩ := ok
    have good := fun q hq => of_decide_eq_true (List.all_eq_true.mp meas q hq)
    have valid : measuresOK g.base.price.circles=true :=
      List.all_eq_true.mpr (fun q hq => decide_eq_true ((good q hq).1))
    refine ⟨⟨pos,good⟩,higher,gap,?_,?_,?_,?_⟩
    · intro o ho
      apply smallTree_sound (P:=fun y => Ring.Residual.B16Ring.AttachmentCosts.ownerCost g.base.price y≤(g.base.unused:ℝ)) (fun chk y hy => ?_) owners
        (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using ho)
      obtain ⟨h,u⟩ := of_decide_eq_true chk
      exact (own_sound g.base.price valid h hy).trans (by exact_mod_cast u)
    · intro o ho
      apply smallTree_sound (P:=fun y => circleCost g.base.price y≤(g.outerEnd:ℝ)) (fun chk y hy => ?_) ends
        (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using ho)
      obtain ⟨h,u⟩ := of_decide_eq_true chk
      exact (phi_sound g.base.price valid h hy).trans (by exact_mod_cast u)
    · intro a hx
      exact g.base.eval_sound pos valid t cells a (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.t_range) hx
    · intro a hx k hk
      exact g.special.sharedEval_sound pos valid t special a (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.t_range) hx k hk

end
end DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
