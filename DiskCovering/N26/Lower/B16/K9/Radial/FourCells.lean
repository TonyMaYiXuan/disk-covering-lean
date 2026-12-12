module

public import DiskCovering.N26.Lower.B16.K9.Radial.Cells

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
open DiskCovering.N26.Lower.Exact (workingUpper_pos)
open DiskCovering.N26.Lower.Residual (price)

open Ring.Residual.B16Ring.AttachmentDomain Ring.Residual.B16Ring.AttachmentCosts DiskCovering.Exact.Interval DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.Circle.HarmonicCircleMass
open DiskCovering.N26.Lower.Residual.Star.Envelope (Association Table smallTree smallTree_sound Q endpointUp endpointUp_sound readTable)
open scoped Classical BigOperators
noncomputable section

structure Four where
  row : Row
  second : Int
  third : Int

def Four.fee (g : Four) (m : Nat) : Int := if m=2 then g.second else if m=3 then g.third else 0

def Four.localCost (g : Four) (a : Association) : ℝ :=
  1000000*angle a.w a.x+circleCost g.row.price a.T+
    (g.row.price.star:ℝ)*(if a.near then capMass (g.row.price.linear:ℝ) (g.row.price.quadratic:ℝ) a.T a.S (a.X^2) else 0)

def Four.cell (g : Four) (t : Bounds) (v l h : ℚ) : Bool :=
  let r := g.row
  let p := r.price
  let base := 1000000*endpointUp ⟨l,h⟩ t+phiList p.circles t
  let owner := ownUp p ⟨l,h⟩
  decide (t.hi<l-2) || (decide (2<l ∧ 1<t.lo) && [1,2,3].all (fun m : Nat =>
    decide ((m:ℚ)*base+owner≤(m:ℚ)*r.far+g.fee m ∧
      (2+r.hi<t.lo ∨ (m:ℚ)*(base+p.star*v)+owner≤(m:ℚ)*r.near+g.fee m))))

def Four.checkT (g : Four) (t : Bounds) (v : ℚ) : Bool :=
  let r := g.row
  (decide (2+r.hi<t.lo) || DiskCovering.N26.Lower.Residual.Star.Six.starCheck r.price.linear r.price.quadratic r.lo r.hi t v) &&
    smallTree (g.cell t v) 21 (326/100) (427/100)

theorem Four.checkT_sound (g : Four) (pos : g.row.starRow.positive) (meas : measuresOK g.row.price.circles=true)
    {t : Bounds} {v : ℚ} (ok : g.checkT t v=true) (a : Association) (ht : Contains t a.T)
    (hx : a.X∈Set.Icc (g.row.lo:ℝ) (g.row.hi:ℝ)) (m : Nat) (hm : m∈[1,2,3]) :
    (m:ℝ)*g.localCost a+ownerCost g.row.price a.O ≤ (m:ℝ)*g.row.limit a.near+(g.fee m:ℝ) := by
  obtain ⟨sc,oc⟩ := Bool.and_eq_true_iff.mp ok
  have cant (hn : a.near=true) (out : 2+g.row.hi<t.lo) : False := by
    have lt : 2+(g.row.hi:ℝ)<(t.lo:ℝ) := by exact_mod_cast out
    linarith only [lt,(a.bridge hn).2,(abs_le.mp a.projected).2,hx.2,ht.1]
  apply (smallTree_sound (P:=fun o => o=a.O →
    (m:ℝ)*g.localCost a+ownerCost g.row.price a.O ≤ (m:ℝ)*g.row.limit a.near+(g.fee m:ℝ)) ?_ oc
    (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.o_range)) rfl
  intro l h ch o ho eq
  subst o
  rcases Bool.or_eq_true_iff.mp ch with bad|body
  · have bad : t.hi<l-2 := of_decide_eq_true bad
    have lt : (t.hi:ℝ)<(l:ℝ)-2 := by exact_mod_cast bad
    linarith only [lt,ht.2,ho.1,a.feasible]
  obtain ⟨pr,rows⟩ := Bool.and_eq_true_iff.mp body
  obtain ⟨op,tp⟩ := of_decide_eq_true pr
  obtain ⟨far,near⟩ := of_decide_eq_true (List.all_eq_true.mp rows m hm)
  have ang := endpointUp_sound (o:=⟨l,h⟩) op tp
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right ho.1 1) workingUpper_pos.le).trans a.actual_w)
    (a.actual_t ▸ ht) a.actual_rod
  have shell := phi_sound g.row.price meas (by linarith only [tp] : 0<t.lo) ht
  have own := own_sound g.row.price meas (by linarith only [op] : 0<l) ho
  let base := 1000000*(endpointUp ⟨l,h⟩ t:ℝ)+(phiList g.row.price.circles t:ℝ)
  have raw : 1000000*angle a.w a.x+circleCost g.row.price a.T ≤ base := by dsimp [base]; linarith only [ang,shell]
  cases hn : a.near with
  | false =>
    have fee : (m:ℝ)*base+(ownUp g.row.price ⟨l,h⟩:ℝ) ≤ (m:ℝ)*(g.row.far:ℝ)+(g.fee m:ℝ) := by dsimp [base]; exact_mod_cast far
    have eq := mul_le_mul_of_nonneg_left raw (Nat.cast_nonneg m : (0:ℝ)≤m)
    simp only [Four.localCost,Row.limit,hn,Bool.false_eq_true,ite_false,mul_zero,add_zero]
    linarith only [fee,eq,own]
  | true =>
    have star : capMass (g.row.price.linear:ℝ) (g.row.price.quadratic:ℝ) a.T a.S (a.X^2)≤(v:ℝ) := by
      rcases Bool.or_eq_true_iff.mp sc with out|pass
      · exact False.elim (cant hn (of_decide_eq_true out))
      · exact DiskCovering.N26.Lower.Residual.Star.Six.starCheck_sound pos.2.2.2.1.le pos.1 pass a ht hx hn
    have c := near.resolve_left (fun bad => cant hn bad)
    have fee : (m:ℝ)*(base+(g.row.price.star:ℝ)*(v:ℝ))+(ownUp g.row.price ⟨l,h⟩:ℝ) ≤
        (m:ℝ)*(g.row.near:ℝ)+(g.fee m:ℝ) := by dsimp [base]; exact_mod_cast c
    have total := mul_le_mul_of_nonneg_left (add_le_add raw
      (mul_le_mul_of_nonneg_left star (Nat.cast_nonneg g.row.price.star : (0:ℝ)≤g.row.price.star)))
      (Nat.cast_nonneg m : (0:ℝ)≤m)
    simp only [Four.localCost,Row.limit,hn,ite_true]
    linarith only [total,fee,own]

def Four.eval (g : Four) : Table → ℚ → ℚ → Bool
  | .leaf v,l,h => g.checkT ⟨l,h⟩ ((v:ℚ)/1000000)
  | .split a b,l,h => g.eval a l ((l+h)/2) && g.eval b ((l+h)/2) h

theorem Four.eval_sound (g : Four) (pos : g.row.starRow.positive) (meas : measuresOK g.row.price.circles=true)
    (t : Table) {l h : ℚ} (ok : g.eval t l h=true) (a : Association) (ht : Contains ⟨l,h⟩ a.T)
    (hx : a.X∈Set.Icc (g.row.lo:ℝ) (g.row.hi:ℝ)) (m : Nat) (hm : m∈[1,2,3]) :
    (m:ℝ)*g.localCost a+ownerCost g.row.price a.O ≤ (m:ℝ)*g.row.limit a.near+(g.fee m:ℝ) := by
  induction t generalizing l h with
  | leaf v => exact g.checkT_sound pos meas ok a ht hx m hm
  | split left right ih jh =>
    obtain ⟨rl,rr⟩ := Bool.and_eq_true_iff.mp ok
    by_cases s : a.T≤(((l+h)/2:ℚ):ℝ)
    · exact ih rl ⟨ht.1,s⟩
    · exact jh rr ⟨le_of_not_ge s,ht.2⟩

def profiles : List (Nat × Nat) := [(9,0),(8,1),(7,2),(7,1),(6,3)]

def Four.debit (g : Four) (k v : Nat) : ℚ :=
  (16-(k:ℚ))*g.row.unused + (v:ℚ)*g.second + (9-(k:ℚ)-v)*(g.third-g.second)

def Four.ok (g : Four) (code : Exact.Certificate.CompactStream.Payload) : Bool :=
  let r := g.row
  match Exact.Certificate.CompactStream.parse code (readTable 22) with
  | none => false
  | some t =>
    decide (r.starRow.positive ∧ r.far≤r.near) &&
    r.price.circles.all (fun q => decide (r.measure q)) &&
    profiles.all (fun q => decide (4*(r.near:ℚ)+5*r.far+g.debit q.1 q.2 <
      piLower*(1000000+r.price.outer+r.price.star+weight r.price.circles))) &&
    smallTree (fun l h => decide (0<l ∧ ownUp r.price ⟨l,h⟩≤r.unused)) 21 (326/100) (427/100) &&
    g.eval t (126/100) (427/100)

structure FourBounds (g : Four) : Prop extends CircleInputs g.row where
  higher : g.row.far≤g.row.near
  gap : ∀ q∈profiles,4*(g.row.near:ℚ)+5*g.row.far+g.debit q.1 q.2 <
    piLower*(1000000+g.row.price.outer+g.row.price.star+weight g.row.price.circles)
  owner : ∀ o∈Set.Icc (326/100:ℝ) (427/100),ownerCost g.row.price o≤(g.row.unused:ℝ)
  cellBound : ∀ a : Association, a.X∈Set.Icc (g.row.lo:ℝ) (g.row.hi:ℝ) →
    ∀ m : Nat, m∈[1,2,3] → (m:ℝ)*g.localCost a+ownerCost g.row.price a.O ≤ (m:ℝ)*g.row.limit a.near+(g.fee m:ℝ)

theorem Four.accepted {g : Four} {c : Exact.Certificate.CompactStream.Payload} (ok : g.ok c=true) : FourBounds g := by
  cases tree : Exact.Certificate.CompactStream.parse c (readTable 22) with
  | none => simp [Four.ok,tree] at ok
  | some t =>
    simp only [Four.ok,tree,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨pos,higher⟩,meas⟩,gap⟩,owners⟩,cells⟩ := ok
    have good := fun q hq => of_decide_eq_true (List.all_eq_true.mp meas q hq)
    have valid : measuresOK g.row.price.circles=true :=
      List.all_eq_true.mpr (fun q hq => decide_eq_true ((good q hq).1))
    refine ⟨⟨pos,good⟩,higher,fun q hq => of_decide_eq_true (List.all_eq_true.mp gap q hq),?_,?_⟩
    · intro o ho
      apply smallTree_sound (P:=fun y => ownerCost g.row.price y≤(g.row.unused:ℝ)) (fun chk y hy => ?_) owners
        (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using ho)
      obtain ⟨h,u⟩ := of_decide_eq_true chk
      exact (own_sound g.row.price valid h hy).trans (by exact_mod_cast u)
    · intro a hx m hm
      exact g.eval_sound pos valid t cells a
        (by simpa only [Contains,Set.mem_Icc,Rat.cast_div,Rat.cast_ofNat] using a.t_range) hx m hm

end
end DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
