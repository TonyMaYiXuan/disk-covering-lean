module

public import DiskCovering.N30.Lower.B18.K10.Bare.Circles.Bounds
meta import DiskCovering.N30.Lower.B18.K10.Bare.Circles.Bounds

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareDemand
open Circles.B18Actual.TenBareCircleBounds Circles.B18Actual.TenBareCircleData DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles
open scoped BigOperators

abbrev Spec:=Bool×Nat×Nat×Nat
def profile (r : Spec):=if r.1 then single else plain
def lower (i : Fin 250):Nat:=4*i.val
def upper (i : Fin 250):Nat:=lower i+4
def farLo (r : Spec) (i : Fin 250):=max (lower i) (r.2.1-upper i)
def take (r : Spec) (i : Fin 250) (q : Nat):ℚ:=
  max 0 (3.141592-quote q (lower i) (upper i)-quote q (farLo r i) 5000-
    (if r.2.2.1=0 then 0 else quote q r.2.2.1 5000))
def demand (r : Spec) (i : Fin 250):ℚ:=((profile r).map (fun (t,w)=>(w:ℚ)/1000000*take r i t)).sum
set_option maxRecDepth 200000 in
theorem paid (r : Fin 23) : ∀i : Fin 250, unit (rows r).2.2.2<demand (rows r) i:=by
  revert r; native_decide

noncomputable section

def contribution (d e : ℝ) (spare : Option ℝ) (q : Nat):ℝ:=
  max 0 (Real.pi-arc (unit q) d-arc (unit q) e-spare.elim 0 (arc (unit q)))

theorem interval {d : ℝ} (lo:0≤d) (hi:d≤1) : ∃i : Fin 250,(unit (lower i):ℝ)≤d ∧ d≤(unit (upper i):ℝ):=by
  let n:=min 249 (⌊250*d⌋₊)
  have cap:n<250:=by dsimp [n];omega
  refine ⟨⟨n,cap⟩,?_,?_⟩
  · have floor:=Nat.floor_le (by positivity : 0≤250*d)
    have nle:n≤⌊250*d⌋₊:=min_le_right _ _
    have real:(n:ℝ)≤⌊250*d⌋₊:=by exact_mod_cast nle
    dsimp [lower,unit];push_cast;linarith only [floor,real]
  · by_cases small:⌊250*d⌋₊≤249
    · have floor:=Nat.lt_floor_add_one (250*d)
      dsimp [upper,lower,unit,n];rw [min_eq_right small];push_cast;linarith only [floor]
    · dsimp [upper,lower,unit,n];rw [min_eq_left (by omega)];norm_num;exact hi

theorem pay {d e : ℝ} {free : Option ℝ} {r : Spec} {i : Fin 250} (q : Nat)
    (dd:0≤d) (de:d≤e) (eu:e≤5) (lowerDeep:(unit (lower i):ℝ)≤d)
    (upperDeep:d≤(unit (upper i):ℝ)) (distance:(unit r.2.1:ℝ)≤d+e)
    (freeSlot : (r.2.2.1=0 ∧ free=none) ∨ ∃f,r.2.2.1≠0 ∧ free=some f ∧ (unit r.2.2.1:ℝ)≤f ∧ f≤5) :
    (take r i q:ℝ)≤contribution d e free q:=by
  have far:(unit (farLo r i):ℝ)≤e:=by
    by_cases tags:r.2.1≤upper i
    · rw [farLo,Nat.sub_eq_zero_of_le tags,max_eq_left (Nat.zero_le _)]
      exact lowerDeep.trans de
    · have hi:upper i≤r.2.1:=by omega
      rcases le_total (lower i) (r.2.1-upper i) with le|le
      · rw [farLo,max_eq_right le];unfold unit at *;push_cast [Nat.cast_sub hi] at *
        linarith only [distance,upperDeep]
      · rw [farLo,max_eq_left le];exact lowerDeep.trans de
  have upperE:e≤(unit 5000:ℝ):=by unfold unit;norm_num;exact eu
  have a:=quoted q _ _ dd lowerDeep upperDeep
  have b:=quoted q _ _ (dd.trans de) far upperE
  unfold take contribution
  push_cast
  apply max_le_max le_rfl
  rcases freeSlot with ⟨h,rfl⟩|⟨f,h,rfl,hl,hu⟩
  · simp only [ite_eq_left h,Option.elim_none,sub_zero];linarith only [a,b,Real.pi_gt_d6]
  · have lp:0≤(unit r.2.2.1:ℝ):=by unfold unit;positivity
    have c:=quoted q _ _ (lp.trans hl) hl (by unfold unit;norm_num;exact hu : f≤(unit 5000:ℝ))
    simp only [ite_eq_right h,Option.elim_some];linarith only [a,b,c,Real.pi_gt_d6]

/-- Five or ten concentric original test circles use the same two physical distances and the same free shell. -/
theorem price (r : Fin 23) {d e : ℝ} {f : Option ℝ} (dd:0≤d) (d1:d≤1) (de:d≤e) (eu:e≤5)
    (distance:(unit (rows r).2.1:ℝ)≤d+e)
    (freeSlot : ((rows r).2.2.1=0 ∧ f=none) ∨ ∃z,(rows r).2.2.1≠0 ∧ f=some z ∧
      (unit (rows r).2.2.1:ℝ)≤z ∧ z≤5) :
    (unit (rows r).2.2.2:ℝ)<((profile (rows r)).map (fun (t,w)=>(w:ℝ)/1000000*contribution d e f t)).sum:=by
  obtain ⟨i,lo,hi⟩:=interval dd d1
  have h: (unit (rows r).2.2.2:ℝ)<(demand (rows r) i:ℝ):=by exact_mod_cast paid r i
  apply h.trans_le
  unfold demand
  simp only [Rat.cast_list_sum,List.map_map]
  generalize profile (rows r)=L
  induction L with
  | nil=>simp
  | cons p tail ih=>
    obtain ⟨t,w⟩:=p
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    exact add_le_add (mul_le_mul_of_nonneg_left (pay t dd de eu lo hi distance freeSlot) (by positivity)) ih

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareDemand
