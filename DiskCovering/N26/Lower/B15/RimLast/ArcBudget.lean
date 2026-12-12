module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast.ArcBudget

/-- Exact folding maps a rational angle fraction to the cosine double angle. -/
def fold (p : ℚ) : ℚ := if p ≤ 1/2 then 2*p else 2-2*p

def stepOK (p l u a b : ℚ) : Bool :=
  decide (0 ≤ p ∧ p ≤ 1) &&
    if p ≤ 1/2 then
      decide ((l ≤ 0 ∨ 2*l^2 ≤ 1+a) ∧ 0 ≤ u ∧ 1+b ≤ 2*u^2)
    else
      decide (l ≤ 0 ∧ 1+b ≤ 2*l^2 ∧ (0 ≤ u ∨ 2*u^2 ≤ 1+a))

def checked (p l u : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide (l ≤ -1 ∧ 1 ≤ u)
  | (a,b)::tail => stepOK p l u a b && checked (fold p) a b tail

private theorem le_of_sq {a b : ℝ} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  by_contra! h'
  have hsum : 0 < a+b := by linarith
  nlinarith only [h,mul_pos (sub_pos.mpr h') hsum]

private theorem folded_cos (p : ℚ) :
    Real.cos (Real.pi * (fold p : ℝ)) = 2 * Real.cos (Real.pi*(p:ℝ))^2-1 := by
  by_cases h : p ≤ 1/2
  · rw [fold,ite_eq_left h]
    push_cast
    rw [show Real.pi*(2*(p:ℝ))=2*(Real.pi*p) by ring,Real.cos_two_mul]
  · rw [fold,ite_eq_right h]
    push_cast
    rw [show Real.pi*(2-2*(p:ℝ))=2*Real.pi-2*(Real.pi*p) by ring,
      Real.cos_sub,Real.cos_two_pi,Real.sin_two_pi,Real.cos_two_mul]
    ring

theorem checked_sound (p l u : ℚ) (tail : List (ℚ × ℚ))
    (ok : checked p l u tail = true) :
    (l:ℝ) ≤ Real.cos (Real.pi * (p:ℝ)) ∧ Real.cos (Real.pi * (p:ℝ)) ≤ (u:ℝ) := by
  induction tail generalizing p l u with
  | nil =>
    have h : l ≤ -1 ∧ 1 ≤ u := of_decide_eq_true ok
    have hl : (l:ℝ) ≤ -1 := by exact_mod_cast h.1
    have hu : (1:ℝ) ≤ u := by exact_mod_cast h.2
    exact ⟨hl.trans (Real.neg_one_le_cos _),(Real.cos_le_one _).trans hu⟩
  | cons ab tail ih =>
    rcases ab with ⟨a,b⟩
    have parts := Bool.and_eq_true_iff.mp ok
    have h := Bool.and_eq_true_iff.mp parts.1
    have range : 0 ≤ p ∧ p ≤ 1 := of_decide_eq_true h.1
    have p0 : (0:ℝ) ≤ p := by exact_mod_cast range.1
    have p1 : (p:ℝ) ≤ 1 := by exact_mod_cast range.2
    have ht := ih (fold p) a b parts.2
    rw [folded_cos] at ht
    have xin : Real.pi*(p:ℝ) ∈ Set.Icc 0 Real.pi :=
      ⟨mul_nonneg Real.pi_pos.le p0,by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr p1)]⟩
    have mid : Real.pi/2 ∈ Set.Icc 0 Real.pi := by constructor <;> linarith [Real.pi_pos]
    by_cases half : p ≤ 1/2
    · have hp : (p:ℝ) ≤ 1/2 := by
        have hreal := (Rat.cast_le (K := ℝ)).2 half
        push_cast at hreal
        exact hreal
      have sg := Real.strictAntiOn_cos.antitoneOn xin mid
        (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp)])
      rw [Real.cos_pi_div_two] at sg
      have q : (l ≤ 0 ∨ 2*l^2 ≤ 1+a) ∧ 0 ≤ u ∧ 1+b ≤ 2*u^2 :=
        of_decide_eq_true (by simpa only [ite_eq_left half] using h.2)
      have q' : ((l:ℝ) ≤ 0 ∨ 2*(l:ℝ)^2 ≤ 1+a) ∧ (0:ℝ) ≤ u ∧ 1+(b:ℝ) ≤ 2*(u:ℝ)^2 :=
        by exact_mod_cast q
      refine ⟨?_,le_of_sq q'.2.1 (by linarith [ht.2,q'.2.2])⟩
      rcases q'.1 with hh | hh
      · exact hh.trans sg
      · exact le_of_sq sg (by linarith [ht.1,hh])
    · have hp : (1/2:ℝ) < p := by
        have hreal := (Rat.cast_lt (K := ℝ)).2 (lt_of_not_ge half)
        push_cast at hreal
        exact hreal
      have sg := Real.strictAntiOn_cos.antitoneOn mid xin
        (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hp.le)])
      rw [Real.cos_pi_div_two] at sg
      have q : l ≤ 0 ∧ 1+b ≤ 2*l^2 ∧ (0 ≤ u ∨ 2*u^2 ≤ 1+a) :=
        of_decide_eq_true (by simpa only [ite_eq_right half] using h.2)
      have q' : (l:ℝ) ≤ 0 ∧ 1+(b:ℝ) ≤ 2*(l:ℝ)^2 ∧ ((0:ℝ) ≤ u ∨ 2*(u:ℝ)^2 ≤ 1+a) :=
        by exact_mod_cast q
      constructor
      · have d := le_of_sq (a := -Real.cos (Real.pi*(p:ℝ))) (b := -(l:ℝ))
          (neg_nonneg.mpr q'.1) (by nlinarith [ht.2,q'.2.1])
        linarith
      · rcases q'.2.2 with hh | hh
        · exact sg.trans hh
        · have d := le_of_sq (a := -(u:ℝ)) (b := -Real.cos (Real.pi*(p:ℝ)))
            (neg_nonneg.mpr sg) (by nlinarith [ht.1,hh])
          linarith

def scale : Nat := 10^24
def denominator : Nat := 2*10^9

/-- The candidate builder is untrusted. Its entire output goes through checked. -/
def candidate : Nat → Nat → List (Int × Int)
  | 0, _ => [(-(scale:Int),scale)]
  | depth+1,p =>
    let plus := 2*p ≤ denominator
    let rest := candidate depth (if plus then 2*p else 2*(denominator-p))
    let (a,b) := rest.headD (-(scale:Int),scale)
    let low := (scale+a:Int).toNat * scale
    let high := (scale+b:Int).toNat * scale
    let v := Nat.sqrt (low/2)
    let r := Nat.sqrt (high/2)
    let w := if high ≤ 2*r^2 then r else r+1
    (if plus then ((v:Int),(w:Int)) else (-(w:Int),-(v:Int))) :: rest

def boxes (p : Nat) : List (ℚ×ℚ) :=
  (candidate 46 p).map fun ab => ((ab.1:ℚ)/scale,(ab.2:ℚ)/scale)
def ends (p : Nat) : ℚ×ℚ := (boxes p).headD (0,0)
def fraction (p : Nat) : ℚ := (p:ℚ)/denominator
def pass (p : Nat) : Bool := checked (fraction p) (ends p).1 (ends p).2 (boxes p).tail

theorem pass_sound (p : Nat) (h : pass p = true) :
    ((ends p).1:ℝ) ≤ Real.cos (Real.pi * (fraction p:ℝ)) ∧
    Real.cos (Real.pi * (fraction p:ℝ)) ≤ ((ends p).2:ℝ) :=
  checked_sound _ _ _ _ h

private theorem sum_bounds (xs : List ℝ) (A : ℝ)
    (each : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ A) : 0 ≤ xs.sum ∧ xs.sum ≤ xs.length*A := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := each x (by simp)
    have hs := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons,List.length_cons,Nat.cast_succ]
    constructor <;> nlinarith only [hx.1,hx.2,hs.1,hs.2]

theorem arc_fraction (front back : List ℝ) (A : ℝ)
    (each : ∀ x ∈ front++back, 0 ≤ x ∧ x ≤ A) (total : front.sum+back.sum=1) :
    max 0 (1-back.length*A) ≤ front.sum ∧ front.sum ≤ front.length*A := by
  have h := sum_bounds front A (fun x hx => each x (List.mem_append_left _ hx))
  have g := sum_bounds back A (fun x hx => each x (List.mem_append_right _ hx))
  exact ⟨max_le h.1 (by linarith [g.2]),h.2⟩

private theorem plus_disks {x y a b v e : ℝ} (hv : 0≤ v) (he : 0≤ e)
    (h : x^2+y^2≤v^2) (g : a^2+b^2≤e^2) :
    (x+a)^2+(y+b)^2≤(v+e)^2 := by
  have p := mul_le_mul h g (show 0≤a^2+b^2 by positivity) (sq_nonneg v)
  have q : (x*a+y*b)^2 ≤ (x^2+y^2)*(a^2+b^2) := by nlinarith only [sq_nonneg (x*b-y*a)]
  have dot := le_of_sq (a:=x*a+y*b) (b:=v*e) (mul_nonneg hv he)
    (by nlinarith only [p,q])
  nlinarith only [dot,h,g]

/-- Continuous interval from lower and upper *lifted* turns, including zero. -/
theorem continuous_budget (l h c d f s e z : ℝ) (ls : l≤s) (sh : s≤h)
    (width : h-l≤1) (ep : 0≤e)
    (err : (Real.cos (Real.pi*(l+h))-c)^2+(Real.sin (Real.pi*(l+h))-d)^2 ≤ e^2)
    (sqcost : (2*z+e)^2 ≤ f)
    (zcap : Real.sin (Real.pi*(h-l)/2) ≤ z) :
    (Real.cos (2*Real.pi*s)-c)^2+(Real.sin (2*Real.pi*s)-d)^2 ≤ f := by
  let t := 2*Real.pi*s
  let m := Real.pi*(l+h)
  let w := Real.pi*(h-l)/2
  let v := (t-m)/2
  have w0 : 0≤w := by dsimp [w]; exact div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (ls.trans sh))) (by norm_num)
  have wpi : w≤Real.pi/2 := by
    dsimp [w]; nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr width)]
  have away : -w≤v ∧ v≤w := by
    dsimp [t,m,w,v]
    constructor <;> nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr ls),
      mul_nonneg Real.pi_pos.le (sub_nonneg.mpr sh)]
  have wi : w ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos],wpi⟩
  have vi : v ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [away.1],by linarith [away.2]⟩
  have ni : -v ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [away.2],by linarith [away.1]⟩
  have hi := Real.strictMonoOn_sin.monotoneOn vi wi away.2
  have lo := Real.strictMonoOn_sin.monotoneOn ni wi (by linarith [away.1])
  rw [Real.sin_neg] at lo
  have prod := mul_nonneg (sub_nonneg.mpr hi) (show 0≤Real.sin w+Real.sin v by linarith)
  have ww : 0≤Real.sin w := by linarith
  have zz : 0≤z := ww.trans zcap
  have cmp := mul_nonneg (sub_nonneg.mpr zcap) (add_nonneg zz ww)
  have sub := Real.cos_sub t m
  rw [show t-m=2*v by dsimp [v]; ring, Real.cos_two_mul] at sub
  have dist : (Real.cos t-Real.cos m)^2+(Real.sin t-Real.sin m)^2 ≤ (2*z)^2 := by
    nlinarith only [Real.sin_sq_add_cos_sq t,Real.sin_sq_add_cos_sq m,
      Real.sin_sq_add_cos_sq v,sub,prod,cmp]
  have process := plus_disks (x:=Real.cos t-Real.cos m) (y:=Real.sin t-Real.sin m)
    (a:=Real.cos m-c) (b:=Real.sin m-d) (v:=2*z) (e:=e) (by positivity) ep dist err
  have same :
      (Real.cos t-Real.cos m+(Real.cos m-c))^2+(Real.sin t-Real.sin m+(Real.sin m-d))^2 =
        (Real.cos t-c)^2+(Real.sin t-d)^2 := by ring
  exact same ▸ (process.trans sqcost)

/-- Original anchors, represented in appropriately oriented Cartesian coordinates. -/
theorem unit_rod (x y u v c d f : ℝ) (unit : x^2+y^2=1)
    (budget : (u-c)^2+(v-d)^2≤f) :
    (u*x-v*y-(c*x-d*y))^2+(u*y+v*x-(c*y+d*x))^2≤f := by
  calc
    _ = ((u-c)^2+(v-d)^2)*(x^2+y^2) := by ring
    _ ≤ f := by simpa [unit] using budget

structure Row where
  left : Nat
  right : Nat
  re : Int
  im : Int
  fee : Int
  deriving DecidableEq, Repr

def table : Fin 7 → Row := ![
  ⟨0,75410805,9720678,2347001,5586444⟩,
  ⟨19659535,150821610,8599716,5103419,16740293⟩,
  ⟨95070340,226232415,5323667,8465138,16740293⟩,
  ⟨170481145,301643220,874620,9961679,16740293⟩,
  ⟨245891950,377054025,-3767138,9263297,16740293⟩,
  ⟨321302755,452464830,-7578858,6523873,16740293⟩,
  ⟨396713560,527875635,-9720678,2347001,16740293⟩]

def L (i : Fin 7) : ℚ := ((table i).left:ℚ)/10^9
def H (i : Fin 7) : ℚ := ((table i).right:ℚ)/10^9
def C (i : Fin 7) : ℚ := ((table i).re:ℚ)/10^7
def S (i : Fin 7) : ℚ := ((table i).im:ℚ)/10^7
def F (i : Fin 7) : ℚ := ((table i).fee:ℚ)/10^8
def pc (i : Fin 7) : Nat := 2*((table i).left+(table i).right)
def ps (i : Fin 7) : Nat := (pc i-10^9)+(10^9-pc i)
def pq (i : Fin 7) : Nat := 10^9-((table i).right-(table i).left)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem numerical (i : Fin 7) :
    pass (pc i) = true ∧ pass (ps i) = true ∧ pass (pq i) = true ∧
    H i - L i ≤ 1 ∧ fraction (pc i) = L i + H i ∧
    (fraction (ps i) = 1/2-(L i+H i) ∨ fraction (ps i) = (L i+H i)-1/2) ∧
    fraction (pq i) = 1/2-(H i-L i)/2 ∧
    C i-1/10^7 ≤ (ends (pc i)).1 ∧ (ends (pc i)).2 ≤ C i+1/10^7 ∧
    S i-1/10^7 ≤ (ends (ps i)).1 ∧ (ends (ps i)).2 ≤ S i+1/10^7 ∧
    (2*(ends (pq i)).2 + 2/10^7)^2 ≤ F i := by
  revert i
  native_decide

private theorem from_sine (x : ℝ) : Real.cos (Real.pi*(1/2-x)) = Real.sin (Real.pi*x) := by
  rw [show Real.pi*(1/2-x)=Real.pi/2-Real.pi*x by ring,Real.cos_sub,
    Real.cos_pi_div_two,Real.sin_pi_div_two]
  ring

theorem price (i : Fin 7) {s : ℝ} (ls : (L i:ℝ)≤s) (sh : s≤(H i:ℝ)) :
    (Real.cos (2*Real.pi*s)-(C i:ℝ))^2+
      (Real.sin (2*Real.pi*s)-(S i:ℝ))^2 ≤ (F i:ℝ) := by
  obtain ⟨cp,sp,qp,span,pcm,psm,pqm,cmin,cmax,smin,smax,pay⟩ := numerical i
  let m : ℝ := (L i:ℝ)+(H i:ℝ)
  let w : ℝ := ((H i:ℝ)-(L i:ℝ))/2
  let a := (1/10^7:ℝ)
  have hc := pass_sound (pc i) cp
  have hs := pass_sound (ps i) sp
  have hw := pass_sound (pq i) qp
  have pc' : (fraction (pc i):ℝ)=m := by
    simpa only [m, Rat.cast_add] using congrArg (fun x : ℚ => (x:ℝ)) pcm
  have ps' : (fraction (ps i):ℝ)=1/2-m ∨ (fraction (ps i):ℝ)=m-1/2 :=
    by
      rcases psm with h | h
      · left
        have casted := congrArg (fun x : ℚ => (x:ℝ)) h
        push_cast at casted
        exact casted
      · right
        have casted := congrArg (fun x : ℚ => (x:ℝ)) h
        push_cast at casted
        exact casted
  have pq' : (fraction (pq i):ℝ)=1/2-w := by
    have casted := congrArg (fun x : ℚ => (x:ℝ)) pqm
    push_cast at casted
    exact casted
  rw [pc'] at hc
  have sint : Real.cos (Real.pi*(fraction (ps i):ℝ))=Real.sin (Real.pi*m) := by
    rcases ps' with g|g
    · rw [g,from_sine]
    · rw [g,show Real.pi*(m-1/2)=-(Real.pi*(1/2-m)) by ring,Real.cos_neg,from_sine]
  rw [sint] at hs
  rw [pq',from_sine] at hw
  have cm : (C i:ℝ)-a ≤ (ends (pc i)).1 := by
    have casted := (Rat.cast_le (K := ℝ)).2 cmin
    push_cast at casted
    exact casted
  have cM : ((ends (pc i)).2:ℝ) ≤ (C i:ℝ)+a := by
    have casted := (Rat.cast_le (K := ℝ)).2 cmax
    push_cast at casted
    exact casted
  have sm : (S i:ℝ)-a ≤ (ends (ps i)).1 := by
    have casted := (Rat.cast_le (K := ℝ)).2 smin
    push_cast at casted
    exact casted
  have sM : ((ends (ps i)).2:ℝ) ≤ (S i:ℝ)+a := by
    have casted := (Rat.cast_le (K := ℝ)).2 smax
    push_cast at casted
    exact casted
  have box (x y : ℝ) (lo : y-a≤x) (hi : x≤y+a) : (x-y)^2≤a^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
  have re := box _ _ (cm.trans hc.1) (hc.2.trans cM)
  have im := box _ _ (sm.trans hs.1) (hs.2.trans sM)
  apply continuous_budget (L i) (H i) (C i) (S i) (F i) s (2*a) (ends (pq i)).2 ls sh
  · exact_mod_cast span
  · dsimp [a]; positivity
  · change (Real.cos (Real.pi*m)-(C i:ℝ))^2+(Real.sin (Real.pi*m)-(S i:ℝ))^2 ≤ (2*a)^2
    nlinarith only [re,im,sq_nonneg a]
  · have casted := (Rat.cast_le (K := ℝ)).2 pay
    push_cast at casted
    rw [show 2*a = 2/(10^7:ℝ) by dsimp [a]; ring]
    exact casted
  · have hw' : Real.pi*w=Real.pi*((H i:ℝ)-(L i:ℝ))/2 := by dsimp [w]; ring
    rw [hw'] at hw
    exact hw.2

def arcCap : ℚ := 75410805/10^9

private theorem widths (i : Fin 7) :
    L i = max 0 (1-((14-i.val:Nat):ℚ)*arcCap) ∧
      H i = ((i.val+1:Nat):ℚ)*arcCap := by
  revert i
  native_decide

/-- The same seven rows work for each of the fifteen cuts. The two lists are
    the oriented path of consecutive original turns and its complementary path. -/
theorem fifteen_original_turns (i : Fin 7) (front back : List ℝ)
    (along : front.length=i.val+1) (rest : back.length=14-i.val)
    (each : ∀ x∈front++back, 0≤x ∧ x≤(arcCap:ℝ))
    (total : front.sum+back.sum=1) :
    (Real.cos (2*Real.pi*front.sum)-(C i:ℝ))^2+
      (Real.sin (2*Real.pi*front.sum)-(S i:ℝ))^2 ≤ (F i:ℝ) := by
  have interval := arc_fraction front back arcCap each total
  rw [along,rest] at interval
  have lo : (L i:ℝ) = max 0 (1-((14-i.val:Nat):ℝ)*(arcCap:ℝ)) :=
    by exact_mod_cast (widths i).1
  have hi : (H i:ℝ) = ((i.val+1:Nat):ℝ)*(arcCap:ℝ) :=
    by exact_mod_cast (widths i).2
  apply price i
  · rw [lo]; exact interval.1
  · rw [hi]; exact interval.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem first_cut :
    pass (ps 0) = true ∧ fraction (ps 0)=1/2-arcCap ∧
      (234700091/10^9 : ℚ) < (ends (ps 0)).1 := by native_decide

/-- The outward rounded individual share follows from the same cosine box. -/
theorem radius_lt_sin_cap : (234700091/10^9 : ℝ) < Real.sin (Real.pi*(arcCap:ℝ)) := by
  obtain ⟨ok,id,strict⟩ := first_cut
  have h := (pass_sound _ ok).1
  change _ ≤ Real.cos (Real.pi*(fraction (ps 0):ℝ)) at h
  have id' : (fraction (ps 0):ℝ)=1/2-(arcCap:ℝ) := by
    have casted := congrArg (fun x : ℚ => (x:ℝ)) id
    push_cast at casted
    exact casted
  rw [id',from_sine] at h
  have casted := (Rat.cast_lt (K := ℝ)).2 strict
  push_cast at casted
  exact lt_of_lt_of_le casted h

end DiskCovering.N26.Lower.B15.RimLast.Residual.B15RimLast.ArcBudget

