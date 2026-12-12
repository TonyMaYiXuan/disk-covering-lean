module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenLedger
public import DiskCovering.N30.Lower.B16.OneDeep.Arc

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Eleven.Scalar
open DiskCovering.N30.Lower.Classification
open scoped BigOperators Classical

abbrev Ring := ℚ×ℚ
def Q : ℚ := 1000000000/218039432
def rings : List Ring := [(53/20,28107583/100000000),(11/4,60270643/100000000),
  (29/10,4552731/12500000),(31/10,6302709/12500000),(67/20,13256011/100000000)]
def outerRings : List Ring := (Q,60698321/20000000)::rings

def cosBound (a : ℚ) := 1-a^2/2+a^4/24
def gap (q lo hi a : ℚ) := max 0 (max (lo-q*cosBound a) (q*cosBound a-hi))
def cut (q lo hi a : ℚ) : Bool :=
  decide (0<q ∧ 0≤a ∧ a≤1 ∧ 1≤(gap q lo hi a)^2+q^2-(q*cosBound a)^2)

theorem cos_upper {a : ℝ} (a0 : 0≤a) (a1 : a≤1) : Real.cos a≤1-a^2/2+a^4/24 := by
  have lo:=Real.sin_ge_sub_cube (show 0≤a/2 by linarith)
  have a3:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a0 a1 2) a0
  have nn : 0≤a/2-(a/2)^3/6 := by nlinarith only [a3,a0]
  have sq:=pow_le_pow_left₀ nn lo 2
  have id:=Real.cos_two_mul_eq_one_sub (a/2)
  rw [show 2*(a/2)=a by ring] at id
  nlinarith only [sq,id,sq_nonneg (a^3)]

theorem beta_formula (q t : ℝ) : beta q t=Real.arccos ((t^2+q^2-1)/(2*t*q)) := by
  unfold beta DiskCovering.Geometry.Circle.CircleDiskCapacity.capacity DiskCovering.Geometry.Circle.CircleDiskCapacity.width
  norm_num only [one_pow]
  field_simp [Real.pi_ne_zero]

theorem cut_sound {q lo hi a : ℚ} {t : ℝ} (tt : 0<t)
    (inbox : t∈Set.Icc (lo:ℝ) (hi:ℝ)) (ok : cut q lo hi a=true) : beta q t≤(a:ℝ) := by
  obtain ⟨qp,a0,a1,num⟩:=(of_decide_eq_true ok : 0<q ∧ 0≤a ∧ a≤1 ∧ _)
  let w:ℝ:=(q:ℝ)*(cosBound a:ℝ)
  have dist : (gap q lo hi a:ℝ)≤|t-w|:=by
    simp only [gap,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,Rat.cast_mul]
    apply max_le (abs_nonneg _)
    apply max_le
    · exact (sub_le_sub_right inbox.1 _).trans (le_abs_self _)
    · exact (sub_le_sub_left inbox.2 _).trans ((le_abs_self _).trans_eq (abs_sub_comm w t))
  have g0 : 0≤gap q lo hi a:=le_max_left _ _
  have bound : (1:ℝ)≤(gap q lo hi a:ℝ)^2+(q:ℝ)^2-w^2:=by dsimp only [w];exact_mod_cast num
  have qpos : (0:ℝ)<q:=by exact_mod_cast qp
  have pos : 0<(2:ℝ)*t*q:=by positivity
  have a0' : (0:ℝ)≤a:=by exact_mod_cast a0
  have a1' : (a:ℝ)≤1:=by exact_mod_cast a1
  have trig : Real.cos (a:ℝ)≤(cosBound a:ℝ):=by
    simpa [cosBound] using cos_upper a0' a1'
  have gs:=pow_le_pow_left₀ (show (0:ℝ)≤gap q lo hi a by exact_mod_cast g0) dist 2
  rw [sq_abs] at gs
  have co : Real.cos (a:ℝ)≤(t^2+(q:ℝ)^2-1)/(2*t*q):=by
    apply (le_div_iff₀ pos).mpr
    dsimp only [w] at gs bound
    nlinarith only [bound,gs,mul_le_mul_of_nonneg_right trig pos.le]
  rw [beta_formula]
  have cap:=Real.arccos_le_arccos co
  rwa [Real.arccos_cos a0' (by linarith only [Real.pi_gt_three,a1'])] at cap

def bisect (q lo hi : ℚ) : ℕ→ℚ→ℚ→ℚ
  | 0,_,b=>b
  | n+1,a,b=>let m:=(a+b)/2
               if cut q lo hi m then bisect q lo hi n a m else bisect q lo hi n m b

def allowed (q lo hi : ℚ) : ℚ := if cut q lo hi 0 then 0 else bisect q lo hi 19 0 1

def charges (lo hi : ℚ) : List Ring→Option ℚ
  | [] => some 0
  | (q,w)::rs => do
      let a:=allowed q lo hi
      if 0≤w ∧ cut q lo hi a=true then
        let other←charges lo hi rs
        return w*a+other
      else none

noncomputable def amount (rs : List Ring) (t : ℝ) : ℝ :=
  (rs.map (fun pair=>(pair.2:ℝ)*beta pair.1 t)).sum

theorem charges_sound {lo hi : ℚ} {t : ℝ} (tt : 0<t)
    (inbox : t∈Set.Icc (lo:ℝ) (hi:ℝ)) (rs : List Ring) {v : ℚ}
    (ok : charges lo hi rs=some v) : amount rs t≤(v:ℝ) := by
  induction rs generalizing v with
  | nil =>
    have v0 : (0:ℚ)=v:=by simpa [charges] using ok
    rw [←v0];simp [amount]
  | cons r rs ih =>
    obtain ⟨q,w⟩:=r
    let a:=allowed q lo hi
    by_cases h : 0≤w ∧ cut q lo hi a=true
    · cases out : charges lo hi rs with
      | none => simp [charges,show cut q lo hi (allowed q lo hi)=true from h.2,h.1,out] at ok
      | some back =>
        have actual : w*a+back=v := by
          simpa [charges,a,h.1,show cut q lo hi (allowed q lo hi)=true from h.2,out] using ok
        rw [←actual]
        have paid:=mul_le_mul_of_nonneg_left (cut_sound tt inbox h.2) (show (0:ℝ)≤w by exact_mod_cast h.1)
        simpa only [amount,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul] using add_le_add paid (ih out)
    · have fail : ¬(0≤w ∧ cut q lo hi (allowed q lo hi)=true):=h
      simp [charges,fail] at ok

def check (rs : List Ring) (cap : ℚ) : ℕ→ℚ→ℚ→Bool
  | fuel,lo,hi =>
    if (charges lo hi rs).any (fun x=>decide (x≤cap)) then true
    else match fuel with
      | 0=>false
      | n+1=>let m:=(lo+hi)/2
             check rs cap n lo m && check rs cap n m hi

theorem check_sound {rs : List Ring} {cap lo hi : ℚ} {t : ℝ} (tt : 0<t) (fuel : ℕ)
    (inbox : t∈Set.Icc (lo:ℝ) (hi:ℝ)) (ok : check rs cap fuel lo hi=true) : amount rs t≤(cap:ℝ) := by
  have stop {l h : ℚ} (mem : t∈Set.Icc (l:ℝ) (h:ℝ))
      (hgood : (charges l h rs).any (fun x=>decide (x≤cap))=true) : amount rs t≤(cap:ℝ) := by
    cases eq : charges l h rs with
    | none => simp [eq] at hgood
    | some result =>
      have lr : result≤cap:=by simpa [eq] using hgood
      exact (charges_sound tt mem rs eq).trans (by exact_mod_cast lr)
  induction fuel generalizing lo hi with
  | zero => exact stop inbox (by simpa [check] using ok)
  | succ n ih =>
    simp only [check] at ok
    split at ok
    next h => exact stop inbox h
    next =>
      rcases le_total t ((((lo+hi)/2:ℚ):ℝ)) with left|right
      · exact ih ⟨inbox.1,left⟩ (Bool.and_eq_true_iff.mp ok).1
      · exact ih ⟨right,inbox.2⟩ (Bool.and_eq_true_iff.mp ok).2

end DiskCovering.N30.Lower.B17.OneDeep.Eleven.Scalar
