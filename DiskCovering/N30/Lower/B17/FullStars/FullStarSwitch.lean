module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarRates
public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile DiskCovering.N30.Lower.B17.FullStars.FullStarRates

structure Price where
  w : ℚ
  a : ℚ
  b : ℚ
  turn : ℚ

def parameters (r:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key):Price:=
  ⟨1-(U r k:ℚ)/100000,(r.flux+Fee r k:ℚ)/100000,(B r k:ℚ)/100000,(r.turn:ℚ)/100000⟩
def stub:Tariff:=⟨1,0,0⟩
abbrev Box:=Strip stub true

def cap (P:Price) (r:Box):ℚ:=
  let l:=Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true r.a;let u:=Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true r.A
  let c:=Classification.B17Profile.Switch.SeventeenProfile.Grid.cosLoAt true r.A
  max (P.w*r.D*(1+r.v)+P.a*(if 0≤P.a then u else l))
    (P.w*r.D*(1-c)+P.a*(if 0≤P.a then 3141593/1000000-l else 3141592/1000000-u))+4*P.b*r.D^2

def credit (r:Box):ℚ:=r.d*(1+Classification.B17Profile.Switch.SeventeenProfile.Grid.cosLoAt true r.A)
def adjusted (P:Price) (fare:ℚ) (r:Box):Tariff:=⟨P.turn,fare-cap P r+credit r,0⟩
def localBox (P:Price) (fare:ℚ) (r:Box):Strip (adjusted P fare r) true:=⟨r.a,r.A,r.b,r.B⟩

def visit (P:Price) (fare:ℚ) : ℕ→Bool→Box→Bool
  | 0,_,r=>decide (localBox P fare r).ok
  | n+1,b,r=>if (localBox P fare r).ok then true else if b then
      visit P fare n false {r with A:=smallerA r} && visit P fare n false {r with a:=smallerA r}
    else visit P fare n true {r with B:=smallerB r} && visit P fare n true {r with b:=smallerB r}

def checkAll (r:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (fare:ℚ):Bool:=
  let P:=parameters r k
  decide (0<P.w ∧ 0≤P.b ∧ 0<P.turn) && visit P fare 30 true ⟨0,32768,0,32768⟩

noncomputable section

def bound (P:Price) (d:ℝ):ℝ:= (P.w:ℝ)*chordCapacity ((P.a:ℝ)/(P.w:ℝ)) d+4*(P.b:ℝ)*d^2

theorem capacity_at {d a:ℝ} (ar:a∈Set.Icc 0 (Real.pi/2)) (de:d=Real.sin a) (P:Price) (pw:0<P.w) (pb:0≤P.b)
    (r:Box) (loTick:r.a≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true) (hiTick:r.A≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true)
    (al:(Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true r.a:ℝ)≤a) (au:a≤(Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true r.A:ℝ)):
    bound P d≤(cap P r:ℝ) ∧ (credit r:ℝ)≤chordCapacity 0 d:=by
  obtain ⟨lo,hi,cLo,cHi⟩:=Classification.B17Profile.Switch.SeventeenProfile.Grid.enclosesAt true loTick hiTick ar al au
  rw [←de] at lo hi
  change (r.d:ℝ)≤d at lo;change d≤(r.D:ℝ) at hi;change Real.cos a≤(r.v:ℝ) at cHi
  have l0:0≤(r.d:ℝ):=Rat.cast_nonneg.mpr (Classification.B17Profile.Switch.SeventeenProfile.Grid.sinLoAt_nonneg true _)
  have d0:=l0.trans lo
  have ca:=Real.cos_nonneg_of_mem_Icc (show a∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [ar.1,Real.pi_pos],ar.2⟩)
  have arc:Real.arcsin d=a:=de ▸ Real.arcsin_sin (by linarith [ar.1,Real.pi_pos]) ar.2
  have rt:Real.sqrt (1-d^2)=Real.cos a:=by
    rw [de,show 1-Real.sin a^2=Real.cos a^2 by linarith only [Real.sin_sq_add_cos_sq a],
      Real.sqrt_sq_eq_abs,abs_of_nonneg ca]
  have wp:0<(P.w:ℝ):=Rat.cast_pos.mpr pw
  have scale:(P.w:ℝ)*((P.a:ℝ)/(P.w:ℝ))=P.a:=by field_simp
  have left:=mul_le_mul_of_nonneg_left (mul_le_mul hi (add_le_add_left cHi 1) (by linarith only [ca]) (d0.trans hi)) wp.le
  have right:=mul_le_mul_of_nonneg_left (mul_le_mul hi (sub_le_sub_left cLo 1) (sub_nonneg.mpr (Real.cos_le_one _)) (d0.trans hi)) wp.le
  have extra:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d0 hi 2) (show 0≤4*(P.b:ℝ) by positivity)
  have lower:=mul_le_mul lo (add_le_add_left cLo 1) (by have z : (0:ℝ)≤(Classification.B17Profile.Switch.SeventeenProfile.Grid.cosLoAt true r.A:ℝ):=Rat.cast_nonneg.mpr (Classification.B17Profile.Switch.SeventeenProfile.Grid.cosLoAt_nonneg true r.A);linarith only [z]) d0
  have maxScale (l u:ℝ):(P.w:ℝ)*max l u=max ((P.w:ℝ)*l) ((P.w:ℝ)*u):=by
    rcases le_total l u with a|a
    · rw [max_eq_right a,max_eq_right (mul_le_mul_of_nonneg_left a wp.le)]
    · rw [max_eq_left a,max_eq_left (mul_le_mul_of_nonneg_left a wp.le)]
  constructor
  · simp only [bound,chordCapacity,rt,arc,maxScale,mul_add,←mul_assoc,scale,cap,Rat.cast_add,Rat.cast_max,Rat.cast_mul,Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one]
    apply add_le_add _ extra
    by_cases sign:0≤P.a
    · have pa : (0:ℝ)≤(P.a:ℝ):=Rat.cast_nonneg.mpr sign
      simp only [ite_eq_left sign,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
      exact max_le_max (by linarith only [left,mul_le_mul_of_nonneg_left au pa])
        (by linarith only [right,mul_le_mul_of_nonneg_left (sub_le_sub Real.pi_lt_d6.le al) pa])
    · have pa:(P.a:ℝ)≤0:=Rat.cast_nonpos.mpr (le_of_not_ge sign)
      simp only [ite_eq_right sign,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
      exact max_le_max (by linarith only [left,mul_le_mul_of_nonpos_left al pa])
        (by linarith only [right,mul_le_mul_of_nonpos_left (sub_le_sub Real.pi_gt_d6.le au) pa])
  · rw [chordCapacity,rt,zero_mul,zero_mul,add_zero,add_zero]
    exact le_trans (by simp only [credit,Rat.cast_mul,Rat.cast_add,Rat.cast_one]; linarith only [lower]) (le_max_left _ _)

theorem capacity {d g A:ℝ} (D:Domain d g A) (P:Price) (pw:0<P.w) (pb:0≤P.b)
    (r:Box) (fit:Fits r D.a D.b):
    bound P d≤(cap P r:ℝ) ∧ (credit r:ℝ)≤chordCapacity 0 d:=
  capacity_at D.a_range D.d_eq P pw pb r fit.a0 fit.a1 fit.al fit.au

theorem original {d g A:ℝ} (D:Domain d g A) (r:Rate) (k:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key) (fare:ℚ)
    (pay:checkAll r k fare=true):
    let P:=parameters r k
    (P.turn:ℝ)*g-A+bound P d≤(fare:ℝ):=by
  let P:=parameters r k
  obtain ⟨good,tree⟩:=Bool.and_eq_true_iff.mp pay
  obtain ⟨pw,pb,pt⟩:=of_decide_eq_true good
  let goal:=(P.turn:ℝ)*g-A+bound P d≤(fare:ℝ)
  have hloc (s:Box) (fit:Fits s D.a D.b) (ok:(localBox P fare s).ok):goal:=by
    have fit' : Fits (localBox P fare s) D.a D.b:=⟨fit.a0,fit.a1,fit.b0,fit.b1,fit.al,fit.au,fit.bl,fit.bu⟩
    have money:=accepted D (t:=adjusted P fare s) le_rfl pt (localBox P fare s) fit' ok
    obtain ⟨upper,lower⟩:=capacity D P pw pb s fit
    dsimp only [adjusted] at money
    push_cast at money
    dsimp only [goal];linarith only [money,upper,lower]
  have descend (n:ℕ) (b:Bool) (s:Box) (fit:Fits s D.a D.b) (yes:visit P fare n b s=true):goal:=by
    induction n generalizing b s with
    | zero=>exact hloc s fit (of_decide_eq_true yes)
    | succ n ih=>
      by_cases ok:(localBox P fare s).ok
      · exact hloc s fit ok
      cases b <;> simp only [visit,ite_eq_right ok,Bool.false_eq_true,ite_true,ite_false,Bool.and_eq_true] at yes
      · have mid:smallerB s≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true:=by have h:=fit.b0;have j:=fit.b1;unfold smallerB;omega
        rcases le_total D.b (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true (smallerB s):ℝ) with l|u
        · exact ih true {s with B:=smallerB s} ⟨fit.a0,fit.a1,fit.b0,mid,fit.al,fit.au,fit.bl,l⟩ yes.1
        · exact ih true {s with b:=smallerB s} ⟨fit.a0,fit.a1,mid,fit.b1,fit.al,fit.au,u,fit.bu⟩ yes.2
      · have mid:smallerA s≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true:=by have h:=fit.a0;have j:=fit.a1;unfold smallerA;omega
        rcases le_total D.a (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true (smallerA s):ℝ) with l|u
        · exact ih false {s with A:=smallerA s} ⟨fit.a0,mid,fit.b0,fit.b1,fit.al,l,fit.bl,fit.bu⟩ yes.1
        · exact ih false {s with a:=smallerA s} ⟨mid,fit.a1,fit.b0,fit.b1,u,fit.au,fit.bl,fit.bu⟩ yes.2
  apply descend 30 true _ _ tree
  constructor <;> first | decide | (simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using D.a_range.1) | (simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using D.b_range.1) |
    (norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt,Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks];linarith only [D.a_range.2,D.b_range.2,Real.pi_lt_d6])

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarSwitch
