module

public import DiskCovering.N30.Lower.Classification.B16Profile.OnePathPrice
meta import DiskCovering.N30.Lower.Classification.B16Profile.OnePathPrice

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis
open Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B16Profile.SixteenProfile B16.StarAngleSupport

def πend (w : ℚ) : ℚ := if 0≤w then 3.141593 else 3.141592
def mixedLeaf (w p fare l u : ℚ) :=
  let m:=(l+u)/2;let e:=(u-l)/2
  decide (|m|≤7 ∧ 2*(Exact.Interval.RationalTrig.sinRadianBounds m).2+w*πend w-(w+p)*m+(2+|w+p|)*e≤fare)
def mixed : Nat→ℚ→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,w,p,c,l,u=>mixedLeaf w p c l u
  | n+1,w,p,c,l,u=>mixedLeaf w p c l u || (mixed n w p c l ((l+u)/2) && mixed n w p c ((l+u)/2) u)
def checked (w p c : ℚ) := decide (0≤p) &&
  check ((w-p)/2) (c/2) 18 0 3.142 && mixed 18 w p c 0 1.571

abbrev Kind:=Fin 4
def q (high : Bool) : ℚ:=if high then 0.9 else 0.81
def w (high : Bool) : Kind→ℚ:=![q high,q high,0,-q high]
def p (high : Bool) : Kind→ℚ:=![0.5,0,0.5,q high]
def fare (high : Bool) : Kind→ℚ:=if high then ![3.144,3.624,2.1,1.016] else ![2.935,3.513,2.1,1.147]
def owner : ℚ:=0.824
set_option maxRecDepth 10000 in
theorem tables : ∀b : Bool,∀j : Kind,checked (w b j) (p b j) (fare b j)=true:=by native_decide
theorem singleTable : check (-0.5) owner 18 0 3.142=true:=by native_decide

noncomputable section
private theorem mixed_leaf {x : ℝ} (w p c l u : ℚ) (hx : (l:ℝ)≤x ∧ x≤(u:ℝ))
    (h : mixedLeaf w p c l u=true) : 2*Real.sin x+(w:ℝ)*Real.pi-((w:ℝ)+p)*x≤(c:ℝ):=by
  let m:ℚ:=(l+u)/2
  let e:ℚ:=(u-l)/2
  obtain ⟨dom,budget⟩:=of_decide_eq_true h
  have delta : |x-(m:ℝ)|≤(e:ℝ):=by
    dsimp [m,e];push_cast;rw [abs_le];constructor <;> linarith only [hx.1,hx.2]
  have sin:Real.sin x≤((Exact.Interval.RationalTrig.sinRadianBounds m).2:ℝ)+e:=by
    linarith only [(abs_le.mp ((Real.abs_sin_sub_sin_le x (m:ℝ)).trans delta)).2,(Exact.Interval.RationalTrig.sinRadian_enclosed m dom).2]
  have slope:=mul_le_mul_of_nonneg_left delta (abs_nonneg ((w:ℝ)+p))
  rw [←abs_mul] at slope
  have line: -(((w:ℝ)+p)*(x-m))≤|((w:ℝ)+p)*(x-m)|:=neg_le_abs _
  have pi : (w:ℝ)*Real.pi≤(w:ℝ)*(πend w:ℝ):=by
    by_cases pos:0≤w
    · exact mul_le_mul_of_nonneg_left (by simpa [πend,pos] using Real.pi_lt_d6.le) (by exact_mod_cast pos)
    · exact mul_le_mul_of_nonpos_left (by simpa [πend,pos] using Real.pi_gt_d6.le) (by exact_mod_cast le_of_not_ge pos)
  have upper:2*((Exact.Interval.RationalTrig.sinRadianBounds m).2:ℝ)+(w:ℝ)*(πend w:ℝ)-((w:ℝ)+p)*m+(2+|(w:ℝ)+p|)*e≤(c:ℝ):=by
    exact_mod_cast budget
  linarith only [upper,line,slope,sin,pi]

private theorem mixed_sound {x : ℝ} (n : Nat) (w p c l u : ℚ) (hx : (l:ℝ)≤x ∧ x≤(u:ℝ))
    (ok : mixed n w p c l u=true) : 2*Real.sin x+(w:ℝ)*Real.pi-((w:ℝ)+p)*x≤(c:ℝ):=by
  induction n generalizing l u with
  | zero=>exact mixed_leaf _ _ _ _ _ hx ok
  | succ n ih=>
    rcases Bool.or_eq_true_iff.mp ok with yes|both
    · exact mixed_leaf _ _ _ _ _ hx yes
    · obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp both
      rcases le_total x (((l+u)/2:ℚ):ℝ) with low|upper
      · exact ih _ _ ⟨hx.1,low⟩ left
      · exact ih _ _ ⟨upper,hx.2⟩ right

theorem pair_at {w p c : ℚ} (ok : checked w p c=true) {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    chordCapacity (w:ℝ) d+chordCapacity (-(p:ℝ)) d≤(c:ℝ):=by
  obtain ⟨pre,interval⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨pos,single⟩:=Bool.and_eq_true_iff.mp pre
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (by exact_mod_cast of_decide_eq_true pos) lo hi
  · intro x domain
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=(w-p)/2) (C:=c/2) (by push_cast; rfl) (by push_cast; rfl) single domain
  · intro x h h'
    exact mixed_sound 18 _ _ _ 0 1.571 ⟨by simpa using h,by norm_num;linarith only [h',Real.pi_lt_d6]⟩ interval

theorem pair (high : Bool) (j : Kind) {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    chordCapacity (w high j) d+chordCapacity (-p high j) d≤(fare high j:ℝ):=
  by simpa only [Rat.cast_neg] using pair_at (tables high j) lo hi

theorem single {x : ℝ} (hx : x∈Set.Icc 0 Real.pi) : faceSupport x+(-0.5)*x≤(owner:ℝ):=
  Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.5) (C:=owner) (by norm_num) rfl singleTable hx
end
end DiskCovering.N30.Lower.B18.K10.Pairs.B18Actual.TenPairAxis
