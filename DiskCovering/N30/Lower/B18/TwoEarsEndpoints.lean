module

public import DiskCovering.N30.Lower.B18.TwoEarsRadius
public import DiskCovering.N30.Lower.B18.TwoEarsFive
meta import DiskCovering.N30.Lower.B18.TwoEarsRadius
meta import DiskCovering.N30.Lower.B18.TwoEarsFive

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Endpoints
open Root (upperRadius)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile DiskCovering.N30.Lower.B18.OriginalEars
open scoped BigOperators
noncomputable section

def thresholds : List (ℚ×ℕ):=[(3.61,30),(3.64,37),(3.67,38),(3.70,37),(3.73,36),(3.76,36),(3.79,28)]

def rat : List (ℚ×ℕ)→ℚ→ℚ
  | [],_=>0
  | (b,n)::rest,s=>(if s≤b^2 then (n:ℚ)/1000 else 0)+rat rest s

def credit : List (ℚ×ℕ)→ℝ→ℝ
  | [],_=>0
  | (b,n)::rest,s=>(if s≤(b:ℝ)^2 then (n:ℝ)/1000 else 0)+credit rest s

theorem nonneg (w : List (ℚ×ℕ)) (s : ℝ) : 0≤credit w s:=by
  induction w with
  | nil=>exact le_rfl
  | cons h tail ih=>
    rcases h with ⟨b,n⟩
    dsimp only [credit]
    split
    · exact add_nonneg (by positivity) ih
    · simpa using ih

theorem antitone (w : List (ℚ×ℕ)) {s t : ℝ} (h : s≤t) : credit w t≤credit w s:=by
  induction w with
  | nil=>exact le_rfl
  | cons item rest ih=>
    obtain ⟨b,n⟩:=item
    simp only [credit]
    apply add_le_add _ ih
    by_cases hi : t≤(b:ℝ)^2
    · rw [ite_eq_left hi,ite_eq_left (h.trans hi)]
    · rw [ite_eq_right hi]
      split <;> positivity

theorem embed (w : List (ℚ×ℕ)) (s : ℚ) : credit w (s:ℝ)=(rat w s:ℝ):=by
  induction w with
  | nil=>simp [credit,rat]
  | cons item rest ih=>
    rcases item with ⟨b,n⟩
    simp only [credit,rat,Rat.cast_add,←ih]
    by_cases less : s≤b^2
    · rw [ite_eq_left less,ite_eq_left (by exact_mod_cast less : (s:ℝ)≤(b:ℝ)^2)]
      push_cast; rfl
    · rw [ite_eq_right less,ite_eq_right (by exact_mod_cast less : ¬(s:ℝ)≤(b:ℝ)^2),Rat.cast_zero]

namespace RadiusCredit
variable {t : Tariff}
def small (r : Strip t true) := r.h^2+(axisGap r)^2
def large (r : Strip t true) := r.h^2+(r.w+r.d)^2
def localRate (both : Bool) (f : ℚ→ℚ) (r : Strip t true) : Tariff:=⟨t.m,t.b-f (small r)-(if both then f (large r) else 0),t.angle⟩
def localStrip (both : Bool) (f : ℚ→ℚ) (r : Strip t true) : Strip (localRate both f r) true:=⟨r.a,r.A,r.b,r.B⟩
def tree (both : Bool) (f : ℚ→ℚ) : ℕ→Bool→Strip t true→Bool
  | 0,_,r=>decide (localStrip both f r).ok
  | n+1,s,r=>if (localStrip both f r).ok then true else if s then
    tree both f n false {r with A:=smallerA r} && tree both f n false {r with a:=smallerA r}
    else tree both f n true {r with B:=smallerB r} && tree both f n true {r with b:=smallerB r}

theorem certificate (both : Bool) (f : ℚ→ℚ) (c : ℝ→ℝ) (anti : Antitone c) (cast : ∀ z : ℚ,c (z:ℝ)=(f z:ℝ))
    (pos : 0<t.m) (angle : 0≤t.angle) (check : tree (t:=t) both f 30 true ⟨0,32768,0,32768⟩=true)
    {d g A : ℝ} (S : Domain d g A) :
    (t.m:ℝ)*g-(t.b:ℝ)+c S.floorRadius+(if both then c S.peakRadius else 0)≤A-chordCapacity (t.angle:ℝ) d:=by
  let goal:=(t.m:ℝ)*g-(t.b:ℝ)+c S.floorRadius+(if both then c S.peakRadius else 0)≤A-chordCapacity (t.angle:ℝ) d
  have leaf (r : Strip t true) (fit : Fits r S.a S.b) (pass : (localStrip both f r).ok) : goal:=by
    have same : Fits (localStrip both f r) S.a S.b:=⟨fit.a0,fit.a1,fit.b0,fit.b1,fit.al,fit.au,fit.bl,fit.bu⟩
    have lucky:=accepted (t:=localRate both f r) S angle pos (localStrip both f r) same pass
    obtain ⟨ls,lb⟩:=strip_radius_bounds S r fit
    have a:=anti ls
    have b:=anti lb
    change _≤c (small r:ℝ) at a
    change _≤c (large r:ℝ) at b
    rw [cast] at a b
    norm_num only [localRate,Rat.cast_sub,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at lucky
    dsimp only [goal]
    cases both <;> simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_zero] at lucky ⊢ <;> linarith only [a,b,lucky]
  have verify (n : ℕ) (s : Bool) (r : Strip t true) (yes : tree both f n s r=true) (fit : Fits r S.a S.b) : goal:=by
    induction n generalizing s r with
    | zero=>exact leaf r fit (of_decide_eq_true yes)
    | succ n ih=>
      by_cases ok : (localStrip both f r).ok
      · exact leaf r fit ok
      cases s
      · simp only [tree,ite_eq_right ok,Bool.false_eq_true,ite_false,Bool.and_eq_true] at yes
        have mid : smallerB r≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true:=by have a:=fit.b0;have b:=fit.b1;dsimp only [smallerB];omega
        rcases le_total S.b (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true (smallerB r):ℝ) with l|h
        · exact ih true _ yes.1 ⟨fit.a0,fit.a1,fit.b0,mid,fit.al,fit.au,fit.bl,l⟩
        · exact ih true _ yes.2 ⟨fit.a0,fit.a1,mid,fit.b1,fit.al,fit.au,h,fit.bu⟩
      · simp only [tree,ite_eq_right ok,ite_true,Bool.and_eq_true] at yes
        have mid : smallerA r≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true:=by have a:=fit.a0;have b:=fit.a1;dsimp only [smallerA];omega
        rcases le_total S.a (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true (smallerA r):ℝ) with l|h
        · exact ih false _ yes.1 ⟨fit.a0,mid,fit.b0,fit.b1,fit.al,l,fit.bl,fit.bu⟩
        · exact ih false _ yes.2 ⟨mid,fit.a1,fit.b0,fit.b1,h,fit.au,fit.bl,fit.bu⟩
  apply verify 30 true _ check
  exact ⟨by change (0:ℕ)≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true; decide,
    by change (32768:ℕ)≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true; decide,
    by change (0:ℕ)≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true; decide,
    by change (32768:ℕ)≤Classification.B17Profile.Switch.SeventeenProfile.Grid.ticks true; decide,
    by simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using S.a_range.1,
    by norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt];linarith only [S.a_range.2,Real.pi_lt_d6],
    by simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using S.b_range.1,
    by norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt];linarith only [S.b_range.2,Real.pi_lt_d6]⟩

end RadiusCredit

def rate : Tariff:=⟨9.5,2.3245,1/2⟩
abbrev small := @RadiusCredit.small rate
abbrev large := @RadiusCredit.large rate
abbrev localRate := @RadiusCredit.localRate rate true (rat thresholds)
abbrev localStrip := @RadiusCredit.localStrip rate true (rat thresholds)
abbrev tree := @RadiusCredit.tree rate true (rat thresholds)

theorem ordinary_checked : tree 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

theorem endpoint_strip {d g A : ℝ} (S : Domain d g A) :
    9.5*g-2.3245+credit thresholds S.floorRadius+credit thresholds S.peakRadius≤A-chordCapacity (1/2) d:=by
  convert RadiusCredit.certificate true (t:=rate) (rat thresholds) (credit thresholds)
    (fun _ _ h=>antitone thresholds h) (embed thresholds) (by norm_num [rate]) (by norm_num [rate]) ordinary_checked S using 1
  all_goals norm_num [rate]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def value (i : Fin D.B) := credit thresholds ((q:ℝ)^2*sqNorm (D.center (O D i)))

theorem ordinary (hU : D.rho<upperRadius) (i : Fin D.B) :
    9.5*Classification.ShortCaps.edgeTurn D i-2.3245+value D i+value D (N D i)≤
      Classification.ShortCaps.edgeCross D i/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  obtain ⟨S,_,_,physical⟩:=located_pair D i hU
  have h:=endpoint_strip S
  rcases physical with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at h
  · exact h
  · dsimp only [value,O,N,Classification.ShortCaps.edgeTurn,Classification.ShortCaps.edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] at h ⊢
    linarith only [h]

end
end DiskCovering.N30.Lower.B18.TwoEars.Endpoints
