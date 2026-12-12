module

public import DiskCovering.N30.Lower.B18.K10.Separator.Pay
public import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.N30.Lower.B18.K10.Separator.Pay
meta import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell
open Root (upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification
open scoped BigOperators
def valid (p : ℚ×ℚ) := decide (1≤p.1 ∧ 0≤p.2) && Classification.AngleSupport.check p.1 p.2 19 0 (1/2)
def floor7 (x : ℚ) : ℚ:=((⌊x*10^7⌋:Int):ℚ)/10^7
def low (x : ℚ) := floor7 (Exact.Interval.RationalTrig.sinRadianBounds x).1
def pl : ℚ:=3141592/10^6
def ph : ℚ:=3141593/10^6
def areaMax : ℚ:=12990381057/10^10
def count (n : Nat) := if n=3 then 57 else 41
def fee (n : Nat) : ℚ:=if n=3 then 7/20 else 1/2
def u (j : Nat) : ℚ:=((j:ℚ)+1)/100
def rate (n : Nat) (j : Nat) :=
  let t:=u j
  if n=3 then (1-3*t^2)/(4*t*(3-t^2)) else (1-6*t^2+t^4)/(16*t*(1-t^2))
def shift (m : Nat) (l : ℚ):=min (11/50) (max 0 (l/2-(m-1:Nat)*(11/50)))
def pole (m : Nat) (l : ℚ):=Classification.AngleSupport.cosBound (2*shift m l)
def radius (m : Nat) (l : ℚ):=let c:=pole m l;floor7 (Classification.AngleSupport.lowerRoot c 21 0 c)
def wedge (l h : ℚ):=max 0 (low ((l+h)/2)-(h-l)/2)
def chord (l : ℚ) := max 0 (low (l/2))
def leaf (lines : List (ℚ×ℚ)) (n m f : Nat) (l h : ℚ) :=
  let U:=upperRadiusQ
  let c:=pole m l
  let b:=radius m l
  let Z:=4*b^2*(chord l)^2
  decide (ph<l ∨ (m:ℚ)*(11/25)<l ∨ h<2*pl-(18-m:Nat)*(11/25) ∨ c^2<1-U^2) ||
  (decide (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-U^2) &&
    (decide ((2*(n:ℚ)*U)^2<Z) || lines.any fun p=>(List.range (count n)).any fun j=>
      decide (0≤rate n j ∧ (f:ℚ)*areaMax*U^2+((n:ℚ)/u j-fee n)*U^2<
        (p.1*(2*pl-h)-(18-m:Nat)*p.2)/2+b^2*wedge l h/2+rate n j*Z)))
def visit (lines : List (ℚ×ℚ)) (n m f : Nat) : Nat→ℚ→ℚ→Bool
  | 0,l,h=>leaf lines n m f l h
  | d+1,l,h=>leaf lines n m f l h || (visit lines n m f d l ((l+h)/2) && visit lines n m f d ((l+h)/2) h)
def accept (lines : List (ℚ×ℚ)) (n m : Nat) (f : Int) := if f<0 then true else visit lines n m f.toNat 15 0 (22/7)

noncomputable section

structure Source (lines : List (ℚ×ℚ)) (n m f : Nat) where
  angle : ℝ
  geom : ℝ
  chordSq : ℝ
  outside : ℝ
  lowAngle : 0≤angle
  shortAngle : angle≤Real.pi
  firstLength : angle≤(m:ℝ)*(11/25)
  otherLength : 2*Real.pi-angle≤(18-m:Nat)*(11/25)
  geom0 : 0≤geom
  footprint : geom^2+1-upperRadius^2≤2*geom*Real.cos (max 0 (angle/2-(m-1:Nat)*(11/50)))
  chordFloor : 4*geom^2*Real.sin (angle/2)^2≤chordSq
  chainCap : chordSq≤(2*(n:ℝ)*upperRadius)^2
  side : ∀p∈lines,(p.1:ℝ)*(2*Real.pi-angle)-(18-m:Nat)*(p.2:ℝ)≤2*outside
  paid : ∀j<count n,outside+geom^2*Real.sin angle/2+(rate n j:ℝ)*chordSq≤
    (f:ℝ)*(areaMax:ℝ)*upperRadius^2+((n:ℝ)/(u j:ℝ)-(fee n:ℝ))*upperRadius^2

private theorem round_floor (x : ℚ) : floor7 x≤x:=by
  dsimp only [floor7]
  apply (div_le_iff₀ (by norm_num : (0:ℚ)<10^7)).mpr
  exact Int.floor_le _
private theorem sin_lower (v : ℚ) (fits : |v|≤7) : (low v:ℝ)≤Real.sin (v:ℝ):=
  (Rat.cast_le.mpr (round_floor _)).trans (Exact.Interval.RationalTrig.sinRadian_enclosed v fits).1

private theorem cell {lines : List (ℚ×ℚ)} {n m f : Nat} (G : Source lines n m f) (l h : ℚ)
    (l0 : 0≤l) (h4 : h≤22/7) (lo : (l:ℝ)≤G.angle) (hi : G.angle≤(h:ℝ))
    (prices:lines.all valid=true) (ok : leaf lines n m f l h=true) : False:=by
  let d:=G.angle
  let a:=max 0 (d/2-(m-1:Nat)*(11/50):ℝ)
  let t:=shift m l
  let c:=pole m l
  let b:=radius m l
  let Z:=4*b^2*(chord l)^2
  have d0:=G.lowAngle
  have dp:=G.shortAngle
  have lr : (0:ℝ)≤(l:ℝ) := Rat.cast_nonneg.mpr l0
  have h4r:(h:ℝ)≤22/7:=by have t := Rat.cast_le (K := ℝ).mpr h4; push_cast at t; exact t
  have tail:=G.otherLength
  have first:=G.firstLength
  have πl:(pl:ℝ)≤Real.pi:=by norm_num [pl];linarith only [Real.pi_gt_d6]
  have πh:Real.pi≤(ph:ℝ):=by norm_num [ph];linarith only [Real.pi_lt_d6]
  have s0:(0:ℚ)≤t:=by dsimp [t,shift];exact le_min (by norm_num) (le_max_left _ _)
  have s1:(t:ℝ)≤11/50:=by dsimp only [t,shift];push_cast;exact min_le_left _ _
  have sa:(t:ℝ)≤a:=by
    dsimp only [t,shift,a,d];push_cast
    exact (min_le_right _ _).trans (max_le_max_left _ (by linarith only [lo]))
  have ap:a≤Real.pi:=by
    apply max_le Real.pi_pos.le
    have hn : 0≤((m-1:Nat):ℝ):=by positivity
    dsimp only [d]
    linarith only [dp,hn,Real.pi_pos]
  have hard:=Classification.AngleSupport.interval_cos (show 0≤2*t by positivity) (g:=2*(t:ℝ))
    (by push_cast;rfl) (by linarith only [s1])
  have linear:Real.cos a≤(c:ℝ):=by
    have x:=Real.cos_le_cos_of_nonneg_of_le_pi (Rat.cast_nonneg.mpr s0) ap sa
    have same : 2*(t:ℝ)/2=(t:ℝ):=by ring
    rw [same] at hard
    exact x.trans hard
  have Gfoot:=G.footprint
  change G.geom^2+1-upperRadius^2≤2*G.geom*Real.cos a at Gfoot
  have rad:=Gfoot.trans (mul_le_mul_of_nonneg_left linear (by have:=G.geom0;positivity))
  rcases Bool.or_eq_true_iff.mp ok with immediate|main
  · obtain fail|fail|fail|fail:=of_decide_eq_true immediate
    · exact (not_lt_of_ge (lo.trans (dp.trans πh))) (Rat.cast_lt.mpr fail)
    · have h':(m:ℝ)*(11/25)<(l:ℝ):=by have t := Rat.cast_lt (K := ℝ).mpr fail; push_cast at t; exact t
      linarith only [first,lo,h']
    · have h':(h:ℝ)<2*(pl:ℝ)-(18-m:Nat)*(11/25):=by have t := Rat.cast_lt (K := ℝ).mpr fail; push_cast at t; exact t
      linarith only [h',hi,tail,πl]
    · have fail':(c:ℝ)^2<1-upperRadius^2:=by unfold upperRadius; exact_mod_cast fail
      nlinarith only [fail',rad,sq_nonneg (G.geom-(c:ℝ))]
  obtain ⟨tested,rest⟩:=Bool.and_eq_true_iff.mp main
  obtain ⟨b0,bc,bStrict⟩:=of_decide_eq_true tested
  have b0r:0≤(b:ℝ):=Rat.cast_nonneg.mpr b0
  have bound:(b:ℝ)≤G.geom:=by
    by_contra! smaller
    have cUpper:(b:ℝ)≤(c:ℝ):=Rat.cast_le.mpr bc
    have gap':2*(c:ℝ)*(b:ℝ)<(b:ℝ)^2+1-upperRadius^2:=by unfold upperRadius; exact_mod_cast bStrict
    nlinarith only [gap',rad,mul_nonneg (sub_nonneg.mpr smaller.le) (show 0≤2*(c:ℝ)-G.geom-(b:ℝ) by linarith only [smaller,cUpper])]
  have half0:=Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤G.angle/2 by linarith) (by linarith only [dp,Real.pi_pos])
  have ss:=sin_lower (l/2) (by apply abs_le.mpr;constructor <;> linarith only [l0,Rat.cast_le.mp (lo.trans hi),h4])
  have sr:Real.sin ((l:ℝ)/2)≤Real.sin (G.angle/2):=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [lr,Real.pi_pos]) (by linarith only [dp]) (by linarith only [lo])
  have sh:(chord l:ℝ)≤Real.sin (G.angle/2):=by
    unfold chord;push_cast
    exact max_le half0 ((by simpa only [Rat.cast_div,Rat.cast_ofNat] using ss : _≤Real.sin ((l:ℝ)/2)).trans sr)
  have sh0:0≤(chord l:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
  have prod:=mul_le_mul (pow_le_pow_left₀ b0r bound 2) (pow_le_pow_left₀ sh0 sh 2) (sq_nonneg _) (sq_nonneg _)
  have zz:(Z:ℝ)≤G.chordSq:=by dsimp only [Z];push_cast;nlinarith only [prod,G.chordFloor]
  rcases Bool.or_eq_true_iff.mp rest with cut|priced
  · have bad:(2*(n:ℝ)*upperRadius)^2<(Z:ℝ):=by unfold upperRadius; exact_mod_cast of_decide_eq_true cut
    linarith only [bad,zz,G.chainCap]
  obtain ⟨p,member,pass⟩:=List.any_eq_true.mp priced
  obtain ⟨j,jm,bill⟩:=List.any_eq_true.mp pass
  obtain ⟨kpos,cost⟩:=of_decide_eq_true bill
  have edgep:1≤p.1:=(of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp prices p member)).1).1
  have source:=G.side p member
  have lb:2*(pl:ℝ)-(h:ℝ)≤2*Real.pi-G.angle:=by linarith only [πl,hi]
  have affine:=mul_le_mul_of_nonneg_left lb (Rat.cast_nonneg.mpr (le_trans (by norm_num) edgep))
  have ratep:=mul_le_mul_of_nonneg_left zz (Rat.cast_nonneg.mpr kpos)
  have mat:=G.paid j (List.mem_range.mp jm)
  have localSin:=sin_lower ((l+h)/2) (by apply abs_le.mpr;constructor <;> linarith only [l0,Rat.cast_le.mp (lo.trans hi),h4])
  have lips:=Real.abs_sin_sub_sin_le G.angle ((l+h:ℚ)/2:ℚ)
  have clos : |G.angle-(((l+h)/2:ℚ):ℝ)|≤(((h-l)/2:ℚ):ℝ):=by push_cast;rw [abs_le];constructor <;> linarith only [hi,lo]
  have ww:(wedge l h:ℝ)≤Real.sin G.angle:=by
    unfold wedge;push_cast
    apply max_le (Real.sin_nonneg_of_nonneg_of_le_pi d0 dp)
    have slope:=(abs_le.mp (lips.trans clos)).1
    push_cast at slope localSin
    linarith only [slope,localSin]
  have w0:0≤(wedge l h:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
  have prodW:=mul_le_mul (pow_le_pow_left₀ b0r bound 2) ww w0 (sq_nonneg _)
  have realCost:(f:ℝ)*(areaMax:ℝ)*upperRadius^2+((n:ℝ)/(u j:ℝ)-(fee n:ℝ))*upperRadius^2<
      ((p.1:ℝ)*(2*(pl:ℝ)-(h:ℝ))-(18-m:Nat)*(p.2:ℝ))/2+(b:ℝ)^2*(wedge l h:ℝ)/2+(rate n j:ℝ)*(Z:ℝ):=by
    have t := Rat.cast_lt (K := ℝ).mpr cost
    dsimp only [b, Z]
    unfold upperRadius
    push_cast at t ⊢
    exact t
  linarith only [realCost,prodW,source,affine,ratep,mat]

theorem impossible {lines : List (ℚ×ℚ)} {n m f : Nat} (G : Source lines n m f)
    (prices : lines.all valid=true) (ok : visit lines n m f 15 0 (22/7)=true) : False:=by
  have go (d : Nat) (l h : ℚ) (l0:0≤l) (h4:h≤22/7) (lo:(l:ℝ)≤G.angle) (hi:G.angle≤(h:ℝ))
      (checked:visit lines n m f d l h=true):False:=by
    induction d generalizing l h with
    | zero=>exact cell G l h l0 h4 lo hi prices checked
    | succ d ih=>
      rcases Bool.or_eq_true_iff.mp checked with done|both
      · exact cell G l h l0 h4 lo hi prices done
      obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp both
      have order:=Rat.cast_le.mp (lo.trans hi)
      rcases le_total G.angle (((l+h)/2:ℚ):ℝ) with a|a
      · exact ih _ _ l0 (by linarith only [order,h4]) lo a left
      · exact ih _ _ (by linarith only [order,l0]) h4 a hi right
  exact go 15 0 (22/7) le_rfl le_rfl (by simpa only [Rat.cast_zero] using G.lowAngle)
    (by norm_num;linarith only [G.shortAngle,Real.pi_lt_d6]) ok

end
end DiskCovering.N30.Lower.B18.K10.Separator.B18Actual.TenSeparatorCell
