module

public import DiskCovering.N30.Lower.B18.TwoEarsEndpointLedger
meta import DiskCovering.N30.Lower.B18.TwoEarsEndpointLedger

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Path.NinePath.Rebate
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile DiskCovering.N30.Lower.B18.TwoEars TwoEars.Endpoints DiskCovering.N30.Lower.B18.OriginalEars
noncomputable section

def bill (s : ℝ) := max 0 (0.168*(3.807^2-s))
def rationalBill (s : ℚ) := max 0 (0.168*(3.807^2-s))
def sheet : Tariff:=⟨9.6,2.361,1/2⟩
theorem checked : TwoEars.Endpoints.RadiusCredit.tree (t:=sheet) true rationalBill 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def value (i : Fin D.B):=bill ((q:ℝ)^2*sqNorm (D.center (Classification.B17Profile.Outer.SeventeenProfile.O D i)))

theorem ordinary (hU : D.rho<upperRadius) (i : Fin D.B) :
    9.6*Classification.ShortCaps.edgeTurn D i-2.361+value D i+value D (Classification.B17Profile.Outer.SeventeenProfile.N D i)≤
      Classification.ShortCaps.edgeCross D i/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  obtain ⟨S,_,_,physical⟩:=located_pair D i hU
  have anti : Antitone bill:=fun a b h=>max_le_max_left _ (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by norm_num))
  have embed (s : ℚ) : bill (s:ℝ)=(rationalBill s:ℝ):=by norm_num [bill,rationalBill]
  have paid:=TwoEars.Endpoints.RadiusCredit.certificate true rationalBill bill anti embed (t:=sheet) (by norm_num [sheet]) (by norm_num [sheet]) checked S
  norm_num only [ite_true,sheet,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at paid
  dsimp only [value,Classification.ShortCaps.edgeTurn,Classification.ShortCaps.edgeCross,Classification.B17Profile.Outer.SeventeenProfile.O,Classification.B17Profile.Outer.SeventeenProfile.N,Classification.B17Profile.Switch.SeventeenProfile.chord]
  rcases physical with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at paid <;> linarith only [paid]

private theorem one_variable {l u x k h z : ℝ} (z0 : 0≤z) (lo : l≤x) (hi : x≤u) (lt : l<u)
    (atL : h≤k*l+z*(u^2-l^2)) (atU : h≤k*u) :
    h≤k*x+z*(u^2-x^2):=by
  have c:=mul_le_mul_of_nonneg_right atL (sub_nonneg.mpr hi)
  have d:=mul_le_mul_of_nonneg_right atU (sub_nonneg.mpr lo)
  have gap:=mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  have e:=mul_nonneg gap (sub_nonneg.mpr lt.le)
  have product : h*(u-l)≤(k*x+z*(u^2-x^2))*(u-l):=by nlinarith only [c,d,mul_nonneg z0 e]
  exact le_of_mul_le_mul_right product (sub_pos.mpr lt)

theorem one_ray {l u x k h z : ℝ} (z0 : 0≤z) (lo : l≤x) (lt : l<u) (k0 : 0≤k)
    (atL : h≤k*l+z*(u^2-l^2)) (atU : h≤k*u) :
    h≤k*x+max 0 (z*(u^2-x^2)):=by
  rcases le_total x u with hi|hi
  · linarith only [one_variable z0 lo hi lt atL atU,le_max_right (0:ℝ) (z*(u^2-x^2))]
  · linarith only [atU,mul_le_mul_of_nonneg_left hi k0,le_max_left (0:ℝ) (z*(u^2-x^2))]

/-- A clipped quadratic rebate is concave below its cutoff. Every rectangle on
the two owner radii therefore reduces to three corners by symmetry. -/
theorem corners {h k x y : ℝ} (k0 : 0≤k) (lx : (q:ℝ)-1≤x) (ly : (q:ℝ)-1≤y)
    (aa : h≤k*((q:ℝ)-1)^2+2*(0.168*(3.807^2-((q:ℝ)-1)^2)))
    (ab : h≤k*((q:ℝ)-1)*3.807+0.168*(3.807^2-((q:ℝ)-1)^2))
    (bb : h≤k*3.807^2) : h≤x*y*k+bill (x^2)+bill (y^2):=by
  let L:ℝ:=(q:ℝ)-1
  have pos : 0≤L:=by norm_num [L,q,upperRadiusQ]
  have lt : L<3.807:=by norm_num [L,q,upperRadiusQ]
  have a:=one_ray (z:=0.168) (by norm_num) (l:=L) (u:=3.807) (x:=y) (k:=k*L) (h:=h-0.168*(3.807^2-L^2)) ly lt (mul_nonneg k0 pos)
    (by dsimp only [L];nlinarith only [aa]) (by dsimp only [L];linarith only [ab])
  have b:=one_ray (z:=0.168) (by norm_num) (l:=L) (u:=3.807) (x:=y) (k:=k*3.807) (h:=h) ly lt (mul_nonneg k0 (by norm_num))
    (by dsimp only [L];nlinarith only [ab]) (by nlinarith only [bb])
  change _≤_+bill (y^2) at a b
  have c:=one_ray (z:=0.168) (by norm_num) (l:=L) (u:=3.807) (x:=x) (k:=y*k) (h:=h-bill (y^2)) lx lt (mul_nonneg (pos.trans ly) k0)
    (by nlinarith only [a]) (by nlinarith only [b])
  change _≤_+bill (x^2) at c
  nlinarith only [c]

end
end DiskCovering.N30.Lower.B18.K9.Path.NinePath.Rebate
