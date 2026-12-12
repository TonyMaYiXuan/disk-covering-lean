module

public import DiskCovering.N30.Lower.B18.K10.Ears.ArcPrice
public import DiskCovering.N30.Lower.B18.K10.ShellGeometry.Acute

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellArc
open K9.Shell.Ears.NinePath B16.StarAngleSupport Ears.B18Actual.TenEarChord Ears.B18Actual.TenEarArcPrice

def envelope (l u : ℚ) := max (acute l) (acute u)+3*(u-l)^2/8
def accepts (small large tariff l u : ℚ) :=
  decide (large<bottomSq l ∨ topSq u<small ∨ envelope l u≤tariff)
def tree (small large tariff : ℚ) : Nat→ℚ→ℚ→Bool
  | 0,l,u=>accepts small large tariff l u
  | n+1,l,u=> accepts small large tariff l u ||
    (tree small large tariff n l ((l+u)/2) && tree small large tariff n ((l+u)/2) u)

noncomputable section
theorem endpoint (u : ℚ) : fee (Ears.B18Actual.TenEarArcPrice.price:ℝ) u≤(acute u:ℝ):=by
  have s:=K9.Shell.Ears.NinePath.Ring.Sine.sound u
  have twice:=K9.Shell.Ears.NinePath.Ring.Sine.sound (2*u)
  push_cast at twice
  rw [Real.sin_two_mul] at twice
  dsimp only [acute,fee,faceSupport,Ears.B18Actual.TenEarArcPrice.price];push_cast
  linarith only [s.2,twice.2]

theorem payment {small large tariff : ℚ} (depth : Nat) (l u : ℚ) (accept : tree small large tariff depth l u=true)
    {a : ℝ} (a0 : 0≤a) (a1 : a≤Real.pi/2) (lo : (small:ℝ)≤(Real.sin a)^2)
    (hi : (Real.sin a)^2≤(large:ℝ)) (good : 0≤l) (inL : (l:ℝ)≤a) (inU : a≤(u:ℝ)) :
    fee (Ears.B18Actual.TenEarArcPrice.price:ℝ) a≤(tariff:ℝ):=by
  have atLeaf (l u : ℚ) (ok : accepts small large tariff l u=true) (l0 : 0≤l)
      (aL : (l:ℝ)≤a) (aU : a≤(u:ℝ)) : fee (Ears.B18Actual.TenEarArcPrice.price:ℝ) a≤(tariff:ℝ):=by
    obtain ⟨s,t⟩:=angles a0 a1 l0 aL aU
    rcases of_decide_eq_true ok with dead|dead|valid
    · exact False.elim ((not_lt_of_ge (s.trans hi)) (Rat.cast_lt.mpr dead))
    · exact False.elim ((not_lt_of_ge (lo.trans t)) (Rat.cast_lt.mpr dead))
    · let C:=max (acute l:ℝ) (acute u:ℝ)
      have z:=ceiling (Ears.B18Actual.TenEarArcPrice.price:ℝ) (l:ℝ) (u:ℝ) a C aL aU
        ((endpoint l).trans (le_max_left _ _)) ((endpoint u).trans (le_max_right _ _))
      exact z.trans (by simpa only [envelope,Rat.cast_add,Rat.cast_max,Rat.cast_mul,Rat.cast_div,
        Rat.cast_pow,Rat.cast_sub,Rat.cast_ofNat,C] using (Rat.cast_le (K:=ℝ)).mpr valid)
  induction depth generalizing l u with
  | zero=>exact atLeaf l u accept good inL inU
  | succ n ih=>
    rcases Bool.or_eq_true_iff.mp accept with ok|kids
    · exact atLeaf l u ok good inL inU
    · obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp kids
      let m:=(l+u)/2
      have le:l≤u:=Rat.cast_le.mp (inL.trans inU)
      have m0 : 0≤m:=by dsimp only [m];linarith only [le,good]
      by_cases h:a≤(m:ℝ)
      · exact ih l m left good inL h
      · exact ih m u right m0 (le_of_not_ge h) inU

end
end DiskCovering.N30.Lower.B18.K10.ShellGeometry.B18Actual.TenShellArc
