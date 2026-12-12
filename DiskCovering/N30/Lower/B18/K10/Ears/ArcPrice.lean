module

public import DiskCovering.N30.Lower.B18.K10.Ears.Chord
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.BoundaryBoxes

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcPrice
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.NinePath B16.StarAngleSupport
open DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarChord

def price : ℚ := 9/20
def acute (u : ℚ) := (K9.Shell.Ears.NinePath.Ring.Sine.bounds u).2+(K9.Shell.Ears.NinePath.Ring.Sine.bounds (2*u)).2/2+price*u
def obtuse (u : ℚ) := (K9.Shell.Ears.NinePath.Ring.Sine.bounds u).2-(K9.Shell.Ears.NinePath.Ring.Sine.bounds (2*u)).1/2+price*(3.141593-u)
def point (u : ℚ) := max (acute u) (obtuse u)
def top (l u : ℚ) := max (point l) (point u)+3*(u-l)^2/8
def bottomSq (l : ℚ) := (max 0 (K9.Shell.Ears.NinePath.Ring.Sine.bounds l).1)^2
def topSq (u : ℚ) := if u≤1.570796 then (min 1 (K9.Shell.Ears.NinePath.Ring.Sine.bounds u).2)^2 else 1

def check (small large tariff : ℚ) : Nat→ℚ→ℚ→Bool
  | 0,l,u => decide (large<bottomSq l ∨ topSq u<small ∨ top l u≤tariff)
  | depth+1,l,u => decide (large<bottomSq l ∨ topSq u<small ∨ top l u≤tariff) ||
    (check small large tariff depth l ((l+u)/2) && check small large tariff depth ((l+u)/2) u)

noncomputable section
theorem atPoint (u : ℚ) :
    fee (price:ℝ) u≤(point u:ℝ) ∧ fee (price:ℝ) (Real.pi-u)≤(point u:ℝ):=by
  have s:=K9.Shell.Ears.NinePath.Ring.Sine.sound u
  have t:=K9.Shell.Ears.NinePath.Ring.Sine.sound (2*u)
  push_cast at t
  rw [Real.sin_two_mul] at t
  simp only [point,Rat.cast_max]
  constructor
  · apply LE.le.trans _ (le_max_left _ _)
    dsimp only [acute,fee,faceSupport,price];push_cast
    linarith only [s.2,t.2]
  · apply LE.le.trans _ (le_max_right _ _)
    dsimp only [obtuse,fee,faceSupport,price];push_cast
    rw [Real.sin_pi_sub,Real.cos_pi_sub]
    linarith only [s.2,t.1,Real.pi_lt_d6]

theorem inside {a : ℝ} {l u : ℚ} (hl : (l:ℝ)≤a) (hu : a≤(u:ℝ)) :
    max (fee (price:ℝ) a) (fee (price:ℝ) (Real.pi-a))≤(top l u:ℝ):=by
  let C:=max (point l:ℝ) (point u:ℝ)
  have ll:=(atPoint l)
  have uu:=(atPoint u)
  have left : (point l:ℝ)≤C:=le_max_left _ _
  have right : (point u:ℝ)≤C:=le_max_right _ _
  have A:=ceiling (price:ℝ) (l:ℝ) (u:ℝ) a C hl hu (ll.1.trans left) (uu.1.trans right)
  have B:=ceiling (price:ℝ) (Real.pi-u) (Real.pi-l) (Real.pi-a) C
    (by linarith only [hu]) (by linarith only [hl]) (uu.2.trans right) (ll.2.trans left)
  rw [show (Real.pi-l)-(Real.pi-u)=(u:ℝ)-l by ring] at B
  simpa only [top,Rat.cast_add,Rat.cast_max,Rat.cast_div,Rat.cast_natCast,Rat.cast_mul,
    Rat.cast_ofNat,Rat.cast_pow,Rat.cast_sub] using max_le A B

theorem angles {a : ℝ} {l u : ℚ} (a0 : 0≤a) (a1 : a≤Real.pi/2)
    (good : 0≤l) (hl : (l:ℝ)≤a) (hu : a≤(u:ℝ)) :
    (bottomSq l:ℝ)≤(Real.sin a)^2 ∧ (Real.sin a)^2≤(topSq u:ℝ):=by
  have l0 : (0:ℝ)≤l:=Rat.cast_nonneg.mpr good
  have pos:=Real.sin_nonneg_of_nonneg_of_le_pi a0 (by linarith only [a1,Real.pi_pos])
  have step:=Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [l0,Real.pi_pos] : -(Real.pi/2)≤(l:ℝ)) a1 hl
  constructor
  · simp only [bottomSq,Rat.cast_pow,Rat.cast_max,Rat.cast_zero]
    exact pow_le_pow_left₀ (le_max_left _ _) (max_le pos ((K9.Shell.Ears.NinePath.Ring.Sine.sound l).1.trans step)) 2
  · by_cases h : u≤1.570796
    · have up : (u:ℝ)≤1.570796:=by
        have hu' : (u:ℝ)≤((1.570796:ℚ):ℝ):=by exact_mod_cast h
        norm_num at hu' ⊢; linarith only [hu']
      have j:=Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [a0,Real.pi_pos] : -(Real.pi/2)≤a)
        (by linarith only [up,Real.pi_gt_d6] : (u:ℝ)≤Real.pi/2) hu
      simp only [topSq,ite_eq_left h,Rat.cast_pow,Rat.cast_min,Rat.cast_one]
      exact pow_le_pow_left₀ pos (le_min (Real.sin_le_one _) (j.trans (K9.Shell.Ears.NinePath.Ring.Sine.sound u).2)) 2
    · simp only [topSq,ite_eq_right h,Rat.cast_one]
      simpa only [one_pow] using pow_le_pow_left₀ pos (Real.sin_le_one a) 2

private theorem leaf (small large tariff : ℚ) (l u : ℚ) (h : large<bottomSq l ∨ topSq u<small ∨ top l u≤tariff)
    (d : ℝ) (d0 : 0≤d) (d1 : d≤1) (dL : (small:ℝ)≤d^2) (dH : d^2≤(large:ℝ))
    (l0 : 0≤l) (hl : (l:ℝ)≤Real.arcsin d) (hu : Real.arcsin d≤(u:ℝ)) :
    chordCapacity (price:ℝ) d≤(tariff:ℝ):=by
  let a:=Real.arcsin d
  have a0 : 0≤a:=Real.arcsin_nonneg.mpr d0
  have a1:=Real.arcsin_le_pi_div_two d
  have sa : Real.sin a=d:=Real.sin_arcsin (by linarith only [d0]) d1
  have sq:=angles a0 a1 l0 hl hu
  rw [sa] at sq
  rcases h with h|h|h
  · exact False.elim ((not_lt_of_ge (sq.1.trans dH)) (Rat.cast_lt.mpr h))
  · exact False.elim ((not_lt_of_ge (dL.trans sq.2)) (Rat.cast_lt.mpr h))
  · rw [endpoints d (price:ℝ) d0 d1]
    exact (inside hl hu).trans (Rat.cast_le.mpr h)

theorem sound (small large tariff : ℚ) (depth : Nat) (l u : ℚ) (ok : check small large tariff depth l u=true)
    (d : ℝ) (d0 : 0≤d) (d1 : d≤1) (dL : (small:ℝ)≤d^2) (dH : d^2≤(large:ℝ))
    (l0 : 0≤l) (hl : (l:ℝ)≤Real.arcsin d) (hu : Real.arcsin d≤(u:ℝ)) :
    chordCapacity (price:ℝ) d≤(tariff:ℝ):=by
  induction depth generalizing l u with
  | zero=>exact leaf small large tariff l u (of_decide_eq_true ok) d d0 d1 dL dH l0 hl hu
  | succ n ih=>
    simp only [check,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with h|⟨ha,hb⟩
    · exact leaf small large tariff l u h d d0 d1 dL dH l0 hl hu
    · let m:=(l+u)/2
      have fits : (l:ℝ)≤(u:ℝ):=hl.trans hu
      have lo : l≤u:=Rat.cast_le.mp fits
      have mid : 0≤m:=by dsimp only [m];linarith only [l0,lo]
      by_cases half : Real.arcsin d≤(m:ℝ)
      · exact ih l m ha l0 hl half
      · exact ih m u hb mid (le_of_lt (lt_of_not_ge half)) hu

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcPrice
