module

public import DiskCovering.N28.Lower.B15.ShortCaps
public import DiskCovering.N28.Lower.B15.CapSecant
public import DiskCovering.N28.Lower.Minimality.ChainPrice
meta import DiskCovering.N28.Lower.B15.ShortCaps
meta import DiskCovering.N28.Lower.B15.CapSecant

@[expose] public section

namespace DiskCovering.N28.Lower.B15.CapPrices
open Geometry.Basic (length)
open Minimality.TwoSideCapacity Minimality.FiveStar
open Minimality.ThreeChain (capAngle twoPi cosHalf Aplus quarter quarter_upper)
open Minimality.OwnerEdgeTax

abbrev Row := Fin 8
def m (r : Row) : Nat := ![1,2,3,1,2,3,4,5] r
def k (r : Row) : Nat := if r.val<3 then 2 else 3
def outsideCount (r : Row) : Nat := ![34,33,34,31,30,29,28,27] r
def rates (i : Fin 6) : ℚ × ℚ :=
  ![(139286/10000,267285/100000),(143735/10000,2858/1000),(25/2,26115/12500),
    (98943/10000,108662/100000),(11,14991/10000),(1667/100,959/250)] i
def t (i : Fin 6) := (rates i).1
def c (i : Fin 6) := (rates i).2
def slope (r : Row) (j : Fin 20) : ℚ :=
  if r.val<3 then let h := (20-(j.val:ℚ))/20; (1-h^2)/(8*h)
  else Minimality.ThreeChain.b (Fin.ofNat 11 j.val)
def ordinate (r : Row) (j : Fin 20) : ℚ :=
  if r.val<3 then 2/((20-(j.val:ℚ))/20) else 3/Minimality.ThreeChain.u (Fin.ofNat 11 j.val)
def minimum (r : Row) (l : ℚ) := Minimality.ThreeFan.M^2+(129/10)*(max 0 (l-((m r:ℚ)-1)*capAngle))^2
def coverPrice (r : Row) (i : Fin 6) (h : ℚ) := t i*(twoPi-h)-(15-(m r:ℚ))*c i
def cutPrice (r : Row) (j : Fin 20) (l h : ℚ) :=
  minimum r l*(Minimality.ThreeFan.L (l/2)*cosHalf h+4*slope r j*(Minimality.ThreeFan.L (l/2))^2)-ordinate r j

def leaf (r : Row) (l h : ℚ) := decide (
  (m r:ℚ)*capAngle<l ∨ (15-(m r:ℚ))*capAngle<twoPi-h ∨
  (0≤Minimality.ThreeFan.L (l/2) ∧ 4*(k r:ℚ)^2<4*minimum r l*(Minimality.ThreeFan.L (l/2))^2) ∨
  (0≤Minimality.ThreeFan.L (l/2) ∧ 0≤cosHalf h ∧ ∃ i : Fin 6, ∃ j : Fin 20,
    (outsideCount r:ℚ)*Aplus<coverPrice r i h+cutPrice r j l h))

def scan (r : Row) : Nat → ℚ → ℚ → Bool
  | 0,l,h => leaf r l h
  | n+1,l,h => leaf r l h || (scan r n l ((l+h)/2) && scan r n ((l+h)/2) h)

private theorem verified : ∀ r,scan r 13 0 (57/25)=true := by native_decide
private theorem slopes : ∀ r j, 0≤slope r j := by native_decide

noncomputable section
structure Actual (r : Row) where
  gap : ℝ
  prod : ℝ
  chord : ℝ
  quad : ℝ
  rest : ℝ
  nonneg : 0≤gap
  short : gap≤57/25
  first : gap≤(m r:ℝ)*(capAngle:ℝ)
  last : 2*Real.pi-gap≤(15-(m r:ℝ))*(capAngle:ℝ)
  diameter : chord≤4*(k r:ℝ)^2
  length : (Minimality.ThreeFan.M:ℝ)^2+129/10*(max 0 (gap-((m r:ℝ)-1)*(capAngle:ℝ)))^2≤prod
  chordLower : 4*prod*Real.sin (gap/2)^2≤chord
  quadUpper (j : Fin 20) : quad≤(ordinate r j:ℝ)-(slope r j:ℝ)*chord
  outside (i : Fin 6) : (t i:ℝ)*(2*Real.pi-gap)-(15-(m r:ℝ))*(c i:ℝ)≤rest

private theorem actual_leaf {r : Row} (D : Actual r) {l h : ℚ} (l0 : 0≤(l:ℝ)) (hh : (h:ℝ)≤57/25)
    (lo : (l:ℝ)≤D.gap) (hi : D.gap≤(h:ℝ)) (checked : leaf r l h=true) :
    (outsideCount r:ℝ)*A < D.rest+D.prod*Real.sin D.gap/2-D.quad := by
  have pi0 : (twoPi:ℝ)≤2*Real.pi := by norm_num [twoPi]; linarith only [Real.pi_gt_d6]
  have p : (minimum r l:ℝ)≤D.prod := by
    apply le_trans _ D.length
    have castMax (x : ℚ) : ((max 0 x : ℚ):ℝ)=max 0 (x:ℝ) := by
      rcases le_total 0 x with h|h
      · simp only [max_eq_right h,max_eq_right (show (0:ℝ)≤x by exact_mod_cast h)]
      · simp only [max_eq_left h,Rat.cast_zero,max_eq_left (show (x:ℝ)≤0 by exact_mod_cast h)]
    simp only [minimum,castMax,Rat.cast_add,Rat.cast_pow,Rat.cast_mul,
      Rat.cast_sub,Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,add_le_add_iff_left]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left ..)
      (max_le_max_left _ (sub_le_sub_right lo _)) 2) (by norm_num)
  have p0 : 0≤(minimum r l:ℝ) := by dsimp [minimum]; push_cast; positivity
  have lower : (Minimality.ThreeFan.L (l/2):ℝ)≤Real.sin (D.gap/2) :=
    Minimality.ThreeFan.sine_at (by push_cast; linarith) (by push_cast; linarith) (by linarith only [D.short])
  unfold leaf at checked
  have paid := of_decide_eq_true checked
  change _ ∨ _ ∨ _ ∨ _ at paid
  rcases paid with tooLong|tooShort|⟨positive,span⟩|⟨positive,cospos,i,j,ok⟩
  · have nq : (m r:ℝ)*(capAngle:ℝ)<l := by exact_mod_cast tooLong
    exact (not_lt_of_ge (lo.trans D.first) nq).elim
  · have nq : (15-(m r:ℝ))*(capAngle:ℝ)<(twoPi:ℝ)-h := by exact_mod_cast tooShort
    exfalso; linarith only [nq,pi0,hi,D.last]
  · have nonneg : (0:ℝ)≤(Minimality.ThreeFan.L (l/2):ℝ) := by exact_mod_cast positive
    have lhs := mul_le_mul p (pow_le_pow_left₀ nonneg lower 2) (sq_nonneg _) (p0.trans p)
    have nq : 4*(k r:ℝ)^2<4*(minimum r l:ℝ)*(Minimality.ThreeFan.L (l/2):ℝ)^2 := by exact_mod_cast span
    exfalso; nlinarith only [nq,lhs,D.chordLower,D.diameter]
  · have nonneg : (0:ℝ)≤(Minimality.ThreeFan.L (l/2):ℝ) := by exact_mod_cast positive
    have cs0 : (0:ℝ)≤(cosHalf h:ℝ) := by exact_mod_cast cospos
    have hg0 : 0≤(h:ℝ) := D.nonneg.trans hi
    have ug : Real.sin (D.gap/4)≤(quarter h:ℝ) := by
      apply le_trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [D.nonneg,Real.pi_pos])
        (by linarith [Real.pi_gt_three,hh]) (show D.gap/4≤(h:ℝ)/4 by linarith only [hi]))
      simpa [quarter] using quarter_upper hg0 hh
    have sg0 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤D.gap/4 by linarith [D.nonneg])
      (by linarith [D.short,Real.pi_gt_three])
    have ch := Real.cos_two_mul (D.gap/4)
    rw [show 2*(D.gap/4)=D.gap/2 by ring] at ch
    have cLow : (cosHalf h:ℝ)≤Real.cos (D.gap/2) := by
      simp only [cosHalf,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one,Rat.cast_pow]
      nlinarith only [ch,Real.sin_sq_add_cos_sq (D.gap/4),pow_le_pow_left₀ sg0 ug 2]
    have both := mul_le_mul lower cLow cs0 (nonneg.trans lower)
    have sn := Real.sin_two_mul (D.gap/2)
    rw [show 2*(D.gap/2)=D.gap by ring] at sn
    have ss : (Minimality.ThreeFan.L (l/2):ℝ)*(cosHalf h:ℝ)≤Real.sin D.gap/2 := by linarith only [both,sn]
    have area := mul_le_mul p ss (mul_nonneg nonneg cs0) (p0.trans p)
    have lens := mul_le_mul p (pow_le_pow_left₀ nonneg lower 2) (sq_nonneg _) (p0.trans p)
    have lens' : 4*(minimum r l:ℝ)*(Minimality.ThreeFan.L (l/2):ℝ)^2≤D.chord := by nlinarith only [lens,D.chordLower]
    have price := mul_le_mul_of_nonneg_left lens' (show 0≤(slope r j:ℝ) by exact_mod_cast slopes r j)
    have dt := mul_le_mul_of_nonneg_left (show (twoPi:ℝ)-h≤2*Real.pi-D.gap by linarith only [pi0,hi])
      (by fin_cases i <;> norm_num [t,rates] : 0≤(t i:ℝ))
    have cmp : ((outsideCount r:ℚ)*Aplus:ℚ) < coverPrice r i h+cutPrice r j l h := ok
    have H : ((outsideCount r:ℝ)*(Aplus:ℝ))<(t i:ℝ)*((twoPi:ℝ)-h)-(15-(m r:ℝ))*(c i:ℝ)+
        ((minimum r l:ℝ)*((Minimality.ThreeFan.L (l/2):ℝ)*(cosHalf h:ℝ)+4*(slope r j:ℝ)*(Minimality.ThreeFan.L (l/2):ℝ)^2)-(ordinate r j:ℝ)) := by
      unfold coverPrice cutPrice at cmp
      exact_mod_cast cmp
    have ap : A≤(Aplus:ℝ) := by
      have h := (Real.sqrt_le_left (by norm_num : (0:ℝ)≤17320509/10000000)).mpr
        (by norm_num : (3:ℝ)≤(17320509/10000000)^2)
      norm_num [A,Aplus]; linarith only [h]
    have top := mul_le_mul_of_nonneg_left ap (show 0≤(outsideCount r:ℝ) by positivity)
    nlinarith only [H,top,area,price,dt,D.quadUpper j,D.outside i]

theorem excluded {r : Row} (D : Actual r) :
    (outsideCount r:ℝ)*A < D.rest+D.prod*Real.sin D.gap/2-D.quad := by
  have aux (n : Nat) (l h : ℚ) (l0 : 0≤(l:ℝ)) (hh : (h:ℝ)≤57/25)
      (lo : (l:ℝ)≤D.gap) (hi : D.gap≤(h:ℝ)) (ok : scan r n l h=true) :
      (outsideCount r:ℝ)*A < D.rest+D.prod*Real.sin D.gap/2-D.quad := by
    induction n generalizing l h with
    | zero => exact actual_leaf D l0 hh lo hi ok
    | succ n ih =>
      rcases Bool.or_eq_true_iff.mp ok with ok|both
      · exact actual_leaf D l0 hh lo hi ok
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp both
        have mid := le_total D.gap (((l+h)/2:ℚ):ℝ)
        rcases mid with hm|hm
        · exact ih _ _ l0 (by push_cast; linarith only [lo,hi,hh]) lo hm left
        · exact ih _ _ (by push_cast; linarith only [l0,lo,hi]) hh hm hi right
  exact aux 13 0 (57/25) (by norm_num) (by norm_num) (by simpa using D.nonneg)
    (by simpa using D.short) (verified r)

end
end DiskCovering.N28.Lower.B15.CapPrices
