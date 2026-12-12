module

public import DiskCovering.N29.Lower.B17.FivePrice
meta import DiskCovering.N29.Lower.B17.FivePrice

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Price
open Geometry.Basic (cross length length_sq sqDist_eq)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Domain SeventeenEleven.Domain K11.Classification.SeventeenEleven.Ear Geometry.Circle.HarmonicCapTree Exact.Interval
open scoped Classical

def debit : ℚ := 137/10
def grid (i : Fin 3) : Bounds := ![⟨DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.r0,37/10⟩,⟨37/10,77/20⟩,⟨77/20,far⟩] i
def lowerD (a b : Fin 3) (T : Bounds) := 2*(grid a).lo*(grid b).lo*(1-(trig true T).hi)
def room (a b : Fin 3) (T : Bounds) :=
  debit-SeventeenEleven.Ear.Compound.Price.rate*T.hi+(grid a).lo*(grid b).lo/2*max 0 (trig false T).lo+
    SeventeenEleven.Ear.Compound.Price.bond (grid a).hi+SeventeenEleven.Ear.Compound.Price.bond (grid b).hi
def test (a b : Fin 3) (T : Bounds) :=
  let d := lowerD a b T
  let h := room a b T
  decide (16<d ∨ 2≤h ∨ (0≤h ∧ 8≤d ∧ d*(16-d)≤16*h^2))
def run (a b : Fin 3) (T : Bounds) : ℕ→Bool
  | 0 => test a b T
  | k+1 => test a b T || (run a b (leftHalf T) k && run a b (rightHalf T) k)

/-- Each price branch covers every angular value, every pair of radii
in the two closed bins and every physical apex in the two-leg lens. -/
theorem six_rectangles : ∀ a b : Fin 3,b≤a → run a b ⟨0,DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.limit⟩ 12=true := by native_decide

noncomputable section
private theorem chooseBin {x : ℝ} (h : Contains ownerRange x) : ∃ i,Contains (grid i) x := by
  have lo := h.1;have hi := h.2
  by_cases f : x≤37/10
  · exact ⟨0,lo,by
      change x≤((37/10:ℚ):ℝ)
      simpa only [Rat.cast_div,Rat.cast_ofNat] using f⟩
  by_cases s : x≤77/20
  · refine ⟨1,?_,?_⟩ <;> norm_num [grid] <;> linarith
  · refine ⟨2,?_,hi⟩;norm_num [grid];linarith

private theorem bond_anti {a b : ℝ} (le : a≤b) : SeventeenEleven.Ear.Compound.Price.bond b≤SeventeenEleven.Ear.Compound.Price.bond a := by
  apply max_le_max_left
  linarith

private theorem enclose {a b : Fin 3} {T : Bounds} {g D h A B : ℝ}
    (ha : Contains (grid a) A) (hb : Contains (grid b) B) (ang : Contains T g)
    (pos : 0≤Real.sin g) (dist : 2*A*B*(1-Real.cos g)≤D) (area : 16*h^2≤D*(16-D))
    (k : ℕ) (ok : run a b T k=true) :
    (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*g-A*B/2*Real.sin g+h-
      SeventeenEleven.Ear.Compound.Price.bond A-SeventeenEleven.Ear.Compound.Price.bond B≤(debit:ℝ) := by
  have bottom (j : Fin 3) : (0:ℝ)≤((grid j).lo:ℝ) := by fin_cases j <;> norm_num [grid,DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.r0,B18.Classification.Eighteen.Chord.q]
  have mult := mul_le_mul ha.1 hb.1 (bottom b) ((bottom a).trans ha.1)
  have aPay := bond_anti ha.2
  have bPay := bond_anti hb.2
  have castBond (c : ℚ) : ((SeventeenEleven.Ear.Compound.Price.bond c:ℚ):ℝ)=SeventeenEleven.Ear.Compound.Price.bond (c:ℝ) := by simp [SeventeenEleven.Ear.Compound.Price.bond]
  have leaf {S : Bounds} (walk : Contains S g) (ck : test a b S=true) :
      (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*g-A*B/2*Real.sin g+h-SeventeenEleven.Ear.Compound.Price.bond A-SeventeenEleven.Ear.Compound.Price.bond B≤(debit:ℝ) := by
    have co := (trig_sound true walk).2
    have si := (trig_sound false walk).1
    change Real.cos g≤((trig true S).hi:ℝ) at co
    change ((trig false S).lo:ℝ)≤Real.sin g at si
    have cos := sub_nonneg.mpr (Real.cos_le_one g)
    have strong := mul_nonneg (sub_nonneg.mpr mult) cos
    have rg := mul_nonneg (mul_nonneg (bottom a) (bottom b)) (sub_nonneg.mpr co)
    have low : (lowerD a b S:ℝ)≤D := by unfold lowerD;push_cast;nlinarith only [dist,strong,rg]
    have d16 : D≤16 := by
      by_contra! high
      nlinarith only [area,sq_nonneg h,mul_neg_of_pos_of_neg
        (show 0<D by linarith only [high]) (show 16-D<0 by linarith only [high])]
    have bound : h≤(room a b S:ℝ) := by
      unfold test at ck
      dsimp only at ck
      rcases of_decide_eq_true ck with outside|flat|⟨hp,large,ct⟩
      · have out : (16:ℝ)<(lowerD a b S:ℝ) := by exact_mod_cast outside
        linarith only [out,low,d16]
      · have f : (2:ℝ)≤(room a b S:ℝ) := by exact_mod_cast flat
        exact (show h≤2 by nlinarith only [area,sq_nonneg (D-8),sq_nonneg (h-2)]).trans f
      · have p : (0:ℝ)≤(room a b S:ℝ) := by exact_mod_cast hp
        have z : (8:ℝ)≤(lowerD a b S:ℝ) := by exact_mod_cast large
        have c : (lowerD a b S:ℝ)*(16-(lowerD a b S:ℝ))≤16*(room a b S:ℝ)^2 := by exact_mod_cast ct
        have down := mul_nonneg (sub_nonneg.mpr low) (show 0≤D+(lowerD a b S:ℝ)-16 by linarith only [low,z])
        by_contra! beat
        nlinarith only [area,c,down,mul_pos (sub_pos.mpr beat) (show 0<h+(room a b S:ℝ) by linarith only [beat,p])]
    have march := mul_le_mul_of_nonneg_left walk.2 (show 0≤(SeventeenEleven.Ear.Compound.Price.rate:ℝ) by norm_num [SeventeenEleven.Ear.Compound.Price.rate])
    have sinLo := max_le pos si
    have wave := mul_le_mul mult sinLo (le_max_left 0 _) (mul_nonneg ((bottom a).trans ha.1) ((bottom b).trans hb.1))
    unfold room at bound
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_max,Rat.cast_zero,Rat.cast_ofNat,castBond] at bound
    linarith only [bound,march,wave,aPay,bPay]
  induction k generalizing T with
  | zero => exact leaf ang ok
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with stop|both
    · exact leaf ang stop
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
    rcases midpoint_cases ang with left|right
    · exact ih left l
    · exact ih right r

theorem physical {A B x : Point} {g : ℝ} (ga : Geometry.Basic.SignedAngle.value A B=g) (nn : 0≤g)
    (gu : g≤(DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.limit:ℝ)) (ha : Contains ownerRange (length A)) (hb : Contains ownerRange (length B))
    (u : sqDist x A≤4) (v : sqDist x B≤4) :
    (SeventeenEleven.Ear.Compound.Price.rate:ℝ)*g≤cross A B/2-orient x A B/2+SeventeenEleven.Ear.Compound.Price.bond (length A)+
      SeventeenEleven.Ear.Compound.Price.bond (length B)+(debit:ℝ) := by
  have lt : (DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.limit:ℝ)<2 := by norm_num [DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.limit]
  have sn : 0≤Real.sin g := Real.sin_nonneg_of_nonneg_of_le_pi nn (by linarith only [lt,gu,Real.pi_gt_three])
  have inside : Contains ⟨0,DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.limit⟩ g := ⟨by simpa using nn,gu⟩
  have di : 2*length A*length B*(1-Real.cos g)≤sqDist A B := by
    rw [sqDist_eq,←length_sq,←length_sq,Geometry.Basic.SignedAngle.gram_value,ga]
    nlinarith only [sq_nonneg (length A-length B)]
  obtain ⟨i,hi⟩ := chooseBin ha;obtain ⟨j,hj⟩ := chooseBin hb
  have height := DiskCovering.N29.Lower.B17.Classification.SeventeenFivePrice.leg_area u v
  rw [Geometry.Basic.SignedAngle.cross_value,ga]
  rcases le_total j i with l|r
  · have y := enclose hi hj inside sn di height 12 (six_rectangles i j l)
    linarith only [y]
  · have ds : 2*length B*length A*(1-Real.cos g)≤sqDist A B := by linarith only [di]
    have y := enclose hj hi inside sn ds height 12 (six_rectangles j i r)
    linarith only [y]
end
end DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Price
