module

public import DiskCovering.N24.Lower.Minimality.SevenAreaGrid
public import DiskCovering.N24.Lower.Minimality.OwnerCount
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N24.Lower.B13.AreaPrice
open DiskCovering.N24.Lower.Minimality (comparisonQ)
def price {K : Type*} [Field K] (x : K) : K :=
  (1031/50)*x-335921/50000

abbrev q : ℚ := 1/comparisonQ
def sinL (x : ℚ) := max 0 (Exact.Interval.RationalTrig.sinRadianBounds x).1
def cosL (x : ℚ) := max 0 (Exact.Interval.RationalTrig.cosRadianBounds x).1
def rad (l : ℚ) := 1-(q*sinL (l/2))^2
def cap (l : ℚ) := Minimality.SevenAreaGrid.offer (rad l)
def zL (l h : ℚ) := q*cosL (h/2)-cap l

def leaf (l h : ℚ) : Bool := decide (0≤l ∧ l≤h ∧ h≤1/2 ∧ (price h≤0 ∨ rad l<0 ∨
  (0≤cap l ∧ rad l≤(cap l)^2 ∧ 0≤zL l h ∧ price h≤(zL l h)^2*sinL l/2)))

def tree : ℕ → ℚ → ℚ → Bool
  | 0,l,h => leaf l h
  | k+1,l,h => leaf l h || (tree k l ((l+h)/2) && tree k ((l+h)/2) h)

private theorem sin_lower {l : ℚ} {x : ℝ} (h0 : 0≤l) (hl : (l:ℝ)≤x) (hh : x≤1/2) :
    0≤(sinL l : ℝ) ∧ (sinL l : ℝ)≤Real.sin x := by
  have hl0 : (0:ℝ)≤(l:ℝ) := by exact_mod_cast h0
  have lh : |l|≤7 := by rw [abs_of_nonneg h0]; exact_mod_cast (show (l:ℝ)≤7 by linarith)
  have hs := (Exact.Interval.RationalTrig.sinRadian_enclosed l lh).1
  have hm := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤(l:ℝ))
    (by linarith [Real.pi_gt_three] : x≤Real.pi/2) hl
  have hn := Real.sin_nonneg_of_nonneg_of_le_pi (hl0.trans hl) (show x≤Real.pi by linarith [Real.pi_gt_three])
  unfold sinL; push_cast
  exact ⟨le_max_left _ _,max_le hn (hs.trans hm)⟩

private theorem cos_lower {h : ℚ} {x : ℝ} (hx : 0≤x) (hl : x≤(h:ℝ)) (hh : h≤1/2) :
    (cosL h : ℝ)≤Real.cos x := by
  have hh' : (h:ℝ)≤1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh
  have h0 : 0≤h := by exact_mod_cast hx.trans hl
  have lh : |h|≤7 := by rw [abs_of_nonneg h0]; linarith only [hh]
  have hs := (Exact.Interval.RationalTrig.cosRadian_enclosed h lh).1
  have hm := Real.cos_le_cos_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three] : (h:ℝ)≤Real.pi) hl
  have hn := Real.cos_nonneg_of_mem_Icc (show x∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by
    constructor <;> linarith [Real.pi_gt_three])
  unfold cosL; push_cast
  exact max_le hn (hs.trans hm)

/-- Linear support in the actual signed gap. The witness is the unit switch
in the same two endpoint disks, with both center radii normalized together. -/
private theorem leaf_sound {l h : ℚ} (ok : leaf l h=true) {x z : ℝ}
    (hx : (l:ℝ)≤x ∧ x≤(h:ℝ)) (hz : 0≤z)
    (hr : 0≤1-((q:ℝ)*Real.sin (x/2))^2)
    (hv : (q:ℝ)*Real.cos (x/2)-Real.sqrt (1-((q:ℝ)*Real.sin (x/2))^2)≤z) :
    price x ≤ z^2*Real.sin x/2 := by
  obtain ⟨l0,lh,hh,ok⟩ := of_decide_eq_true ok
  have hh' : (h:ℝ)≤1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hh
  have hx0 := (show (0:ℝ)≤(l:ℝ) by exact_mod_cast l0).trans hx.1
  have hs := sin_lower l0 hx.1 (hx.2.trans hh')
  have hsh := sin_lower (l:=l/2) (x:=x/2) (by linarith only [l0])
    (by push_cast; linarith only [hx.1]) (by linarith only [hx.2,hh'])
  have hch := cos_lower (h:=h/2) (x:=x/2) (by linarith only [hx0])
    (by push_cast; linarith only [hx.2]) (by linarith only [hh])
  have qp : 0≤(q:ℝ) := by norm_num [q,comparisonQ]
  have hn := mul_nonneg qp hsh.1
  have hup := mul_le_mul_of_nonneg_left hsh.2 qp
  have hsq := (sq_le_sq₀ hn (hn.trans hup)).mpr hup
  have hrad : 1-((q:ℝ)*Real.sin (x/2))^2≤(rad l:ℝ) := by
    unfold rad
    push_cast
    simpa only [q, Rat.cast_div, Rat.cast_one] using sub_le_sub_left hsq (1 : ℝ)
  have pmax : price x≤((price h:ℚ):ℝ) := by unfold price; push_cast; linarith only [hx.2]
  rcases ok with hzero|hempty|⟨hcap,hcap2,hz0,harea⟩
  · exact (pmax.trans (show ((price h:ℚ):ℝ)≤0 by exact_mod_cast hzero)).trans
      (div_nonneg (mul_nonneg (sq_nonneg z) (hs.1.trans hs.2)) (by norm_num))
  · have : (rad l:ℝ)<0 := by exact_mod_cast hempty
    linarith only [this,hr,hrad]
  have cap0 : 0≤(cap l:ℝ) := by exact_mod_cast hcap
  have cap2 : (rad l:ℝ)≤(cap l:ℝ)^2 := by exact_mod_cast hcap2
  have hr' := (sq_le_sq₀ (Real.sqrt_nonneg _) cap0).mp (show
      (Real.sqrt (1-((q:ℝ)*Real.sin (x/2))^2))^2≤(cap l:ℝ)^2 by
        rw [Real.sq_sqrt hr]; exact hrad.trans cap2)
  have lo : (zL l h:ℝ)≤z := by
    unfold zL
    push_cast
    simpa only [q, Rat.cast_div, Rat.cast_one] using
      (sub_le_sub (mul_le_mul_of_nonneg_left hch qp) hr').trans hv
  have lo0 : 0≤(zL l h:ℝ) := by exact_mod_cast hz0
  have ha : ((price h:ℚ):ℝ)≤(zL l h:ℝ)^2*(sinL l:ℝ)/2 := by exact_mod_cast harea
  exact (pmax.trans ha).trans (div_le_div_of_nonneg_right
    (mul_le_mul ((sq_le_sq₀ lo0 hz).mpr lo) hs.2 hs.1 (sq_nonneg z)) (by norm_num))

theorem tree_sound {k : ℕ} {l h : ℚ} (ok : tree k l h=true) {x z : ℝ}
    (hx : (l:ℝ)≤x ∧ x≤(h:ℝ)) (hz : 0≤z)
    (hr : 0≤1-((q:ℝ)*Real.sin (x/2))^2)
    (hv : (q:ℝ)*Real.cos (x/2)-Real.sqrt (1-((q:ℝ)*Real.sin (x/2))^2)≤z) :
    price x≤z^2*Real.sin x/2 := by
  induction k generalizing l h with
  | zero => exact leaf_sound ok hx hz hr hv
  | succ k ih =>
    simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at ok
    rcases ok with direct|⟨left,right⟩
    · exact leaf_sound direct hx hz hr hv
    · by_cases half : x≤(((l+h)/2:ℚ):ℝ)
      · exact ih left ⟨hx.1,half⟩
      · exact ih right ⟨le_of_not_ge half,hx.2⟩

end DiskCovering.N24.Lower.B13.AreaPrice
