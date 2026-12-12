module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.PairLimits

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarFaceGeometry DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

structure Fees where
  a : ℚ
  b : ℚ
  xEdge : ℚ
  yEdge : ℚ
  fee : ℚ

variable (P : Fees)

def leafAt (v : ℚ) (l h a b : ℚ) : Bool:=
  decide (3.141593<l+a ∨ (|mid l h|≤7 ∧ |mid a b|≤7 ∧ |mid (l+a) (h+b)|≤7 ∧
    2*hiSin l h*hiSin a b*hiSin (l+a) (h+b)+P.a*h+P.b*b-
      P.xEdge*(loSin l h)^2-P.yEdge*(loSin a b)^2-v*(loSin (l+a) (h+b))^2≤P.fee))

def treeAt (v : ℚ) : ℕ→Bool→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,_,l,h,a,b=>leafAt P v l h a b
  | n+1,s,l,h,a,b=>if leafAt P v l h a b then true else if s then
      treeAt v n false l (mid l h) a b && treeAt v n false (mid l h) h a b
    else treeAt v n true l h a (mid a b) && treeAt v n true l h (mid a b) b

abbrev tree:=treeAt P 0

theorem angle_bill_at (v : ℚ) (kv : 0≤v) (a0 : 0≤P.a) (b0 : 0≤P.b) (kx : 0≤P.xEdge) (ky : 0≤P.yEdge)
    (checked : treeAt P v 36 true 0 3.1416 0 3.1416=true) {x y : ℝ} (x0 : 0≤x) (y0 : 0≤y) (total : x+y≤Real.pi) :
    2*Real.sin x*Real.sin y*Real.sin (x+y)+(P.a:ℝ)*x+(P.b:ℝ)*y-
      (P.xEdge:ℝ)*(Real.sin x)^2-(P.yEdge:ℝ)*(Real.sin y)^2-(v:ℝ)*(Real.sin (x+y))^2≤(P.fee:ℝ):=by
  let goal:=2*Real.sin x*Real.sin y*Real.sin (x+y)+(P.a:ℝ)*x+(P.b:ℝ)*y-(P.xEdge:ℝ)*(Real.sin x)^2-(P.yEdge:ℝ)*(Real.sin y)^2-(v:ℝ)*(Real.sin (x+y))^2≤(P.fee:ℝ)
  have sx:=Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith only [total,y0])
  have sy:=Real.sin_nonneg_of_nonneg_of_le_pi y0 (by linarith only [total,x0])
  have st:=Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg x0 y0) total
  have accept (l h a b : ℚ) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ)) (yl : (a:ℝ)≤y) (yh : y≤(b:ℝ)) (ok : leafAt P v l h a b=true) : goal:=by
    dsimp only [leafAt] at ok
    rcases of_decide_eq_true ok with bad|⟨bx,by',bt,cost⟩
    · have e : (3.141593:ℝ)<(l:ℝ)+(a:ℝ):=by
        have hq : ((3.141593:ℚ):ℝ)<((l+a:ℚ):ℝ) := by exact_mod_cast bad
        norm_num at hq; linarith only [hq]
      linarith only [e,total,xl,yl,Real.pi_lt_d6]
    have X:=enclosure l h bx xl xh sx
    have Y:=enclosure a b by' yl yh sy
    have T:=enclosure (l+a) (h+b) bt (by push_cast;linarith only [xl,yl]) (by push_cast;linarith only [xh,yh]) st
    have det:=mul_le_mul (mul_le_mul X.2 Y.2 sy (sx.trans X.2)) T.2 st (mul_nonneg (sx.trans X.2) (sy.trans Y.2))
    have cost' : 2*(hiSin l h:ℝ)*(hiSin a b:ℝ)*(hiSin (l+a) (h+b):ℝ)+(P.a:ℝ)*(h:ℝ)+(P.b:ℝ)*(b:ℝ)-
      (P.xEdge:ℝ)*(loSin l h:ℝ)^2-(P.yEdge:ℝ)*(loSin a b:ℝ)^2-(v:ℝ)*(loSin (l+a) (h+b):ℝ)^2≤(P.fee:ℝ):=by exact_mod_cast cost
    have xx:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _ : 0≤loSin l h)) X.1 2
    have yy:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _ : 0≤loSin a b)) Y.1 2
    have zz:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _ : 0≤loSin (l+a) (h+b))) T.1 2
    linarith only [mul_le_mul_of_nonneg_left zz (Rat.cast_nonneg.mpr kv),mul_le_mul_of_nonneg_left xx (Rat.cast_nonneg.mpr kx),
      mul_le_mul_of_nonneg_left yy (Rat.cast_nonneg.mpr ky),det,cost',mul_le_mul_of_nonneg_left xh (Rat.cast_nonneg.mpr a0),
      mul_le_mul_of_nonneg_left yh (Rat.cast_nonneg.mpr b0)]
  have run (n : ℕ) (s : Bool) (l h a b : ℚ) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ))
      (yl : (a:ℝ)≤y) (yh : y≤(b:ℝ)) (ok : treeAt P v n s l h a b=true) : goal:=by
    induction n generalizing s l h a b with
    | zero=>exact accept _ _ _ _ xl xh yl yh ok
    | succ n ih=>
      by_cases yes : leafAt P v l h a b=true
      · exact accept _ _ _ _ xl xh yl yh yes
      cases s
      · simp only [treeAt,yes,ite_false,Bool.false_eq_true,Bool.and_eq_true] at ok
        rcases le_total y (mid a b:ℝ) with left|right
        · exact ih true _ _ _ _ xl xh yl left ok.1
        · exact ih true _ _ _ _ xl xh right yh ok.2
      · simp only [treeAt,yes,ite_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at ok
        rcases le_total x (mid l h:ℝ) with left|right
        · exact ih false _ _ _ _ xl left yl yh ok.1
        · exact ih false _ _ _ _ right xh yl yh ok.2
  apply run 36 true 0 3.1416 0 3.1416 _ _ _ _ checked
  · simpa using x0
  · norm_num;linarith only [total,y0,Real.pi_lt_d6]
  · simpa using y0
  · norm_num;linarith only [total,x0,Real.pi_lt_d6]

theorem angle_bill (a0 : 0≤P.a) (b0 : 0≤P.b) (kx : 0≤P.xEdge) (ky : 0≤P.yEdge)
    (checked : tree P 36 true 0 3.1416 0 3.1416=true) {x y : ℝ} (x0 : 0≤x) (y0 : 0≤y) (total : x+y≤Real.pi) :
    2*Real.sin x*Real.sin y*Real.sin (x+y)+(P.a:ℝ)*x+(P.b:ℝ)*y-
      (P.xEdge:ℝ)*(Real.sin x)^2-(P.yEdge:ℝ)*(Real.sin y)^2≤(P.fee:ℝ):=by
  simpa only [Rat.cast_zero,zero_mul,sub_zero] using angle_bill_at P 0 le_rfl a0 b0 kx ky checked x0 y0 total

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.SquaredAngles
