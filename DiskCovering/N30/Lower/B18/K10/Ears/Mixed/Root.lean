module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Domain
meta import DiskCovering.N30.Lower.B18.K10.Ears.Box
meta import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Domain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRoot
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.NinePath K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius
noncomputable section

theorem partition {u : Fin 5→ℝ} {r : Box} (hit : Fits r u) (j : Fin 5) :
    Fits (side r j false) u ∨ Fits (side r j true) u:=by
  let m:=((r j).1+(r j).2)/2
  rcases le_total (u j) (m:ℝ) with small|big
  · left;intro i
    by_cases eq:i=j
    · subst i;simpa only [side,ite_true,Bool.false_eq_true,ite_false] using And.intro (hit j).1 small
    · simpa only [side,ite_eq_right eq] using hit i
  · right;intro i
    by_cases eq:i=j
    · subst i;simpa only [side,ite_true] using And.intro big (hit j).2
    · simpa only [side,ite_eq_right eq] using hit i

theorem sound {A B C S : Point} {z θ V e f : ℝ} (J : Actual A B C S z θ V e f)
    (depth : Nat) (r : Box) (fit : Fits r (here A B C e f)) (paid : check depth r=true) :
    (DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.tariff:ℝ)≤V-0.45*θ-7.85*(e+f)+potential 3 (length C):=by
  induction depth generalizing r with
  | zero=>exact step J r fit paid
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp paid with leaf|both
    · exact step J r fit leaf
    · rcases partition fit (axis r) with left|right
      · exact ih _ left (Bool.and_eq_true_iff.mp both).1
      · exact ih _ right (Bool.and_eq_true_iff.mp both).2

theorem coordinate_of_small {x : ℝ} (h0 : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤x) (h1 : x≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) (small : x≤3.714) :
    coordinate x≤(0.456:ℝ):=by
  have strict : (3.714:ℚ)<DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox.low 0.456:=by native_decide
  by_contra! large
  have end' : coordinate x≤((1.58:ℚ):ℝ):=by push_cast;linarith only [(DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.original h0 h1).2.1,Real.pi_lt_d6]
  have paid:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox.radius h0 h1 (by norm_num : 0≤(0.456:ℚ)) (by norm_num : (1.58:ℚ)≤2)
    (by exact_mod_cast large.le) end'
  have flag:(3.714:ℝ)<((DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarBox.low 0.456:ℚ):ℝ):=lt_of_eq_of_lt (by norm_num) ((Rat.cast_lt (K:=ℝ)).mpr strict)
  linarith only [small,paid.1,flag]

theorem original {A B C S : Point} {z θ V e f : ℝ} (J : Actual A B C S z θ V e f)
    (touch : length A≤3.714) (depth : Nat) (verified : check depth initial=true) :
    -4.06≤V-0.45*θ-7.85*(e+f)+potential 3 (length C):=by
  have rA:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.original J.radiusA.1 J.radiusA.2
  have rB:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.original J.radiusB.1 J.radiusB.2
  have rC:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.original J.radiusC.1 J.radiusC.2
  have a:=coordinate_of_small J.radiusA.1 J.radiusA.2 touch
  have b : coordinate (length B)≤1.58:=by linarith only [rB.2.1,Real.pi_lt_d6]
  have c : coordinate (length C)≤1.58:=by linarith only [rC.2.1,Real.pi_lt_d6]
  have hfit : Fits initial (here A B C e f):=by
    intro i;fin_cases i <;> dsimp only [initial,here]
    · exact ⟨(by norm_num [initial] : (↑(initial 0).1:ℝ)≤0).trans rA.1,a.trans (by norm_num [initial])⟩
    · exact ⟨(by norm_num [initial] : (↑(initial 1).1:ℝ)≤0).trans rB.1,b.trans (by norm_num [initial])⟩
    · exact ⟨(by norm_num [initial] : (↑(initial 2).1:ℝ)≤0).trans rC.1,c.trans (by norm_num [initial])⟩
    · exact ⟨(by norm_num [initial] : (↑(initial 3).1:ℝ)≤0).trans J.cut.1,J.cut.2.trans (by norm_num [initial])⟩
    · exact ⟨(by norm_num [initial] : (↑(initial 4).1:ℝ)≤0).trans J.ordinary.1,J.ordinary.2.trans (by norm_num [initial])⟩
  have hs:=sound J depth initial hfit verified
  norm_num [DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCell.tariff] at hs
  linarith only [hs]

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRoot
