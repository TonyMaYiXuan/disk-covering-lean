module

public import DiskCovering.N29.Lower.B17.K10.Twin.Physical

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (ratio)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (ordered)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (limit)
open Geometry.Basic (dot length length_nonneg length_sq sqNorm vsub)

open K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
noncomputable section
theorem ratio_base {X Y : Point} (ordered : length X≤length Y) (near : length X<43/50)
    (chord : 9/10<length (vsub Y X)) : Ray.base.contains (ratio X (vsub Y X)):=by
  let e:=vsub Y X
  let z:=ratio X e
  have en : 0<sqNorm e:=by rw [←length_sq];exact sq_pos_of_pos (lt_trans (by norm_num) chord)
  have ⟨re,_,norm⟩:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.moments (X:=X) en
  change dot X e=z.1*sqNorm e at re
  change sqNorm X=(z.1^2+z.2^2)*sqNorm e at norm
  have rad : sqNorm X≤sqNorm Y:=by
    simpa only [length_sq] using (sq_le_sq₀ (length_nonneg _) (length_nonneg _)).mpr ordered
  have diff : sqNorm Y-sqNorm X=sqNorm e+2*dot X e:=by dsimp [e,vsub,sqNorm,dot];ring
  rw [re] at diff
  have lo : -(1/2)≤z.1:=by
    by_contra! small
    have m:=mul_neg_of_neg_of_pos (show 1+2*z.1<0 by linarith only [small]) en
    nlinarith only [rad,diff,m]
  have cheap : sqNorm X<(43/50:ℝ)^2:=by
    rw [←length_sq];exact (sq_lt_sq₀ (length_nonneg _) (by norm_num)).mpr near
  have cost : (9/10:ℝ)^2<sqNorm e:=by
    rw [←length_sq];exact (sq_lt_sq₀ (by norm_num) (length_nonneg _)).mpr chord
  have limit : z.1^2+z.2^2≤(24/25:ℝ)^2:=by
    by_contra! above
    have many:=mul_lt_mul_of_pos_right above en
    have fine:=mul_lt_mul_of_pos_left cost (by norm_num : 0<(24/25:ℝ)^2)
    nlinarith only [cheap,norm,many,fine]
  have a : z.1^2≤(24/25:ℝ)^2:=by nlinarith only [limit,sq_nonneg z.2]
  have b : z.2^2≤(24/25:ℝ)^2:=by nlinarith only [limit,sq_nonneg z.1]
  have h1:=abs_le.mp ((sq_le_sq₀ (abs_nonneg z.1) (by norm_num : (0:ℝ)≤24/25)).mp (by simpa only [sq_abs] using a))
  have h2:=abs_le.mp ((sq_le_sq₀ (abs_nonneg z.2) (by norm_num : (0:ℝ)≤24/25)).mp (by simpa only [sq_abs] using b))
  norm_num only [Ray.base,Ray.Box.contains,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.InRectangle,Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat]
  exact ⟨lo,h1.2,h2.1,h2.2⟩

theorem split_covers {z : Ray.Box} {v : Point} (inside : z.contains v) :
    (Ray.split z false).contains v ∨ (Ray.split z true).contains v:=by
  obtain ⟨a,b,c,d⟩:=inside
  by_cases side:z.d-z.c≤z.b-z.a
  · by_cases low:v.1≤(((z.a+z.b)/2:ℚ):ℝ)
    · exact Or.inl (by simpa [Ray.split,side,Ray.Box.contains,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.InRectangle] using And.intro a (And.intro low (And.intro c d)))
    · exact Or.inr (by simpa [Ray.split,side,Ray.Box.contains,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.InRectangle] using And.intro (le_of_not_ge low) (And.intro b (And.intro c d)))
  · by_cases low:v.2≤(((z.c+z.d)/2:ℚ):ℝ)
    · exact Or.inl (by simpa [Ray.split,side,Ray.Box.contains,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.InRectangle] using And.intro a (And.intro b (And.intro c low)))
    · exact Or.inr (by simpa [Ray.split,side,Ray.Box.contains,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Ratio.InRectangle] using And.intro a (And.intro b (And.intro (le_of_not_ge low) d)))
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource
