module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Cell

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedPrice
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius

def price (l h : ℚ) (i : Fin 79) :=
  let L:=max l (i.val/50);let H:=min h ((i.val+1)/50)
  if H<L then 1 else min (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 i.val L) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 i.val H)
def lower (l h : ℚ) :=
  (Finset.univ.image (price l h)).min' (Finset.univ_nonempty.image _)

noncomputable section
theorem physical {x : ℝ} (lo : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤x) (hi : x≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) (l h : ℚ)
    (xl:(l:ℝ)≤coordinate x) (xh:coordinate x≤(h:ℝ)) : (lower l h:ℝ)≤potential 3 x:=by
  let z:=coordinate x
  let n:=⌊50*z⌋₊
  have loc:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.original lo hi
  have z0 : 0≤z:=loc.1
  have a : (n:ℝ)≤50*z:=Nat.floor_le (by linarith only [z0])
  have b : 50*z<(n:ℝ)+1:=Nat.lt_floor_add_one _
  have n79:n<79:=by
    have x1:z≤Real.pi/2:=loc.2.1
    have lim:(n:ℝ)<79:=by linarith only [a,x1,Real.pi_lt_d6]
    exact_mod_cast lim
  let i : Fin 79:=⟨n,n79⟩
  let L:=max l ((n:ℚ)/50)
  let H:=min h (((n:ℚ)+1)/50)
  have left:(L:ℝ)≤z:=by dsimp only [L];push_cast;exact max_le xl (by linarith only [a])
  have right:z≤(H:ℝ):=by dsimp only [H];push_cast;exact le_min xh (by linarith only [b])
  have order:¬H<L:=not_lt_of_ge (Rat.cast_le.mp (left.trans right))
  have cheapest:=Finset.min'_le _ _ (Finset.mem_image_of_mem (price l h) (Finset.mem_univ i))
  have piece:=blade (j:=3) (i:=n) left right
  apply le_trans (Rat.cast_le.mpr cheapest)
  change ((if H<L then 1 else min (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 n L) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.blend 3 n H):ℚ):ℝ)≤_
  rw [ite_eq_right order,Rat.cast_min]
  exact piece.1

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedPrice
