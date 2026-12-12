module

public import DiskCovering.N30.Lower.B18.K10.Ears.ArcAtlas

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCap
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas

def cap (l r : ℚ) : Tree→ℚ
  | .terminal b => if r<b.lo ∨ b.hi<l then 0 else b.fee
  | .node b s t => if r<b.lo ∨ b.hi<l then 0 else
    if l≤b.lo ∧ b.hi≤r then b.fee else max (cap l r s) (cap l r t)

noncomputable section
private theorem selected {x y : ℝ} {t : Tree} (hit : Located x y t) (l r : ℚ)
    (lo : (l:ℝ)≤x) (hi : x≤(r:ℝ)) : y≤(cap l r t:ℝ):=by
  have ok {b : Bounds} (f : Fits b x y) : ¬(r<b.lo ∨ b.hi<l):=by
    rintro (a|b)
    · exact (not_lt_of_ge (f.low.trans hi)) (Rat.cast_lt.mpr a)
    · exact (not_lt_of_ge (lo.trans f.high)) (Rat.cast_lt.mpr b)
  induction hit with
  | terminal f=>simpa only [cap,ite_eq_right (ok f)] using f.charge
  | @left s t path ih=>
    have fit:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas.bounds (Located.left (t:=t) path)
    dsimp only [make] at fit ⊢
    change Fits (hull (top s) (top t)) x y at fit
    rw [cap,ite_eq_right (ok fit)]
    split
    · exact fit.charge
    · exact ih.trans (by rw [Rat.cast_max];exact le_max_left _ _)
  | @right s t path ih=>
    have fit:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcAtlas.bounds (Located.right (s:=s) path)
    dsimp only [make] at fit ⊢
    change Fits (hull (top s) (top t)) x y at fit
    rw [cap,ite_eq_right (ok fit)]
    split
    · exact fit.charge
    · exact ih.trans (by rw [Rat.cast_max];exact le_max_right _ _)

theorem sound {d : ℝ} (l r : ℚ) (h0 : 0≤d) (h1 : d≤1) (lo : (l:ℝ)≤d^2) (hi : d^2≤(r:ℝ)) :
    chordCapacity (9/20) d≤(cap l r bank:ℝ):=by
  have h : Real.arcsin d≤(1.571:ℝ):=by linarith only [Real.arcsin_le_pi_div_two d,Real.pi_lt_d6]
  have loc:=cover d h0 h1 13 0 1.571 (by decide) (by simpa using Real.arcsin_nonneg.mpr h0) (by exact_mod_cast h)
  simpa only [bank,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarArcPrice.price,Rat.cast_div,Rat.cast_ofNat] using selected loc l r lo hi
end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedCap
