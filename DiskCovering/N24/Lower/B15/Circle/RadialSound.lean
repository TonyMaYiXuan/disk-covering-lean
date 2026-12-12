module

public import DiskCovering.N24.Lower.B15.Circle.RadialTangent

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.RadiusPrice
open Energy.Simplex.QuinticSimplex
open scoped BigOperators
noncomputable section

def quad (m : Trial) (v : Index) (r : Port → ℝ) : ℝ :=
  ∑ p, (weight m p:ℝ)*((r (pair p).1)^2+(r (pair p).2)^2-
    2*(co v p:ℝ)*r (pair p).1*r (pair p).2)

private theorem weight_nn (m : Trial) (p : Pair) : 0≤(weight m p:ℝ) := by
  have h : 0≤weight m p := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast h

theorem accepted (m : Trial) (v : Index) {z : V → Point} (F : RadialFrame (required m) z) :
    1+(margin m v:ℝ)/100000 ≤ quad m v F.r := by
  obtain ⟨s,hn,hs,hp⟩:=priced m v
  have h:=Tangent.accepted (weight m) (co v) (weight_nn m) F s hn hs hp
  push_cast at h
  exact h

theorem mean_lower (m : Trial) {z : V → Point} (F : RadialFrame (required m) z) :
    1+1/100000 ≤ ∑ p,(weight m p:ℝ)*sqDist (z (anchor (pair p).1)) (z (anchor (pair p).2)) := by
  let x:=F.x
  let gap := fun i j k l n : Port => (margin m (tuple i j k l n):ℝ)
  have hgap := DiskCovering.N24.Lower.B15.Circle.RaisedEnvelope.positive m x F.nonneg F.total
  rw [Radial.DirectPrice.expect_five] at hgap
  change 1 ≤ average5 x gap at hgap
  have base:=average5_mono x F.nonneg (fun i j k l n => (1:ℝ)+(1/100000)*gap i j k l n)
    (fun i j k l n=>quad m (tuple i j k l n) F.r)
    (fun i j k l n => by
      simpa only [gap,div_eq_mul_inv,one_mul,mul_comm] using accepted m (tuple i j k l n) F)
  rw [average5_add,average5_const _ F.total,average5_smul] at base
  refine (show (1:ℝ)+1/100000 ≤ average5 x (fun i j k l n=>quad m (tuple i j k l n) F.r)
    by linarith only [hgap,base]).trans ?_
  unfold quad
  rw [average5_sum]
  apply Finset.sum_le_sum; intro p _
  rw [average5_smul,F.metric]
  apply mul_le_mul_of_nonneg_left _ (weight_nn m p)
  let l:=F.r (pair p).1
  let r:=F.r (pair p).2
  let coeF := fun i j k b n : Port=>(chord p (count (tuple i j k b n) p):ℝ)/coeffScale
  have ar (i j k b n : Port) : l^2+r^2-2*(co (tuple i j k b n) p:ℝ)*l*r=
      (l-r)^2+(l*r)*coeF i j k b n := by
    dsimp [coeF,co]
    push_cast
    norm_num [coeffScale]; ring
  change average5 x (fun i j k b n=>l^2+r^2-2*(co (tuple i j k b n) p:ℝ)*l*r)≤_
  simp_rw [ar]
  rw [average5_add,average5_const _ F.total,average5_smul]
  have lo := chord_lower x F.nonneg F.total p
  have hn : 0≤l*r := mul_nonneg (by have := (F.bounds (pair p).1).1; dsimp [l]; linarith)
    (by have := (F.bounds (pair p).2).1; dsimp [r]; linarith)
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left lo hn)

end
end DiskCovering.N24.Lower.B15.Circle.RadiusPrice
