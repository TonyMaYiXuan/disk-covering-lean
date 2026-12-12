module

public import DiskCovering.N29.Lower.B17.MarkedBisectorPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.Bisector
open Geometry.Basic (cross dot sqDist_eq sqNorm sqNorm_nonneg vsub)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle Exact.Interval
def dotBand (w : Window) := mulBounds (mulBounds w.v w.y) (cosBand (subBounds w.β w.α))
def crossBand (w : Window) := square (mulBounds (mulBounds w.v w.y) (sinBand (subBounds w.β w.α)))
def spanBand (w : Window) := addBounds (square (subBounds w.v w.y))
  (scaleBounds (mulBounds (mulBounds w.v w.y) (subBounds (pointBounds 1) (cosBand (subBounds w.β w.α)))) 2)
def radialBand (w : Window) := square (subBounds (square w.v) (square w.y))
def centreSq : ℚ := (1+391/800)^2

def reject (u : Receipt) : Bool :=
  let w := u.box
  let j := crossBand w
  let a := dotBand w
  let l := max 0 (spanBand w).lo
  let h := min 4 (spanBand w).hi
  decide (|mid (subBounds w.β w.α)|≤7) &&
    (if u.role=0 then let g := (3609/800:ℚ)^2-1-a.hi
     decide (0<g ∧ (4-l)*j.hi<l*g^2)
     else if u.role=1 && u.oldMark && u.newMark then let g := 1+a.lo-centreSq
       decide (4*centreSq*h<(radialBand w).lo ∨ (h*(4-l)≤4*j.lo ∧ 0<g ∧ (4-l)*j.hi<l*g^2))
     else false)

private theorem intervals {w : Window} {p : Coordinates} (loc : encloses w p)
    (size : |mid (subBounds w.β w.α)|≤7) :
    let x := polar p.v p.α
    let y := polar p.y p.β
    Contains (dotBand w) (dot x y) ∧ Contains (crossBand w) ((cross x y)^2) ∧
    Contains (spanBand w) (sqDist x y) ∧ Contains (radialBand w) ((sqNorm x-sqNorm y)^2) := by
  obtain ⟨_,a,b,f,t⟩ := loc
  obtain ⟨sn,cs⟩ := bands_sound (subBounds_contains t f) size
  let x := polar p.v p.α;let y := polar p.y p.β
  have prod := mulBounds_contains a b
  have dotEq : dot x y=p.v*p.y*Real.cos (p.β-p.α) := Geometry.Wheel.PolarChordDistance.dot_polarPoint ..
  have crossEq : cross x y=p.v*p.y*Real.sin (p.β-p.α) := by dsimp [x,y,polar,cross];rw [Real.sin_sub];ring
  have nx : sqNorm x=p.v^2 := Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint ..
  have ny : sqNorm y=p.y^2 := Geometry.Wheel.PolarChordDistance.sqNorm_polarPoint ..
  change Contains _ (dot x y) ∧ Contains _ ((cross x y)^2) ∧ Contains _ (sqDist x y) ∧ Contains _ ((sqNorm x-sqNorm y)^2)
  rw [sqDist_eq,dotEq,crossEq,nx,ny]
  refine ⟨mulBounds_contains prod cs,square_sound (mulBounds_contains prod sn),?_,
     square_sound (subBounds_contains (square_sound a) (square_sound b))⟩
  have E := addBounds_contains (square_sound (subBounds_contains a b))
    (scaleBounds_contains (mulBounds_contains prod (subBounds_contains (pointBounds_contains 1) cs)) 2)
  change Contains (spanBand w) _
  have expression : p.v^2+p.y^2-2*(p.v*p.y*Real.cos (p.β-p.α)) =
      (p.v-p.y)^2+p.v*p.y*((1:ℝ)-Real.cos (p.β-p.α))*2 := by ring
  rw [expression]
  simpa only [spanBand,Rat.cast_one,Rat.cast_ofNat] using E

theorem forbid {u : Receipt} {p : Coordinates} (valid : reject u=true) (where_ : encloses u.box p)
    (scope : lenses p u.role u.oldMark u.newMark) (cart : cartesian p) : False := by
  let x := polar p.v p.α;let y := polar p.y p.β
  let d := sqDist x y
  let J := (cross x y)^2
  let lo := max 0 (spanBand u.box).lo
  let hi := min 4 (spanBand u.box).hi
  obtain ⟨angle,check⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨ab,jb,span,rad⟩ := intervals where_ (of_decide_eq_true angle)
  have dlo : (lo:ℝ)≤d := by rw [show (lo:ℝ)=max 0 ((spanBand u.box).lo:ℝ) by simp [lo]];exact max_le (sqNorm_nonneg (vsub x y)) span.1
  have dhi : d≤(hi:ℝ) := by rw [show (hi:ℝ)=min 4 ((spanBand u.box).hi:ℝ) by simp [hi]];exact le_min cart.2.2.1 span.2
  have l0 : 0≤(lo:ℝ) := by change 0≤((max _ _:ℚ):ℝ);push_cast;exact le_max_left _ _
  have d0 : 0≤d := l0.trans dlo
  have hh : d≤4 := cart.2.2.1
  have j0 : 0≤J := sq_nonneg _
  have radialBound : (4-d)*J≤(4-(lo:ℝ))*((crossBand u.box).hi:ℝ) := mul_le_mul
    (sub_le_sub_left dlo _) jb.2 j0 (by linarith only [dlo,hh])
  have repeated {g v : ℝ} (g0 : 0<g) (gv : g≤v) : (lo:ℝ)*g^2≤d*v^2 :=
    mul_le_mul dlo (pow_le_pow_left₀ g0.le gv 2) (sq_nonneg _) d0
  by_cases ordinary : u.role=0
  · simp only [ordinary,ite_true] at check
    obtain ⟨positive,price⟩ := of_decide_eq_true check
    obtain ⟨c,ray,cq⟩ := scope.1 ordinary
    let g := (3609/800:ℚ)^2-1-(dotBand u.box).hi
    have g0 : 0<(g:ℝ) := by exact_mod_cast positive
    have gv : (g:ℝ)≤sqNorm c-1-dot x y := by rw [cq];dsimp only [g];push_cast;linarith only [ab.2]
    have outer := (radial ray.1 ray.2).1 (g0.le.trans gv)
    have bound := (repeated g0 gv).trans (outer.trans radialBound)
    exact (not_lt_of_ge bound) (by exact_mod_cast price)
  · simp only [ordinary,ite_false] at check
    split at check
    next all =>
      have tags : u.role=1 ∧ u.oldMark=true ∧ u.newMark=true := by simpa [Bool.and_eq_true,and_assoc] using all
      obtain ⟨c,ray,cq⟩ := scope.2 tags.1 tags.2.1 tags.2.2
      have inCap : sqNorm c≤(centreSq:ℝ) := by simpa [centreSq] using cq
      obtain ⟨_,dist,edge,_⟩ := radial ray.1 ray.2
      rcases of_decide_eq_true check with few|⟨outside,positive,price⟩
      · have rhs := mul_le_mul (mul_le_mul_of_nonneg_left inCap (by norm_num : (0:ℝ)≤4)) dhi d0
          (by norm_num [centreSq] : (0:ℝ)≤4*(centreSq:ℝ))
        exact (not_lt_of_ge (rad.1.trans (dist.trans rhs))) (by exact_mod_cast few)
      · let g := 1+(dotBand u.box).lo-centreSq
        have g0 : 0<(g:ℝ) := by exact_mod_cast positive
        have gv : (g:ℝ)≤1+dot x y-sqNorm c := by dsimp only [g];push_cast;linarith only [inCap,ab.1]
        have cut : d*(4-d)≤4*J := by
          have A := mul_le_mul dhi (sub_le_sub_left dlo 4) (sub_nonneg.mpr hh) (d0.trans dhi)
          have B : (hi:ℝ)*(4-(lo:ℝ))≤4*((crossBand u.box).lo:ℝ) := by exact_mod_cast outside
          exact A.trans (B.trans (mul_le_mul_of_nonneg_left jb.1 (by norm_num)))
        have bound := (repeated g0 gv).trans ((edge cut (g0.le.trans gv)).trans radialBound)
        exact (not_lt_of_ge bound) (by exact_mod_cast price)
    next _ => contradiction
end DiskCovering.N29.Lower.B17.B17Unit22.MarkedLedger.Chart.Bisector
