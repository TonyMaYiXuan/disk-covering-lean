module

public import DiskCovering.N30.Lower.Classification.ShortCaps
public import DiskCovering.Geometry.Wheel.WheelTriangleGeometry

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open DiskCovering.Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_sq sqNorm sqNorm_nonneg vadd vsub)

noncomputable section

/-- Signed area enclosed by the three rods and their endpoint chord. -/
def cutArea (a p s b : Point) : ℝ :=
  (cross a p+cross p s+cross s b-cross a b)/2

/-- Pair the difference of the outer rods with the sum of the central rod and chord.
The determinant controls either orientation and retains the physical chord length. -/
private theorem product_bound {a p s b : Point} {r : ℝ} (_hr : 0≤r)
    (hp : sqDist a p≤(2*r)^2) (hb : sqDist s b≤(2*r)^2) :
    let x:=length (vsub b a)
    let c:=length (vsub s p)
    16*cutArea a p s b^2≤(16*r^2-(x-c)^2)*(x+c)^2 := by
  let e:=vsub b a
  let v:=vsub s p
  let d:=vsub (vsub p a) (vsub b s)
  let t:=vadd e v
  let x:=length e
  let c:=length v
  change 16*cutArea a p s b^2≤(16*r^2-(x-c)^2)*(x+c)^2
  have cross_id : cross d t=4*cutArea a p s b := by
    dsimp [e,v,d,t,vadd,vsub,cross,cutArea]; ring
  have par : sqNorm d+sqNorm e+sqNorm v-2*dot e v=2*(sqDist a p+sqDist s b) := by
    dsimp [e,v,d,sqNorm,sqDist,vsub,dot]; ring
  have sum_id : sqNorm t=sqNorm e+sqNorm v+2*dot e v := by
    dsimp [t,vadd,sqNorm,dot]; ring
  have cs : dot e v≤x*c:=dot_le_length_mul e v
  have xx : x^2=sqNorm e:=length_sq e
  have cc : c^2=sqNorm v:=length_sq v
  have left : sqNorm d≤16*r^2-(x-c)^2:=by linarith only [par,xx,cc,cs,hp,hb]
  have right : sqNorm t≤(x+c)^2:=by linarith only [sum_id,xx,cc,cs]
  have det:=DiskCovering.Geometry.Wheel.WheelTriangleGeometry.cross_sq_add_dot_sq d t
  rw [cross_id] at det
  have both:=mul_le_mul left right (sqNorm_nonneg _) ((sqNorm_nonneg _).trans left)
  linarith only [det,sq_nonneg (dot d t),both]

/-- Sharp squared three-rod area envelope on the long-chord region,
and the global maximum for the same signed four-site chain. -/
theorem envelope {a p s b : Point} {r : ℝ} (hr : 0≤r)
    (hp : sqDist a p≤(2*r)^2) (hs : sqDist p s≤(2*r)^2) (hb : sqDist s b≤(2*r)^2) :
    let x:=length (vsub b a)
    let K:=cutArea a p s b
    (2*r≤x → 16*K^2≤(x+2*r)^3*(6*r-x)) ∧ K^2≤27*r^4 := by
  let x:=length (vsub b a)
  let c:=length (vsub s p)
  let K:=cutArea a p s b
  change (2*r≤x → 16*K^2≤(x+2*r)^3*(6*r-x)) ∧ K^2≤27*r^4
  have cn : 0≤c:=length_nonneg _
  have xn : 0≤x:=length_nonneg _
  have cs : c^2=sqDist p s:=by rw [show c^2=sqNorm (vsub s p) from length_sq _]; dsimp [sqNorm,vsub,sqDist]; ring
  have cm : c≤2*r:=by nlinarith only [cs,hs,cn,hr]
  have H : 16*K^2≤(16*r^2-(x-c)^2)*(x+c)^2:=product_bound hr hp hb
  have long (h : 2*r≤x) : 16*K^2≤(x+2*r)^3*(6*r-x) := by
    have le : (x-2*r)^2≤(x-c)^2:=pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith only [cm]) 2
    have right : (x+c)^2≤(x+2*r)^2:=pow_le_pow_left₀ (add_nonneg xn cn) (by linarith only [cm]) 2
    have nonneg : 0≤16*r^2-(x-c)^2 := by
      by_contra! bad
      have pos : 0<x+c:=by
        by_contra! h'
        have z : x=0:=by linarith only [xn,cn,h']
        have w : c=0:=by linarith only [xn,cn,h']
        rw [z,w] at bad
        nlinarith only [bad,sq_nonneg r]
      exact (not_lt_of_ge ((by positivity : 0≤16*K^2).trans H))
        (mul_neg_of_neg_of_pos bad (sq_pos_of_pos pos))
    calc
      _ ≤ _ := H
      _ ≤ (16*r^2-(x-2*r)^2)*(x+2*r)^2 :=
        mul_le_mul (by linarith only [le]) right (sq_nonneg _) (by linarith only [nonneg,le])
      _ = _ := by ring
  refine ⟨long,?_⟩
  by_cases h : 2*r≤x
  · have s : 0≤(x-4*r)^2*(x^2+8*r*x+24*r^2):=by positivity
    linarith only [long h,s]
  · have right : (x+c)^2≤(4*r)^2:=pow_le_pow_left₀ (add_nonneg xn cn) (by linarith only [cm,le_of_not_ge h]) 2
    have bnd:=mul_le_mul (show 16*r^2-(x-c)^2≤16*r^2 by linarith only [sq_nonneg (x-c)])
      right (sq_nonneg _) (show 0≤16*r^2 by positivity)
    nlinarith only [H,bnd,sq_nonneg (r^2)]

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
