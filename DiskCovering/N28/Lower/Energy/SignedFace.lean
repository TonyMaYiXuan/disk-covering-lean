module

public import DiskCovering.N28.Lower.Energy.Forms

@[expose] public section

namespace DiskCovering.N28.Lower.Energy.Area.SignedFace

/-- Eliminate a single *common* witness with possibly signed leg prices.
Each of the three pair prices is independently rounded toward minus infinity.
The common squared length, rather than a separate upper bound on each signed
leg, pays exactly their nonnegative total. -/
theorem upper (a b c p : Point) (x y z : Int) (scale : Nat) (u : ℝ)
    (ht : 0 ≤ x+y+z) (hab : sqDist p a = sqDist p b) (hac : sqDist p a = sqDist p c)
    (hu : sqDist p a ≤ u) :
    (((4*(scale:Int)*x*y)/(x+y+z) : Int) : ℝ)*sqDist a b +
    (((4*(scale:Int)*y*z)/(x+y+z) : Int) : ℝ)*sqDist b c +
    (((4*(scale:Int)*x*z)/(x+y+z) : Int) : ℝ)*sqDist a c ≤
    4*(scale:ℝ)*((x+y+z : Int) : ℝ)*u := by
  rcases eq_or_lt_of_le ht with h0 | hp
  · simp [← h0]
  let t := x+y+z
  have htR : 0 < (t:ℝ) := by exact_mod_cast hp
  have bound (m : Int) (d : ℝ) (hd : 0 ≤ d) :
      ((m/t : Int) : ℝ)*d*(t:ℝ) ≤ (m:ℝ)*d := by
    have hI := Int.ediv_mul_le m (show t ≠ 0 from ne_of_gt hp)
    have hR : ((m/t : Int):ℝ)*(t:ℝ) ≤ (m:ℝ) := by exact_mod_cast hI
    calc _ = (((m/t : Int):ℝ)*(t:ℝ))*d := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hR hd
  have varid :
      (t:ℝ)*((x:ℝ)*sqDist p a+(y:ℝ)*sqDist p b+(z:ℝ)*sqDist p c) -
      ((x:ℝ)*(y:ℝ)*sqDist a b+(y:ℝ)*(z:ℝ)*sqDist b c+(x:ℝ)*(z:ℝ)*sqDist a c) =
      ((x:ℝ)*(a.1-p.1)+(y:ℝ)*(b.1-p.1)+(z:ℝ)*(c.1-p.1))^2+
      ((x:ℝ)*(a.2-p.2)+(y:ℝ)*(b.2-p.2)+(z:ℝ)*(c.2-p.2))^2 := by
    dsimp [t,sqDist]
    push_cast
    ring
  have hvar : (x:ℝ)*(y:ℝ)*sqDist a b+(y:ℝ)*(z:ℝ)*sqDist b c+(x:ℝ)*(z:ℝ)*sqDist a c ≤
      (t:ℝ)*((x:ℝ)*sqDist p a+(y:ℝ)*sqDist p b+(z:ℝ)*sqDist p c) := by
    apply sub_nonneg.mp
    rw [varid]
    positivity
  have sumE : (x:ℝ)*sqDist p a+(y:ℝ)*sqDist p b+(z:ℝ)*sqDist p c = (t:ℝ)*sqDist p a := by
    rw [← hab,← hac]
    dsimp [t]
    push_cast
    ring
  rw [sumE] at hvar
  have hcost := (mul_le_mul_of_nonneg_left hvar (show 0 ≤ 4*(scale:ℝ) by positivity)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu htR.le) htR.le)
      (show 0 ≤ 4*(scale:ℝ) by positivity))
  have h1 := bound (4*(scale:Int)*x*y) (sqDist a b) (by unfold sqDist; positivity)
  have h2 := bound (4*(scale:Int)*y*z) (sqDist b c) (by unfold sqDist; positivity)
  have h3 := bound (4*(scale:Int)*x*z) (sqDist a c) (by unfold sqDist; positivity)
  push_cast at h1 h2 h3
  apply le_of_mul_le_mul_right ?_ htR
  change _ * (t:ℝ) ≤ 4*(scale:ℝ)*(t:ℝ)*u*(t:ℝ)
  linarith only [h1,h2,h3,hcost]

end DiskCovering.N28.Lower.Energy.Area.SignedFace
