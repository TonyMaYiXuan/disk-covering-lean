module

public import DiskCovering.N24.Lower.B14.SharedMixed
public import DiskCovering.N24.Lower.Exact.Kernels.TriangleCertificate

@[expose] public section

namespace DiskCovering.N24.Lower.B14.SharedEdge
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Exact.Interval Set DiskCovering.N24.Lower.Exact.Kernels.TrianglePrice B13.OriginalTriangle

structure ScalarSupport where
  turn : ℚ
  sn : Bounds
  cs : Bounds

def ScalarSupport.check (c : ScalarSupport) :=
  decide (0≤c.turn ∧ c.turn≤1/2) && DiskCovering.Exact.Interval.RationalTrig50.checkSinPi c.turn c.sn &&
    DiskCovering.Exact.Interval.RationalTrig50.checkCosPi c.turn c.cs

def ScalarSupport.cap (c : ScalarSupport) (d : ℚ) : ℚ :=
  let dx := scaleBounds DiskCovering.Exact.Interval.RationalTrig50.piBounds c.turn
  let base := subBounds (scaleBounds c.sn 2) (scaleBounds dx d)
  let resid := subBounds (scaleBounds c.cs 2) (pointBounds d)
  base.hi+(scaleBounds DiskCovering.Exact.Interval.RationalTrig50.piBounds (absUpper resid/2)).hi

private theorem md_sound {c : ScalarSupport} (ok : c.check=true) (d : ℚ)
    {a : ℝ} (ha : a∈Icc (0:ℝ) (Real.pi/2)) : 2*Real.sin a-(d:ℝ)*a≤(c.cap d:ℝ) := by
  simp only [ScalarSupport.check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨tl,th⟩,bs⟩,bc⟩ := ok
  let x := Real.pi*(c.turn:ℝ)
  have x0 : 0≤x := mul_nonneg Real.pi_pos.le (by exact_mod_cast tl)
  have xh : x≤Real.pi/2 := by
    have el : (c.turn:ℝ)≤1/2 := by
      simpa only [Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr th
    dsimp [x]; nlinarith only [mul_le_mul_of_nonneg_left el Real.pi_pos.le]
  have p : 0≤Real.pi/2 := by positivity
  have tan := DiskCovering.Geometry.Wheel.FiniteWheelArea.sin_le_tangent (show x∈Icc 0 Real.pi from ⟨x0,by linarith⟩)
    (show a∈Icc 0 Real.pi from ⟨ha.1,by linarith only [ha.2,p]⟩)
  have S := DiskCovering.Exact.Interval.RationalTrig50.checkSinPi_sound bs
  have C := DiskCovering.Exact.Interval.RationalTrig50.checkCosPi_sound bc
  have X := scaleBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains c.turn
  have A := subBounds_contains (scaleBounds_contains S 2) (scaleBounds_contains X d)
  let box := subBounds (scaleBounds c.cs 2) (pointBounds d)
  have H := absUpper_sound (subBounds_contains (scaleBounds_contains C 2) (pointBounds_contains d))
  change |Real.cos x*2-(d:ℝ)|≤(absUpper box:ℝ) at H
  have err : |a-x|≤Real.pi/2 := abs_le.mpr ⟨by linarith only [ha.1,xh],by linarith only [ha.2,x0]⟩
  have E := mul_le_mul H err (abs_nonneg _) (show 0≤(absUpper box:ℝ) by exact_mod_cast absUpper_nonneg box)
  rw [←abs_mul] at E
  have up := (le_abs_self _).trans E
  have ub := (scaleBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains (absUpper box/2)).2
  have base := A.2
  change _≤((subBounds (scaleBounds c.sn 2) (scaleBounds (scaleBounds DiskCovering.Exact.Interval.RationalTrig50.piBounds c.turn) d)).hi:ℝ) at base
  unfold ScalarSupport.cap
  push_cast at base ub ⊢
  change Real.sin x*2-x*(d:ℝ)≤_ at base
  linarith only [base,up,ub,tan]

def mixedBoxes (p q u v m : ℚ) : Bounds × Bounds × Bounds :=
  let P := DiskCovering.Exact.Interval.RationalTrig50.piBounds
  let w := p-q
  let d := |u-v|
  let base := scaleBounds P (q+max u v)
  let ordinary := addBounds base (pointBounds m)
  let high := addBounds (addBounds ordinary (scaleBounds P (w/2))) (scaleBounds (mulBounds P P) (w^2/8))
  let low := subBounds (addBounds base (pointBounds 1)) (scaleBounds P (d/6))
  (ordinary,high,low)

def mixedCap (p q u v m : ℚ) : ℚ :=
  let b := mixedBoxes p q u v m
  min b.1.hi (max b.2.1.hi b.2.2.hi)

private theorem mix_sound {p q u v : ℚ} {a t s : ℝ} (hpq : p≤q) (hd : |u-v|^2≤3)
    (c : ScalarSupport) (ok : c.check=true) (ha : a∈Ioc (0:ℝ) (Real.pi/2))
    (ht : t∈Icc (0:ℝ) 1) (hs : s∈Icc (0:ℝ) 1) :
    single (Real.sin a) t p q u a+single (Real.sin a) s p q v (Real.pi-a) ≤
    (mixedCap p q u v (c.cap |u-v|):ℝ) := by
  let m := c.cap |u-v|
  have d2 : |(u:ℝ)-(v:ℝ)|^2≤3 := by exact_mod_cast hd
  have d3 : |(u:ℝ)-(v:ℝ)|≤Real.sqrt 3 := (Real.le_sqrt (abs_nonneg _) (by norm_num)).mpr d2
  have m0 := md_sound ok |u-v| ⟨ha.1.le,ha.2⟩
  push_cast at m0
  have C := mixed_bound ha ht hs (show (p:ℝ)≤q by exact_mod_cast hpq) d3 m0
  apply C.trans
  let P := DiskCovering.Exact.Interval.RationalTrig50.piBounds
  have H := scaleBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains (q+max u v)
  have O := addBounds_contains H (pointBounds_contains m)
  have A := addBounds_contains (addBounds_contains O (scaleBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains ((p-q)/2)))
    (scaleBounds_contains (mulBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains) ((p-q)^2/8))
  have B := subBounds_contains (addBounds_contains H (pointBounds_contains 1))
    (scaleBounds_contains DiskCovering.Exact.Interval.RationalTrig50.piBounds_contains (|u-v|/6))
  have o := O.2; have a' := A.2; have b := B.2
  push_cast at o a' b
  unfold mixedCap mixedBoxes
  push_cast
  apply min_le_min
  · linarith only [o]
  · apply max_le_max <;> first | linarith only [a'] | linarith only [b]

theorem pair_sound {n : ℕ} {d : Fin n→Point} {r U : ℝ} (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover d r)
    (hu : 0<U) (hr : r≤U) {f g : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace d}
    {a b c e : Fin n} (F : f.val={a,b,c}) (G : g.val={a,b,e})
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ae : a≠e) (be : b≠e)
    (p q u w K : ℚ) (hc : p≤q) (hd : |u-w|^2≤3)
    (D : Certificate) (Dgood : D.check=true) (da : D.a.price=p)
    (db : D.b.price=q) (dc : D.c.price=(u+w)/2) (dK : 2*D.upper≤K)
    (m : ScalarSupport) (mt : m.check=true) (mx : mixedCap p q u w (m.cap |u-w|)≤K) :
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/U^2+(p:ℝ)*corner f a+(q:ℝ)*corner f b+(u:ℝ)*corner f c)+
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area g/U^2+(p:ℝ)*corner g a+(q:ℝ)*corner g b+(w:ℝ)*corner g e)≤(K:ℝ) := by
  obtain ⟨pa,ph,sv,t,x,ht,hx,A⟩ := actual_single h hu hr f F ab ac bc
  obtain ⟨_,_,_,s,y,hs,hy,B⟩ := actual_single h hu hr g G ab ae be
  let α := Real.arcsin (length (DiskCovering.Geometry.Basic.vsub (d a) (d b))/(2*U))
  have f0 := A p q u
  have g0 := B p q w
  apply (add_le_add f0 g0).trans
  rw [←sv]
  have H (aa bb cc : ℝ) (h1 : 0≤aa) (h2 : 0≤bb) (h3 : 0≤cc) (sum : aa+bb+cc=Real.pi) := by
    have f := certificate_sound D Dgood h1 h2 h3 sum
    rw [da,db,dc] at f; push_cast at f
    exact f
  have eqn (z : ℝ) (hz : z∈Ioo (0:ℝ) Real.pi) (sz : Real.sin α=Real.sin z) :=
    (equal_corner (v:=Real.sin α) (u:=(u:ℝ)) (w:=(w:ℝ)) hz sz ht hs H).trans
      (show 2*(D.upper:ℝ)≤(K:ℝ) by exact_mod_cast dK)
  apply single_corners pa ph hx hy ht hs
  · exact eqn α ⟨pa,by linarith [Real.pi_pos]⟩ rfl
  · exact (mix_sound hc hd m mt ⟨pa,ph⟩ ht hs).trans (by exact_mod_cast mx)
  · have d' : |w-u|^2≤3 := by rwa [abs_sub_comm]
    have h := mix_sound (u:=w) (v:=u) hc d' m mt ⟨pa,ph⟩ hs ht
    have norm : mixedCap p q w u (m.cap |w-u|)=mixedCap p q u w (m.cap |u-w|) := by
      simp only [mixedCap,mixedBoxes,max_comm w u,abs_sub_comm w u]
    rw [norm,add_comm] at h; exact h.trans (by exact_mod_cast mx)
  · exact eqn (Real.pi-α) ⟨by linarith [Real.pi_pos],by linarith⟩ (Real.sin_pi_sub α).symm

end DiskCovering.N24.Lower.B14.SharedEdge
