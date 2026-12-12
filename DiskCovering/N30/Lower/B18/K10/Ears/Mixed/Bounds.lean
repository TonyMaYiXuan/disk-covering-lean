module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Edges

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedBounds
open DiskCovering.Geometry.Basic (cross length)
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile K9.Shell.Ears.NinePath K9.Shell.Ears.TwoEars.Fan TwoEars.Fan K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedEdges

def valid (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) := 0≤r.x ∧ 0≤r.y ∧ 0≤r.t ∧ r.T≤1.01
instance (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) : Decidable (valid r):=by unfold valid;infer_instance
def detLo (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) := r.x*r.y*K9.Shell.Ears.NinePath.Ring.Boundary.lo r.t
def detHi (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) := r.X*r.Y*K9.Shell.Ears.NinePath.Ring.Boundary.hi r.T
def lowSq (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) := r.gap^2+4*r.x*r.y*(K9.Shell.Ears.NinePath.Ring.Boundary.lo (r.t/2))^2
def highSq (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) := (max |r.x-r.Y| |r.X-r.y|)^2+4*r.X*r.Y*(K9.Shell.Ears.NinePath.Ring.Boundary.hi (r.T/2))^2
def net (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) := min (r.x*r.y*K9.Shell.Ears.NinePath.Ring.Boundary.lo r.t/2-7.85*r.t) (r.x*r.y*K9.Shell.Ears.NinePath.Ring.Boundary.lo r.T/2-7.85*r.T)

noncomputable section

theorem sine {l u : ℚ} {x : ℝ} (l0 : 0≤l) (bound : u≤1.01) (left : (l:ℝ)≤x) (right : x≤(u:ℝ)) :
    (K9.Shell.Ears.NinePath.Ring.Boundary.lo l:ℝ)≤Real.sin x ∧ Real.sin x≤(K9.Shell.Ears.NinePath.Ring.Boundary.hi u:ℝ):=by
  have lim:(u:ℝ)≤1.01:=le_of_le_of_eq ((Rat.cast_le (K:=ℝ)).mpr bound) (by norm_num)
  have st:=(Rat.cast_nonneg (K:=ℝ)).mpr l0
  have pi: (u:ℝ)≤Real.pi/2:=by linarith only [lim,Real.pi_gt_d6]
  have hl:=K9.Shell.Ears.NinePath.Ring.Boundary.lower l (Real.sin_nonneg_of_nonneg_of_le_pi st (by linarith only [left,right,pi,Real.pi_pos]))
  exact ⟨hl.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [st,Real.pi_pos]) (right.trans pi) left),
    (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [st,left,Real.pi_pos]) pi right).trans (K9.Shell.Ears.NinePath.Ring.Boundary.upper u)⟩

structure Encloses (r : K9.Shell.Ears.TwoEars.Fan.Double.Box) (A B : Point) (g : ℝ) : Prop where
  dl : (detLo r:ℝ)≤cross A B
  dh : cross A B≤(detHi r:ℝ)
  sl : (lowSq r:ℝ)≤sqDist A B
  sh : sqDist A B≤(highSq r:ℝ)
  wedge : (net r:ℝ)≤cross A B/2-7.85*g

theorem measured {A B : Point} {g : ℝ} (r : K9.Shell.Ears.TwoEars.Fan.Double.Box)
    (validBox : valid r) (fit : K9.Shell.Ears.TwoEars.Fan.Double.Fits r (length A) (length B) g) (P : Polar A B g) : Encloses r A B g:=by
  obtain ⟨x0,y0,t0,cap⟩:=validBox
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩,gl,gh⟩:=fit
  have x:=(Rat.cast_nonneg.mpr x0).trans xl
  have y:=(Rat.cast_nonneg.mpr y0).trans yl
  have p:=mul_le_mul xl yl (Rat.cast_nonneg.mpr y0) x
  have q:=mul_le_mul xh yh y (x.trans xh)
  have p0:=mul_nonneg ((Rat.cast_nonneg (K:=ℝ)).mpr x0) ((Rat.cast_nonneg (K:=ℝ)).mpr y0)
  have g0:0≤g:=(Rat.cast_nonneg.mpr t0).trans gl
  have pi:(r.T:ℝ)≤Real.pi:=by
    have z:(r.T:ℝ)≤1.01:=le_of_le_of_eq ((Rat.cast_le (K:=ℝ)).mpr cap) (by norm_num)
    linarith only [z,Real.pi_gt_d6]
  have h:=sine t0 cap gl gh
  have h':=(sine (l:=r.t/2) (u:=r.T/2) (x:=g/2) (by linarith only [t0]) (by linarith only [cap])
    (by push_cast;linarith only [gl]) (by push_cast;linarith only [gh]))
  have d0:=(Rat.cast_nonneg (K:=ℝ)).mpr (le_max_left 0 (K9.Shell.Ears.NinePath.Ring.Sine.bounds r.t).1)
  have t0':=(Rat.cast_nonneg (K:=ℝ)).mpr (le_max_left 0 (K9.Shell.Ears.NinePath.Ring.Sine.bounds (r.t/2)).1)
  change 0≤(K9.Shell.Ears.NinePath.Ring.Boundary.lo r.t:ℝ) at d0
  change 0≤(K9.Shell.Ears.NinePath.Ring.Boundary.lo (r.t/2):ℝ) at t0'
  have l:=mul_le_mul p h.1 d0 (mul_nonneg x y)
  have u:=mul_le_mul q h.2 (d0.trans h.1) (mul_nonneg (x.trans xh) (y.trans yh))
  have L:=mul_le_mul p (pow_le_pow_left₀ t0' h'.1 2) (sq_nonneg _) (mul_nonneg x y)
  have U:=mul_le_mul q (pow_le_pow_left₀ (t0'.trans h'.1) h'.2 2) (sq_nonneg _) (mul_nonneg (x.trans xh) (y.trans yh))
  have gap : (r.gap:ℝ)≤|length A-length B|:=by
    simp only [K9.Shell.Ears.TwoEars.Fan.Double.Box.gap,Rat.cast_max,Rat.cast_sub,Rat.cast_zero,max_le_iff]
    exact ⟨abs_nonneg _,by linarith only [xl,yh,le_abs_self (length A-length B)],
      by linarith only [yl,xh,neg_le_abs (length A-length B)]⟩
  have apart : |length A-length B|≤max |(r.x:ℝ)-r.Y| |(r.X:ℝ)-r.y|:=by
    rw [abs_le]
    constructor
    · linarith only [xl,yh,neg_le_abs ((r.x:ℝ)-r.Y),le_max_left |(r.x:ℝ)-r.Y| |(r.X:ℝ)-r.y|]
    · linarith only [xh,yl,le_abs_self ((r.X:ℝ)-r.y),le_max_right |(r.x:ℝ)-r.Y| |(r.X:ℝ)-r.y|]
  have Lg:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left 0 _) : 0≤(r.gap:ℝ)) gap 2
  have Ug:=pow_le_pow_left₀ (abs_nonneg _) apart 2
  rw [sq_abs] at Lg Ug
  refine ⟨by simpa only [detLo,Rat.cast_mul,P.sin] using l,
    by simpa only [detHi,Rat.cast_mul,P.sin] using u,?_,?_,?_⟩
  · dsimp only [lowSq];push_cast;nlinarith only [L,Lg,P.chord]
  · dsimp only [highSq];push_cast;nlinarith only [U,Ug,P.chord]
  · let k:=(r.x:ℝ)*(r.y:ℝ)/2
    have cv : ConvexOn ℝ (Set.Icc 0 Real.pi) (fun v=>7.85*v-k*Real.sin v):=by
      refine ⟨convex_Icc _ _,?_⟩
      intro a ha b hb t m ht hm sum
      have conc:=strictConcaveOn_sin_Icc.concaveOn.2 ha hb ht hm sum
      simp only [smul_eq_mul] at conc ⊢
      have hk : k * (t * Real.sin a + m * Real.sin b) ≤ k * Real.sin (t * a + m * b) :=
        mul_le_mul_of_nonneg_left conc (show 0 ≤ k from div_nonneg p0 (by norm_num : (0:ℝ)≤2))
      calc t * (7.85 * a - k * Real.sin a) + m * (7.85 * b - k * Real.sin b)
          = 7.85 * (t * a + m * b) - k * (t * Real.sin a + m * Real.sin b) := by ring
        _ ≥ 7.85 * (t * a + m * b) - k * Real.sin (t * a + m * b) := sub_le_sub_left hk _
    have interval : (r.t:ℝ)∈Set.Icc 0 Real.pi:=⟨Rat.cast_nonneg.mpr t0,gl.trans (gh.trans pi)⟩
    have endpoint : (r.T:ℝ)∈Set.Icc 0 Real.pi:=⟨g0.trans gh,pi⟩
    have ends:=cv.le_max_of_mem_Icc interval endpoint ⟨gl,gh⟩
    have payment (t : ℚ) (h:(t:ℝ)∈Set.Icc 0 Real.pi) :
        (r.x*r.y*K9.Shell.Ears.NinePath.Ring.Boundary.lo t/2-7.85*t:ℚ)≤k*Real.sin (t:ℝ)-7.85*(t:ℝ):=by
      have s:=mul_le_mul_of_nonneg_left (K9.Shell.Ears.NinePath.Ring.Boundary.lower t (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)) p0
      dsimp only [k];push_cast;linarith only [s]
    have a:=payment r.t interval
    have b:=payment r.T endpoint
    have now:=mul_le_mul_of_nonneg_right p (Real.sin_nonneg_of_nonneg_of_le_pi g0 (gh.trans pi))
    rw [P.sin]
    simp only [net,Rat.cast_min]
    rcases le_total (7.85*(r.t:ℝ)-k*Real.sin (r.t:ℝ)) (7.85*(r.T:ℝ)-k*Real.sin (r.T:ℝ)) with lr|rl
    · rw [max_eq_right lr] at ends
      exact (min_le_right _ _).trans (b.trans (by dsimp only [k] at ends ⊢;linarith only [ends,now]))
    · rw [max_eq_left rl] at ends
      exact (min_le_left _ _).trans (a.trans (by dsimp only [k] at ends ⊢;linarith only [ends,now]))

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedBounds
