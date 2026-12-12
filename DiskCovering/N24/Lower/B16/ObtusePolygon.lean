module

public import DiskCovering.N24.Lower.B16.ChordSupport

@[expose] public section

namespace DiskCovering.N24.Lower.B16.ObtusePolygon
open DiskCovering.N24.Lower.B16.OriginalFacePrice DiskCovering.N24.Lower.B16.ChordSupport
noncomputable section

def fee (h z : ℝ) := obtuse (Real.sqrt z/2) h

theorem half_square {z : ℝ} (hz : 0≤z) : 4*(Real.sqrt z/2)^2=z := by
  linarith only [Real.sq_sqrt hz]

/-- A price affine in the squared chord dominates the supplementary cost
throughout an interval if it dominates both endpoint costs. -/
private theorem along {h l z u intercept slope line : ℝ} (hp : h∈Set.Icc (0:ℝ) 1)
    (lo : 0≤l) (mid : z∈Set.Icc l u) (hi : u≤4)
    (left : line ≤ intercept+slope*l-fee h l) (right : line ≤ intercept+slope*u-fee h u) :
    line ≤ intercept+slope*z-fee h z := by
  have z0:=lo.trans mid.1
  have u0:=z0.trans mid.2
  have upper : Real.sqrt u / 2≤1 := by
    have sq:=Real.sq_sqrt u0
    have non:=Real.sqrt_nonneg u
    nlinarith only [sq,non,hi]
  have H:=obtuse_affine_endpoints slope hp (div_nonneg (Real.sqrt_nonneg l) (by norm_num))
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt mid.1) (by norm_num : (0:ℝ)≤2))
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt mid.2) (by norm_num : (0:ℝ)≤2)) upper
  rw [half_square lo,half_square z0,half_square u0] at H
  unfold fee at left right ⊢
  rcases max_cases (obtuse (Real.sqrt l/2) h-slope*l) (obtuse (Real.sqrt u/2) h-slope*u) with h|h
  · rw [h.1] at H;linarith only [H,left]
  · rw [h.1] at H;linarith only [H,right]

private theorem chart {h x X a b c d line : ℝ} (hp : h∈Set.Icc (0:ℝ) 1)
    (hx : x∈Set.Icc 0 X) (lo : 0≤a) (db : 0<b) (hi : a+b*X≤4)
    (left : line≤c-fee h a) (right : line≤c+d*X-fee h (a+b*X)) :
    line≤c+d*x-fee h (a+b*x) := by
  let slope:=d/b
  let intercept:=c-slope*a
  have eq (t : ℝ) : intercept+slope*(a+b*t)=c+d*t := by
    dsimp [intercept,slope]
    field_simp [db.ne']; ring
  have center : intercept+slope*a=c := by dsimp only [intercept];ring
  have H := along (line := line) (intercept := intercept) (slope := slope) hp lo
    (show a+b*x∈Set.Icc a (a+b*X) from
      ⟨le_add_of_nonneg_right (mul_nonneg db.le hx.1),add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hx.2 db.le)⟩)
    hi (by simpa only [center] using left) (by simpa only [eq] using right)
  rwa [eq] at H

def limit (p q : ℝ) := min (4/5) ((4-p*q)/(1+9/4*q))
def floorZ (p q x : ℝ) := p*q+(1+9/4*q)*x

/-- The feasible shape in (spread,squared chord) has at most four vertices.
The top left vertex costs at least the top right vertex. When the sloping
floor meets the diameter, that meeting point serves both adjacent sides. -/
theorem bounds {P v z q s p h line : ℝ} (hp : h∈Set.Icc (0:ℝ) 1)
    (q0 : 0≤q) (s0 : 0≤s) (p0 : 0≤p) (vdom : v∈Set.Icc (0:ℝ) (4/5))
    (budget : p+9/4*v≤P) (z4 : z≤4) (chord : z=v+P*q)
    (base : line≤p*s/2-fee h (p*q))
    (far : floorZ p q (4/5)≤4 →
      line≤(p+9/4*(4/5))*s/2-fee h (floorZ p q (4/5)))
    (top : 0<q → line≤(4-limit p q)*s/(2*q)-fee h 4) :
    line≤P*s/2-fee h z := by
  let T:=limit p q
  let d:=1+9/4*q
  have d0 : 0<d := by dsimp [d];positivity
  have between : floorZ p q v≤z := by
    unfold floorZ
    linarith only [mul_le_mul_of_nonneg_right budget q0,chord]
  have vr : v≤(4-p*q)/d := (le_div_iff₀ d0).mpr (by
    dsimp only [d];unfold floorZ at between;linarith only [between,z4])
  have vT : v≤T := le_min vdom.2 vr
  have T0:=vdom.1.trans vT
  have T4 : floorZ p q T≤4 := by
    have le : T≤(4-p*q)/d := min_le_right _ _
    have H:=(le_div_iff₀ d0).mp le
    dsimp only [d] at H
    unfold floorZ;linarith only [H]
  have endpoint : line≤(p+9/4*T)*s/2-fee h (floorZ p q T) := by
    rcases le_total (4/5:ℝ) ((4-p*q)/d) with all|clipped
    · have full : T=4/5:=min_eq_left all
      rw [full] at T4 ⊢
      exact far T4
    · have cut : T=(4-p*q)/d:=min_eq_right clipped
      have edge : floorZ p q T=4 := by
        have H:=(eq_div_iff d0.ne').mp cut
        dsimp only [d] at H
        unfold floorZ;linarith only [H]
      have qpos : 0<q := by
        by_contra! hn
        have eq : q=0:=le_antisymm hn q0
        norm_num [eq,d] at clipped
      have H:=top qpos
      have id : (4-T)*s/(2*q)=(p+9/4*T)*s/2 := by
        apply (div_eq_iff (by positivity : (2*q:ℝ)≠0)).mpr
        unfold floorZ at edge
        linear_combination -s * edge
      change line ≤ (4 - T) * s / (2 * q) - fee h 4 at H
      rw [edge]
      rwa [id] at H
  have bottom : line≤(p+9/4*v)*s/2-fee h (floorZ p q v) := by
    have eq (x : ℝ) : (p+9/4*x)*s/2=p*s/2+(9/4*s/2)*x := by ring
    rw [eq] at endpoint ⊢
    exact chart hp ⟨vdom.1,vT⟩ (mul_nonneg p0 q0) d0 T4 base endpoint
  rcases eq_or_lt_of_le q0 with zero|pos
  · have e : q=0:=zero.symm
    simp only [e,mul_zero,add_zero] at chord
    rw [chord]
    simp only [floorZ,e,mul_zero,add_zero,one_mul,zero_add] at bottom
    exact bottom.trans (sub_le_sub_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right budget s0) (by norm_num)) _)
  let t:=s/(2*q)
  let intercept:=-v*t
  have e₁ : intercept+t*floorZ p q v=(p+9/4*v)*s/2 := by
    dsimp [intercept,t,floorZ];field_simp [pos.ne']; ring
  have e₂ : intercept+t*4=(4-v)*s/(2*q) := by
    dsimp [intercept,t];ring
  have e₃ : intercept+t*z=P*s/2 := by
    rw [chord];dsimp [intercept,t];field_simp [pos.ne']; ring
  have right := (top pos).trans (sub_le_sub_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (sub_le_sub_left vT 4) s0) (by positivity)) _)
  have H := along (line := line) (intercept := intercept) (slope := t) hp
    (show 0≤floorZ p q v from add_nonneg (mul_nonneg p0 q0) (mul_nonneg d0.le vdom.1))
    ⟨between,z4⟩ le_rfl (by simpa only [e₁] using bottom) (by simpa only [e₂] using right)
  rwa [e₃] at H

end
end DiskCovering.N24.Lower.B16.ObtusePolygon
