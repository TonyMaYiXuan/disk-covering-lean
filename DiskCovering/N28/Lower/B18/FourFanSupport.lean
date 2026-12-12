module

public import DiskCovering.N28.Lower.B18.FourFanGrid
import DiskCovering.N28.Lower.B18.PortArea
public import DiskCovering.N28.Lower.B18.DeepBudget
public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialGeometry

@[expose] public section

namespace DiskCovering.N28.Lower.B18.FourFan
open DiskCovering.N28.Lower.B18.FourFan.Grid Minimality.FiveStar Minimality.OwnerEdgeTax Minimality.TwoSideCapacity
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open scoped BigOperators
noncomputable section

private theorem A_lo : (lowerA:ℝ)≤A := DiskCovering.N28.Lower.B18.PortArea.lower_area
export B16.OwnerCaps.Radial (A_hi side_cap cell_for slice rad posrad polar_edge pair_polar footprint_edge lens)

private theorem cubic {x s l b c : ℝ} (hx : 0≤x) (hs : x≤s) (hb : 0≤b) (hc : 0≤c) :
    min 0 (s*(l-b*s-c*s^2))≤x*(l-b*x-c*x^2) := by
  have one := mul_le_mul_of_nonneg_left hs hb
  have two := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hs 2) hc
  have h := mul_le_mul_of_nonneg_left (by linarith only [one,two] : l-b*s-c*s^2≤l-b*x-c*x^2) hx
  apply le_trans _ h
  by_cases hz : 0≤l-b*s-c*s^2
  · exact (min_le_left ..).trans (mul_nonneg hx hz)
  · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hs (le_of_not_ge hz))

/-- An oriented ordinary edge uses its two physical radii and one charged
face. The lower cubic is concave between zero and the sum of their footprints. -/
theorem ordinary (i j : Cell) {δ prod gap score face : ℝ} (d0 : 0≤δ)
    (d1 : δ≤(ang i:ℝ)+(ang j:ℝ)) (mass : (r i:ℝ)*(r j:ℝ)≤prod)
    (area : score=prod*Real.sin δ/2) (sq : gap≤(diff i j:ℝ)^2+(R i:ℝ)*(R j:ℝ)*δ^2)
    (hf : face≤(c (index i j):ℝ)+(b (index i j):ℝ)*gap) :
    (bound i j:ℝ)≤score+A-face-(P:ℝ)*δ := by
  let B:ℝ:=b (index i j)
  let a:ℝ:=(r i:ℝ)*(r j:ℝ)
  let z:ℝ:=(diff i j:ℝ)^2
  let h:ℝ:=(R i:ℝ)*(R j:ℝ)
  let s:ℝ:=(ang i:ℝ)+(ang j:ℝ)
  have ri : 0<(r i:ℝ) := by exact_mod_cast (radii_ok i).1
  have rj : 0<(r j:ℝ) := by exact_mod_cast (radii_ok j).1
  have hi : 0<(R i:ℝ) := ri.trans_le (by exact_mod_cast (radii_ok i).2.1)
  have hj : 0<(R j:ℝ) := rj.trans_le (by exact_mod_cast (radii_ok j).2.1)
  have b0 : 0≤B := by
    change (0 : ℝ) ≤ (b (index i j) : ℝ)
    exact_mod_cast (tangent_ok (index i j)).2.2.1
  have ss : δ≤1/2 := by
    have ai:(ang i:ℝ)<1/4:=by
      have castAngle : (ang i : ℝ) < ((1/4 : ℚ) : ℝ) := by exact_mod_cast (radii_ok i).2.2.2.2
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using castAngle
    have aj:(ang j:ℝ)<1/4:=by
      have castAngle : (ang j : ℝ) < ((1/4 : ℚ) : ℝ) := by exact_mod_cast (radii_ok j).2.2.2.2
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using castAngle
    linarith only [d1,ai,aj]
  have sine : 0≤Real.sin δ := Real.sin_nonneg_of_mem_Icc ⟨d0,by linarith only [ss,Real.pi_gt_three]⟩
  have low := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube d0) (mul_pos ri rj).le
  have gain := mul_le_mul_of_nonneg_right mass sine
  have q := mul_le_mul_of_nonneg_left sq b0
  have curve:=cubic (l:=a/2-(P:ℝ)) (b:=B*h) (c:=a/12) d0 d1
    (mul_nonneg b0 (mul_pos hi hj).le) (div_nonneg (mul_pos ri rj).le (by norm_num))
  have cmp : (bound i j:ℝ)=(lowerA:ℝ)-(c (index i j):ℝ)-B*z+
      min 0 (s*(a/2-(P:ℝ)-B*h*s-a/12*s^2)) := by
    have shift (t x : ℝ) : min t (t+x)=t+min 0 x := by
      by_cases hx : 0≤x
      · rw [min_eq_left hx,min_eq_left (by linarith : t≤t+x),add_zero]
      · have hx' := le_of_not_ge hx
        rw [min_eq_right hx',min_eq_right (by linarith : t+x≤t)]
    unfold bound chordMax
    push_cast
    change (lowerA:ℝ)-(c (index i j):ℝ)+min (-B*z)
      (a*(s-s^3/6)/2-(P:ℝ)*s-B*(z+h*s^2))=_
    rw [show a*(s-s^3/6)/2-(P:ℝ)*s-B*(z+h*s^2)=
      -B*z+s*(a/2-(P:ℝ)-B*h*s-a/12*s^2) by ring,shift]
    ring
  rw [cmp,area]
  dsimp only [B,h,a,z] at curve q hf ⊢
  nlinarith only [curve,low,gain,q,hf,A_lo]

theorem path (v : Nat → Cell) (f : Nat → ℝ) (steps : ∀ j<7,(bound (v j) (v (j+1)):ℝ)≤f j) :
    (V 7 (v 0):ℝ)≤∑ j∈Finset.range 7,f j := by
  have H (n : Nat) (n7 : n≤7) : ∀ start, start+n≤7 →
      (V n (v start):ℝ) ≤ ∑ j∈Finset.range n,f (start+j) := by
    induction n with
    | zero => intro a _; simp [first]
    | succ n ih =>
      intro a ha
      have edge := steps a (by omega)
      have next := ih (by omega) (a+1) (by omega)
      have key : (V (n+1) (v a):ℝ) ≤ (bound (v a) (v (a+1)):ℝ)+(V n (v (a+1)):ℝ) := by
        exact_mod_cast transitions ⟨n,by omega⟩ (v a) (v (a+1))
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have shift_sum : (∑ j ∈ Finset.range n, f (a + (j + 1))) =
          ∑ j ∈ Finset.range n, f (a + 1 + j) := by
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        omega
      rw [shift_sum]
      linarith only [key,edge,next]
  simpa using H 7 le_rfl 0 (by omega)

theorem cut {x M Z sag : ℝ} (i j : Cell) (x0 : 0≤x) (x1 : x≤5/4)
    (mass : (r i:ℝ)*(r j:ℝ)≤M) (ch : 4*M*(Real.sin (x/2))^2≤Z)
    (zh : Z≤16) (sagSq : 16*sag^2≤Z*(16-Z)) :
    32*A < (V 7 i:ℝ)+(V 7 j:ℝ)+(P:ℝ)*(2*Real.pi-x)+M*Real.sin x/2-sag := by
  obtain ⟨a,lo,hi⟩:=slice x x0 x1
  obtain ⟨we,p0,pu⟩:=end_cells i j
  let m:=band i j
  have pp :(0:ℝ)≤(prod m:ℝ) := by exact_mod_cast p0
  have pm :(prod m:ℝ)≤M := le_trans (by exact_mod_cast pu) mass
  obtain ⟨s0,su,h0,hu⟩:=sine_ok a
  have as0 : (0:ℝ)≤(t a:ℝ) := by unfold t; positivity
  have sn := (show (sinLo a:ℝ)≤(Minimality.ThreeFan.L (t a):ℝ) by exact_mod_cast su).trans
    (Minimality.ThreeFan.sine_at as0 lo x1)
  have hs:= (show (halfLo a:ℝ)≤(Minimality.ThreeFan.L (t a/2):ℝ) by exact_mod_cast hu).trans
    (Minimality.ThreeFan.sine_at (a := t a/2) (v := x/2) (by push_cast; linarith only [as0]) (by push_cast; linarith only [lo]) (by linarith only [x0,x1]))
  have sh0 : (0:ℝ)≤(halfLo a:ℝ) := by exact_mod_cast h0
  have s00 : (0:ℝ)≤(sinLo a:ℝ) := by exact_mod_cast s0
  have zlo : (chord m a:ℝ)≤Z := by
    have h:=mul_le_mul pm (pow_le_pow_left₀ sh0 hs 2) (sq_nonneg _) (pp.trans pm)
    unfold chord; push_cast; linarith only [h,ch]
  have strict : sag<(left m a:ℝ) := by
    rcases lens_checked m a with empty|⟨pos,h|h⟩
    · have hEmpty : (16 : ℝ) < (chord m a : ℝ) := by exact_mod_cast empty
      linarith only [hEmpty,zlo,zh]
    · have mid : (2:ℝ)<(left m a:ℝ) := by exact_mod_cast h.2
      apply lt_of_le_of_lt _ mid
      by_contra! big
      have h:=mul_pos (sub_pos.mpr big) (by linarith only [big] : 0<sag+2)
      nlinarith only [h,sagSq,sq_nonneg (Z-8)]
    · have hl : (0:ℝ)<(left m a:ℝ) := by exact_mod_cast pos
      have e : (8:ℝ)<(chord m a:ℝ) := by exact_mod_cast h.1
      have h2 : (chord m a:ℝ)*(16-(chord m a:ℝ))<16*(left m a:ℝ)^2 := by exact_mod_cast h.2
      have z := mul_nonneg (sub_nonneg.mpr zlo) (by linarith only [e,zlo] : 0≤Z+(chord m a:ℝ)-16)
      by_contra! le
      nlinarith only [sagSq,h2,z,pow_le_pow_left₀ hl.le le 2]
  have money : (W m:ℝ)≤(V 7 i:ℝ)+(V 7 j:ℝ) := by exact_mod_cast we
  have gain:=mul_le_mul pm sn s00 (pp.trans pm)
  unfold left at strict
  push_cast at strict
  norm_num [Grid.P] at strict ⊢
  linarith only [strict,hi,gain,money,A_hi,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.B18.FourFan
