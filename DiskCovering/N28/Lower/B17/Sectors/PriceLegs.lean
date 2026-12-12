module

public import DiskCovering.N28.Lower.B17.Sectors.PriceGrid

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors.Price
open Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.B17.FourCut (Slab Leg Angle atAngle above halfLo sinLo tax_le box choose_angle coarse sag lo hi leg_grid)
open DiskCovering.N28.Lower.B17.OneEar (idx rise legFee fee_le_general)
noncomputable section

private theorem floor_bound (q : ℚ) (q₀ : 0≤q) : ((idx q).val:ℚ)≤600*q:=by
  let n:=(600*q).floor.toNat
  have non:(0:ℤ)≤(600*q).floor:=Int.floor_nonneg.mpr (show (0:ℚ) ≤ 600*q by positivity)
  have same:(n:ℤ)=(600*q).floor:=Int.toNat_of_nonneg non
  have cast:(n:ℚ)=((600*q).floor:ℚ):=by exact_mod_cast same
  have h:(n:ℚ)≤600*q:=by rw [cast];exact Int.floor_le _
  apply le_trans _ h
  exact_mod_cast (min_le_right 2400 n)

private theorem gains (k : Band) (g : Angle) {prod x : ℝ} (zp : (0:ℝ)≤mass k)
    (bound : (mass k:ℝ)≤prod) (x1 : x≤5/4) (gl : (atAngle g:ℝ)≤x) :
    (chord k g:ℝ)≤prod*(Real.sin (x/2))^2 ∧
    (mass k:ℝ)*(sinLo g:ℝ)≤prod*Real.sin x :=by
  have tl : 0≤(atAngle g:ℝ):=by unfold atAngle;positivity
  obtain ⟨s0,sl,h0,hl⟩:=DiskCovering.N28.Lower.B17.FourCut.angles g
  have sine:=(show (sinLo g:ℝ)≤(Minimality.ThreeFan.L (atAngle g):ℝ) by exact_mod_cast sl).trans
    (Minimality.ThreeFan.sine_at tl gl x1)
  have half:=(show (halfLo g:ℝ)≤(Minimality.ThreeFan.L (atAngle g/2):ℝ) by exact_mod_cast hl).trans
    (Minimality.ThreeFan.sine_at (v := x / 2) (by push_cast;linarith only [tl])
      (by push_cast;linarith only [gl]) (by linarith only [x1]))
  exact ⟨by simpa only [chord,Rat.cast_mul,Rat.cast_pow] using
    mul_le_mul bound (pow_le_pow_left₀ (by exact_mod_cast h0) half 2) (sq_nonneg _) (zp.trans bound),
    mul_le_mul bound sine (by exact_mod_cast s0) (zp.trans bound)⟩

private theorem height_bound (a b : Leg) {z height : ℝ} (u : ℚ) (u0 : 0≤u) (uq : (u:ℝ)≤z)
    (z0 : 0≤z) (zw : z≤(a.squared+b.squared)/2)
    (heightSq : height^2≤z*((a.squared+b.squared)/2-z)) :
    height≤(sag (idx u):ℝ)+(2*A-a.area-b.area) :=by
  let w:ℝ:=(a.squared+b.squared)/2
  change z ≤ w at zw
  change height^2 ≤ z*(w-z) at heightSq
  have w0:0≤w:=by dsimp [w];linarith only [a.nonneg,b.nonneg]
  have w4:w≤4:=by dsimp [w];linarith only [a.cap,b.cap]
  obtain ⟨cell,jlo,jhi,wl,wh⟩:=box w0 w4
  let k:=idx u
  have k0:(k.val:ℝ)≤600*(u:ℝ):=by exact_mod_cast floor_bound u u0
  have flag : k≤cell:=by
    by_contra! big
    have h:(cell.val:ℝ)+1≤(k.val:ℝ):=by exact_mod_cast (show cell.val+1≤k.val from big)
    linarith only [k0,uq,zw,jhi,h]
  have kl : (lo k:ℝ)≤(k.val:ℝ)/600 := by
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (coarse k).1
  have loz:(lo k:ℝ)≤z:=by linarith only [kl,k0,uq]
  have nz:(0:ℝ)≤lo k := by unfold lo; positivity
  have taxBound:=tax_le a b cell wl wh
  obtain ⟨nonneg,cellBound⟩:=leg_grid k cell flag
  have pos:(0:ℝ)≤(sag k:ℝ)+(DiskCovering.N28.Lower.B17.FourCut.tax cell:ℝ):=by exact_mod_cast nonneg
  have hard:height≤(sag k:ℝ)+(DiskCovering.N28.Lower.B17.FourCut.tax cell:ℝ) := by
    by_cases small:2*lo k≤hi cell
    · simp only [ite_eq_left small] at cellBound
      have bound : (hi cell:ℝ)≤2*((sag k:ℝ)+(DiskCovering.N28.Lower.B17.FourCut.tax cell:ℝ)) := by exact_mod_cast cellBound
      have hsq : height^2≤(w/2)^2 := by nlinarith only [heightSq,sq_nonneg (z-w/2)]
      have hh:=le_of_sq_le_sq hsq (by linarith only [w0])
      linarith only [hh,wh,bound]
    · simp only [ite_eq_right small] at cellBound
      have bound:(lo k:ℝ)*((hi cell:ℝ)-(lo k:ℝ))≤((sag k:ℝ)+(DiskCovering.N28.Lower.B17.FourCut.tax cell:ℝ))^2 := by exact_mod_cast cellBound
      have side : (hi cell:ℝ)≤2*(lo k:ℝ) := by exact_mod_cast (le_of_not_ge small)
      have monotone:=mul_nonneg (sub_nonneg.mpr loz) (show 0≤z+(lo k:ℝ)-(hi cell:ℝ) by linarith only [loz,side])
      apply le_of_sq_le_sq _ pos
      nlinarith only [heightSq,bound,monotone,mul_le_mul_of_nonneg_left wh z0]
  linarith only [hard,taxBound]

theorem two_leg (s : Span) (i j : Bin) (a b : Leg) {x prod z h : ℝ}
    (x0 : 0≤x) (x1 : x≤5/4) (reach : x≤(width i j:ℝ)+((span s-1:Nat):ℝ)*cap)
    (ll : (low i:ℝ)*(low j:ℝ)≤prod) (ch : prod*(Real.sin (x/2))^2≤z)
    (z0 : 0≤z) (zw : z≤(a.squared+b.squared)/2) (hh : h^2≤z*((a.squared+b.squared)/2-z)) :
    (root s (band i j):ℝ)≤prod*Real.sin x/2-(slope s:ℝ)*x-h+(2*A-a.area-b.area):=by
  let k:=band i j
  obtain ⟨m0,prodLo,wp,w⟩:=endpoints i j
  obtain ⟨g,gl,gh⟩:=choose_angle x0 x1
  have mp:(mass k:ℝ)≤prod:=(show (mass k:ℝ)≤(low i:ℝ)*(low j:ℝ) by exact_mod_cast prodLo).trans ll
  obtain ⟨cq,sn⟩:=gains k g (by exact_mod_cast m0) mp x1 gl
  have cb:(chord k g:ℝ)≤z:=cq.trans ch
  have z4:z≤4:=by linarith only [zw,a.cap,b.cap]
  have nc:0≤chord k g:=mul_nonneg m0 (sq_nonneg _)
  have H:=height_bound a b (chord k g) nc cb z0 zw hh
  rcases fees s k g with void|⟨(out|far|cash),_⟩
  · exact ((ne_of_gt wp) void).elim
  · have o:(window k:ℝ)+((span s-1:Nat):ℝ)*(cap:ℝ)<(atAngle g:ℝ):=by exact_mod_cast out
    have le:(width i j:ℝ)≤window k:=by exact_mod_cast w
    linarith only [le,reach,o,gl]
  · have f:(4:ℝ)<(chord k g:ℝ):=by exact_mod_cast far
    linarith only [cb,z4,f]
  · have c:(root s k:ℝ)≤(mass k:ℝ)*(sinLo g:ℝ)/2-(slope s:ℝ)*(above g:ℝ)-(sag (idx (chord k g)):ℝ):=by exact_mod_cast cash
    have p:=mul_le_mul_of_nonneg_left gh (show (0:ℝ)≤slope s by exact_mod_cast (slope_pos s).le)
    linarith only [c,sn,p,H]

theorem one_leg (s : Span) (i j : Bin) (a : Leg) {x prod : ℝ}
    (x0 : 0≤x) (x1 : x≤5/4) (reach : x≤(width i j:ℝ)+cap) (ll : (low i:ℝ)*(low j:ℝ)≤prod)
    (ch : 4*(prod*(Real.sin (x/2))^2)≤a.squared) :
    (jump s (band i j):ℝ)≤prod*Real.sin x/2+(A-a.area)-(slope s:ℝ)*x:=by
  let k:=band i j
  obtain ⟨m0,prodLo,wp,w⟩:=endpoints i j
  obtain ⟨g,gl,gh⟩:=choose_angle x0 x1
  have mp:(mass k:ℝ)≤prod:=(show (mass k:ℝ)≤(low i:ℝ)*(low j:ℝ) by exact_mod_cast prodLo).trans ll
  obtain ⟨cq,sn⟩:=gains k g (by exact_mod_cast m0) mp x1 gl
  have cb:(4:ℝ)*(chord k g:ℝ)≤a.squared:=by linarith only [cq,ch]
  have nc:0≤4*chord k g:=mul_nonneg (by norm_num) (mul_nonneg m0 (sq_nonneg _))
  have h:=fee_le_general a (4*chord k g) 4 (floor_bound _ nc) (Or.inl (by decide +kernel))
    (by exact_mod_cast cb) (by exact_mod_cast a.cap)
  have f:(rise (idx (4*chord k g)):ℝ)≤(legFee (4*chord k g) 4:ℝ):=by exact_mod_cast (le_max_left _ _ : rise (idx (4*chord k g))≤legFee _ 4)
  rcases fees s k g with void|⟨_,out|far|cash⟩
  · exact ((ne_of_gt wp) void).elim
  · have o:(window k:ℝ)+(cap:ℝ)<(atAngle g:ℝ):=by exact_mod_cast out
    have le:(width i j:ℝ)≤window k:=by exact_mod_cast w
    linarith only [le,reach,o,gl]
  · have e:(1:ℝ)<(chord k g:ℝ):=by exact_mod_cast far
    linarith only [a.cap,e,cb]
  · have c:(jump s k:ℝ)≤(mass k:ℝ)*(sinLo g:ℝ)/2-(slope s:ℝ)*(above g:ℝ)+(rise (idx (4*chord k g)):ℝ):=by exact_mod_cast cash
    have p:=mul_le_mul_of_nonneg_left gh (show (0:ℝ)≤slope s by exact_mod_cast (slope_pos s).le)
    linarith only [c,sn,p,f,h]
end
end DiskCovering.N28.Lower.B17.Sectors.Price
