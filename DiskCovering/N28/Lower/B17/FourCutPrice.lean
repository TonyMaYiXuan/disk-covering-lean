module

public import DiskCovering.N28.Lower.B16.OwnerCaps.RadialSupport
public import DiskCovering.N28.Lower.B18.PortArea

public import DiskCovering.N28.Lower.B17.FourCutGrid

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FourCut
open Minimality.OwnerEdgeTax Minimality.FiveStar
open B16.OwnerCaps.Radial.Grid (Cell Bin r R ang band lowerA upperA radii_ok)
open scoped BigOperators
noncomputable section

structure Leg where
  squared : ℝ
  height : ℝ
  chordHeight : ℝ
  area : ℝ
  nonneg : 0≤squared
  cap : squared≤4
  high : height^2≤squared
  curved : chordHeight^2≤4*squared-squared^2
  value : area=height/2+chordHeight/4
  area_le : area≤A

theorem tax_le (a b : Leg) (j : Slab) (low : (lo j:ℝ)≤(a.squared+b.squared)/2)
    (high : (a.squared+b.squared)/2≤(hi j:ℝ)) : (tax j:ℝ)≤2*A-a.area-b.area := by
  let w:ℝ:=(a.squared+b.squared)/2
  let u:ℝ:=(a.height+b.height)/2
  let v:ℝ:=(a.chordHeight+b.chordHeight)/2
  change (lo j:ℝ)≤w at low
  change w≤(hi j:ℝ) at high
  have xu:u^2≤w := by dsimp [u,w]; nlinarith only [a.high,b.high,sq_nonneg (a.height-b.height)]
  have yv : v^2≤4*w-w^2 := by
    dsimp [v,w]
    nlinarith only [a.curved,b.curved,sq_nonneg (a.chordHeight-b.chordHeight),sq_nonneg (a.squared-b.squared)]
  obtain ⟨_,_,lh,x0,y0,xx,yy,ct⟩:=coarse j
  have hx:u≤(xCap j:ℝ) := le_of_sq_le_sq (xu.trans (high.trans (by exact_mod_cast xx))) (by exact_mod_cast x0)
  have maxAt : 4*w-w^2≤(peak j:ℝ)*(4-(peak j:ℝ)) := by
    unfold peak; push_cast
    by_cases l : (2:ℝ)≤lo j
    · rw [min_eq_left (l.trans (by exact_mod_cast lh)),max_eq_left l]
      nlinarith only [mul_nonneg (sub_nonneg.mpr low) (show 0≤w+(lo j:ℝ)-4 by linarith only [low,l])]
    by_cases h : (hi j:ℝ)≤2
    · rw [min_eq_right h,max_eq_right (by exact_mod_cast lh)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr high) (show 0≤4-w-(hi j:ℝ) by linarith only [high,h])]
    · rw [min_eq_left (le_of_not_ge h),max_eq_right (le_of_not_ge l)]
      nlinarith only [sq_nonneg (w-2)]
  have hy:v≤(yCap j:ℝ) := le_of_sq_le_sq (yv.trans (maxAt.trans (by exact_mod_cast yy))) (by exact_mod_cast y0)
  rcases ct with hz|ht
  · rw [hz]; push_cast; linarith only [a.area_le,b.area_le]
  have q:(tax j:ℝ)≤2*(lowerA:ℝ)-(xCap j:ℝ)-(yCap j:ℝ)/2 := by exact_mod_cast ht
  dsimp [u,v] at hx hy
  have areaBound : (lowerA:ℝ)≤A := B18.PortArea.lower_area
  linarith only [q,hx,hy,a.value,b.value,areaBound]

theorem box {w : ℝ} (h0 : 0≤w) (h4 : w≤4) :
    ∃ j : Slab, (j.val:ℝ)≤600*w ∧ 600*w<j.val+1 ∧ (lo j:ℝ)≤w ∧ w≤(hi j:ℝ) := by
  let n:=⌊600*w⌋₊
  have le: (n:ℝ)≤600*w:=Nat.floor_le (by linarith only [h0])
  have lt: 600*w<(n:ℝ)+1:=Nat.lt_floor_add_one _
  have nd:n<2401 := by exact_mod_cast (show (n:ℝ)<2401 by linarith only [h4,le])
  let j:Slab:=⟨n,nd⟩
  obtain ⟨lb,ub,_⟩:=coarse j
  have l : (lo j:ℝ)≤(j.val:ℝ)/600 := by
    have eq := (Rat.cast_le (K := ℝ)).2 lb
    push_cast at eq
    exact eq
  have u : min (4:ℝ) ((j.val+1)/600:ℝ)≤(hi j:ℝ) := by
    have eq := (Rat.cast_le (K := ℝ)).2 ub
    push_cast at eq
    exact eq
  refine ⟨j,le,lt,by change (lo j:ℝ)≤(n:ℝ)/600 at l; linarith only [le,l],?_⟩
  apply le_trans _ u
  exact le_min h4 (by change w≤((n:ℝ)+1)/600; linarith only [lt])

theorem choose_angle {x : ℝ} (x0 : 0≤x) (x1 : x≤5/4) :
    ∃ a : Angle,(atAngle a:ℝ)≤x ∧ x≤(above a:ℝ) := by
  by_cases eq:x=5/4
  · exact ⟨1023,by rw [eq]; norm_num [atAngle],by rw [eq]; norm_num [above]⟩
  let n:=⌊(4096/5:ℝ)*x⌋₊
  have l:(n:ℝ)≤4096/5*x:=Nat.floor_le (by positivity)
  have u:4096/5*x<(n:ℝ)+1:=Nat.lt_floor_add_one _
  have nd:n<1024 := by exact_mod_cast (show (n:ℝ)<1024 by linarith only [lt_of_le_of_ne x1 eq,l])
  refine ⟨⟨n,nd⟩,?_,?_⟩
  · unfold atAngle
    push_cast
    linarith only [l]
  · unfold above
    push_cast
    linarith only [u]

/-- The two different genuine leg faces pay their combined long-side
deficit against the sector height. The variable z is the actual half-chord
squared and the variable w is the mean of the actual squared leg lengths. -/
theorem cut (i j : Cell) (a b : Leg) {x prod z height : ℝ} (x0 : 0≤x) (x1 : x≤5/4)
    (prodBound : (r i:ℝ)*(r j:ℝ)≤prod) (chordLo : prod*(Real.sin (x/2))^2≤z)
    (z0 : 0≤z) (zw : z≤(a.squared+b.squared)/2)
    (heightSq : height^2≤z*((a.squared+b.squared)/2-z)) :
    33*A<(profit (band i j):ℝ)+prod*Real.sin x/2+(price:ℝ)*(2*Real.pi-x)-
      height+(2*A-a.area-b.area) := by
  let w:ℝ:=(a.squared+b.squared)/2
  have w0:0≤w:=by dsimp [w]; linarith only [a.nonneg,b.nonneg]
  have w4:w≤4:=by dsimp [w]; linarith only [a.cap,b.cap]
  change z ≤ w at zw
  change height^2 ≤ z*(w-z) at heightSq
  obtain ⟨cell,jlo,jhi,wl,wh⟩:=box w0 w4
  obtain ⟨g,gl,gh⟩:=choose_angle x0 x1
  let m:=band i j
  let k:=indexZ m g
  obtain ⟨m0,m1,_⟩:=end_data i j
  have mp:(0:ℝ)≤mass m := by exact_mod_cast m0
  have ms:(mass m:ℝ)≤prod := (show (mass m:ℝ)≤(r i:ℝ)*(r j:ℝ) by exact_mod_cast m1).trans prodBound
  have tl : 0≤(atAngle g:ℝ) := by unfold atAngle; positivity
  obtain ⟨s0,sl,h0,hl⟩:=angles g
  have sine:=(show (sinLo g:ℝ)≤(Minimality.ThreeFan.L (atAngle g):ℝ) by exact_mod_cast sl).trans
    (Minimality.ThreeFan.sine_at tl gl x1)
  have half:=(show (halfLo g:ℝ)≤(Minimality.ThreeFan.L (atAngle g/2):ℝ) by exact_mod_cast hl).trans
    (Minimality.ThreeFan.sine_at (v:=x/2) (by push_cast; linarith only [tl]) (by push_cast; linarith only [gl]) (by linarith only [x1]))
  have cq:(chord m g:ℝ)≤z := by
    have p:=mul_le_mul ms (pow_le_pow_left₀ (by exact_mod_cast h0) half 2) (sq_nonneg _) (mp.trans ms)
    exact (show (chord m g:ℝ)≤prod*(Real.sin (x/2))^2 by simpa [chord] using p).trans chordLo
  rcases end_test m g with empty|⟨zero,kl,margin⟩
  · have h:(4:ℝ)<(chord m g:ℝ):=by exact_mod_cast empty
    linarith only [cq,zw,w4,h]
  have flag : k≤cell := by
    have k0 : (k.val:ℝ)/600≤(chord m g:ℝ) := by
      have eq := (Rat.cast_le (K := ℝ)).2 zero
      push_cast at eq
      exact eq
    have hi : 600*w < (cell.val:ℝ)+1 := jhi
    by_contra! big
    have h : (cell.val:ℝ)+1≤(k.val:ℝ) := by exact_mod_cast (show cell.val+1≤k.val from big)
    linarith only [k0,cq,zw,hi,h]
  have loz:(lo k:ℝ)≤z := (show (lo k:ℝ)≤(chord m g:ℝ) by exact_mod_cast kl).trans cq
  have nz:(0:ℝ)≤lo k := by unfold lo; positivity
  have taxBound:=tax_le a b cell wl wh
  obtain ⟨nonneg,cellBound⟩:=leg_grid k cell flag
  have pos:(0:ℝ)≤(sag k:ℝ)+(tax cell:ℝ):=by exact_mod_cast nonneg
  have hard:height≤(sag k:ℝ)+(tax cell:ℝ) := by
    by_cases small:2*lo k≤hi cell
    · simp only [ite_eq_left small] at cellBound
      have bound : (hi cell:ℝ)≤2*((sag k:ℝ)+(tax cell:ℝ)) := by exact_mod_cast cellBound
      have hsq : height^2≤(w/2)^2 := by nlinarith only [heightSq,sq_nonneg (z-w/2)]
      have hh:=le_of_sq_le_sq hsq (by linarith only [w0])
      linarith only [hh,wh,bound]
    · simp only [ite_eq_right small] at cellBound
      have bound:(lo k:ℝ)*((hi cell:ℝ)-(lo k:ℝ))≤((sag k:ℝ)+(tax cell:ℝ))^2 := by exact_mod_cast cellBound
      have side : (hi cell:ℝ)≤2*(lo k:ℝ) := by exact_mod_cast (le_of_not_ge small)
      have monotone:=mul_nonneg (sub_nonneg.mpr loz) (show 0≤z+(lo k:ℝ)-(hi cell:ℝ) by linarith only [loz,side])
      apply le_of_sq_le_sq _ pos
      nlinarith only [heightSq,bound,monotone,mul_le_mul_of_nonneg_left wh z0]
  have cash : (sag k:ℝ)<(profit m:ℝ)+(mass m:ℝ)*(sinLo g:ℝ)/2+
      (price:ℝ)*(2*(3141592/10^6)-(above g:ℝ))-33*(upperA:ℝ) := by
    have eq := (Rat.cast_lt (K := ℝ)).2 margin
    push_cast at eq
    exact eq
  have gain:=mul_le_mul ms sine (by exact_mod_cast s0) (mp.trans ms)
  have Aup : A≤(upperA:ℝ) := B16.OwnerCaps.Radial.A_hi
  norm_num only [price,Rat.cast_div,Rat.cast_ofNat] at cash ⊢
  linarith only [cash,gain,Aup,hard,taxBound,gh,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.B17.FourCut
