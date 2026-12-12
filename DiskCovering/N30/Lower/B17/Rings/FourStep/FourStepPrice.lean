module

public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepRim
public import DiskCovering.N30.Lower.B18.Ears.Double
meta import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepRim
meta import DiskCovering.N30.Lower.B18.Ears.Double

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Rings.FourStep
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B17.Mothers Mothers.FourStep
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars B18.TwoEars.Fan B18.OriginalEars
noncomputable section

def coef : ℚ:=3.35/(2*(q-1)+0.75)
def credit (s : ℝ):=min 2.5125 ((coef:ℝ)*max 0 (s-((q:ℝ)-1)^2))
def creditQ (s : ℚ):=min 2.5125 (coef*max 0 (s-(q-1)^2))
def plain : Tariff:=⟨15.875,4.413,0⟩
def rated : Tariff:=⟨15.875,3.562,0⟩

theorem credit_mono : Monotone credit:=by
  intro x y h
  exact min_le_min_left _ (mul_le_mul_of_nonneg_left (max_le_max_left _ (sub_le_sub_right h _))
    (by norm_num [coef,q,upperRadiusQ]))

theorem credit_cast (s : ℚ) : credit (s:ℝ)=(creditQ s:ℝ):=by simp [credit,creditQ]

theorem regular_checked : checkAt (fine:=true) (t:=plain) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide
theorem marked_checked : B18.TwoEars.Endpoints.RadiusCredit.tree (t:=rated) false (fun s=> -creditQ s) 30 true
    ⟨0,32768,0,32768⟩=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def endPrice (j : Fin D.B):=credit ((Mothers.DoubleEarPrice.radius D j)^2)

theorem ordinary (D : RadialStrictVoronoiCover n Root.radius) (j : Fin D.B) :
    15.875*edgeTurn D j-4.413≤edgeCross D j/(2*upperRadius^2)-chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
  have h:=affine_at_check true plain (by norm_num [plain]) (by norm_num [plain]) regular_checked
    (Classification.B17Profile.Switch.SeventeenProfile.physical D j (D.rho_lt.trans radius_lt_upperRadius)).some
  simpa only [plain,Rat.cast_zero,Rat.cast_ofScientific,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] using h

theorem marked_ordinary (D : RadialStrictVoronoiCover n Root.radius) (j v : Fin D.B) (shared : v=j ∨ v=N D j) :
    15.875*edgeTurn D j-3.562-endPrice D v≤edgeCross D j/(2*upperRadius^2)-chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
  obtain ⟨S,A,B,_⟩:=located_pair D j (D.rho_lt.trans radius_lt_upperRadius)
  have h:=B18.TwoEars.Endpoints.RadiusCredit.certificate false (t:=rated) (fun s=> -creditQ s) (fun s=> -credit s)
    (fun _ _ h=>neg_le_neg (credit_mono h)) (fun x=>by rw [credit_cast,Rat.cast_neg])
    (by norm_num [rated]) (by norm_num [rated]) marked_checked S
  have low : S.floorRadius≤(Mothers.DoubleEarPrice.radius D v)^2:=by
    rw [Mothers.DoubleEarPrice.radius,mul_pow,length_sq]
    rcases shared with rfl|rfl
    · exact A
    · exact B
  norm_num only [rated,Bool.false_eq_true,ite_false,add_zero,Rat.cast_zero,Rat.cast_ofScientific] at h
  dsimp only [endPrice,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord]
  linarith only [h,credit_mono low]

end
end DiskCovering.N30.Lower.B17.Rings.FourStep

namespace DiskCovering.N30.Lower.B17.Rings.FourStep
open Root (upperRadiusQ)
open DiskCovering.N30.Lower.B17.Mothers Mothers.FourStep
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile B18.TwoEars.Fan
open B18.Ears.B18Actual.TwoEars.Fan.Double (Box Fits)
noncomputable section

def gridSin (s : ℚ):ℚ:=max 0 ((⌊1000000*(Exact.Interval.RationalTrig.sinRadianBounds s).1⌋:ℤ)/1000000:ℚ)
def zLow (r : Box):=r.gap^2+4*r.x*r.y*(gridSin (r.t/2))^2
def slope (j : Fin 96):=(parameter j-1/parameter j)/8
def planes : Fin 8→Fin 96:=![0,2,5,9,15,23,33,47]
def outsideCost (r : Box):=15.875*r.T-r.x*r.y*gridSin r.T/2+creditQ (r.X^2)+creditQ (r.Y^2)
def accepted (r : Box):Bool:=
  let z:=zLow r
  let v:=outsideCost r
  decide (0≤r.x ∧ 0≤r.y ∧ r.X≤q ∧ r.Y≤q ∧ 0≤r.t ∧ r.T≤1.2 ∧
    (16<z ∨ ∃i : Fin 8,slope (planes i)≤0 ∧ 2*charge (planes i)+slope (planes i)*z+v≤15.402))
def direction (r : Box):Fin 3:=
  if 6*(r.T-r.t)≥max (r.X-r.x) (r.Y-r.y) then 0 else if r.X-r.x≥r.Y-r.y then 2 else 1
def visit : ℕ→Box→Bool
  | 0,r=>accepted r
  | k+1,r=>accepted r || (visit k (r.children (direction r)).1 && visit k (r.children (direction r)).2)
def window : Box:=⟨q-1,q,q-1,q,0,1.2⟩

theorem boxes_checked : visit 32 window=true:=by native_decide

theorem sine_floor {s : ℚ} (lo : 0≤s) (hi : s≤1.2) : (gridSin s:ℝ)≤Real.sin (s:ℝ):=by
  have small : |s|≤7:=by rw [abs_of_nonneg lo];linarith only [hi]
  have a : ((⌊1000000*(Exact.Interval.RationalTrig.sinRadianBounds s).1⌋:ℤ):ℚ)/1000000≤(Exact.Interval.RationalTrig.sinRadianBounds s).1:=by
    linarith only [Int.floor_le (1000000*(Exact.Interval.RationalTrig.sinRadianBounds s).1)]
  rw [gridSin,Rat.cast_max,Rat.cast_zero]
  exact max_le (Real.sin_nonneg_of_nonneg_of_le_pi (Rat.cast_nonneg.mpr lo) (by have h:=Rat.cast_le (K:=ℝ).mpr hi;norm_num [Rat.cast_ofScientific] at h;linarith only [h,Real.pi_gt_d2]))
    ((Rat.cast_le.mpr a).trans (Exact.Interval.RationalTrig.sinRadian_enclosed s small).1)

theorem lower_square (r : Box) {x y t z : ℝ} (loc : Fits r x y t) (a : 0≤r.x) (b : 0≤r.y)
    (low : 0≤r.t) (high : r.T≤1.2) (square : z=(x-y)^2+4*x*y*(Real.sin (t/2))^2) : (zLow r:ℝ)≤z:=by
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩,tl,th⟩:=loc
  have a0 : 0≤(r.x:ℝ):=Rat.cast_nonneg.mpr a
  have b0 : 0≤(r.y:ℝ):=Rat.cast_nonneg.mpr b
  have t0 : 0≤(r.t:ℝ):=Rat.cast_nonneg.mpr low
  have t1 : (r.T:ℝ)≤1.2:=by simpa [Rat.cast_ofScientific] using Rat.cast_le (K:=ℝ).mpr high
  have prod:=mul_le_mul xl yl b0 (a0.trans xl)
  have hh : (gridSin (r.t/2):ℝ)≤Real.sin (t/2):=by
    have small:=sine_floor (show 0≤r.t/2 from div_nonneg low (by decide)) (show r.t/2≤1.2 by
      have h:=Rat.cast_le.mp (tl.trans th);linarith only [low,high,h])
    rw [Rat.cast_div,Rat.cast_ofNat] at small
    exact small.trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [t0,Real.pi_pos]) (by linarith only [th,t1,Real.pi_gt_d2]) (by linarith only [tl]))
  have loProd:=mul_le_mul prod (pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _) : 0≤(gridSin (r.t/2):ℝ)) hh 2)
    (sq_nonneg _) (mul_nonneg (a0.trans xl) (b0.trans yl))
  have gap : (r.gap:ℝ)≤|x-y|:=by
    simp only [B18.Ears.B18Actual.TwoEars.Fan.Double.Box.gap,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,max_le_iff]
    exact ⟨abs_nonneg _,by linarith only [xl,yh,le_abs_self (x-y)],by linarith only [yl,xh,neg_le_abs (x-y)]⟩
  have g2:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _) : 0≤(r.gap:ℝ)) gap 2
  rw [sq_abs] at g2
  dsimp only [zLow];push_cast;linarith only [g2,loProd,square]

theorem scalar {x y t z cost : ℝ} (fit : Fits window x y t)
    (square : z=(x-y)^2+4*x*y*(Real.sin (t/2))^2) (rod : z≤16)
    (paid : ∀j : Fin 96,cost≤(slope j:ℝ)*z+2*(charge j:ℝ)) :
    cost+15.875*t-x*y*Real.sin t/2+credit (x^2)+credit (y^2)≤15.402:=by
  let goal:=cost+15.875*t-x*y*Real.sin t/2+credit (x^2)+credit (y^2)≤15.402
  have leaf (r : Box) (loc : Fits r x y t) (yes : accepted r=true) : goal:=by
    obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩,tl,th⟩:=loc
    obtain ⟨a,b,X,Y,low,high,case⟩:=of_decide_eq_true yes
    have a0 : 0≤(r.x:ℝ):=Rat.cast_nonneg.mpr a
    have b0 : 0≤(r.y:ℝ):=Rat.cast_nonneg.mpr b
    have t0 : 0≤(r.t:ℝ):=Rat.cast_nonneg.mpr low
    have t1 : (r.T:ℝ)≤1.2:=by simpa [Rat.cast_ofScientific] using Rat.cast_le (K:=ℝ).mpr high
    have tx:=t0.trans tl
    have prod:=mul_le_mul xl yl b0 (a0.trans xl)
    have leg:=lower_square r ⟨⟨xl,xh⟩,⟨yl,yh⟩,tl,th⟩ a b low high square
    rcases case with cut|⟨i,neg,ok⟩
    · have h : (16:ℝ)<(zLow r:ℝ):=by exact_mod_cast cut
      exact False.elim (not_lt_of_ge rod (h.trans_le leg))
    let j:=planes i
    have bound : cost≤(slope j:ℝ)*(zLow r:ℝ)+2*(charge j:ℝ):=by linarith only [paid j,mul_le_mul_of_nonpos_left leg (Rat.cast_nonpos.mpr neg)]
    have p0:=mul_nonneg a0 b0
    have toQ:=mul_le_mul (xl.trans (xh.trans (Rat.cast_le.mpr X))) (yl.trans (yh.trans (Rat.cast_le.mpr Y))) b0
      (a0.trans (xl.trans (xh.trans (Rat.cast_le.mpr X))))
    have unit : (q:ℝ)*(q:ℝ)≤2*15.875:=by norm_num [q,upperRadiusQ]
    have lip : Real.sin (r.T:ℝ)-Real.sin t≤(r.T:ℝ)-t:=by
      have h:=Real.abs_sin_sub_sin_le (r.T:ℝ) t
      rw [abs_of_nonneg (sub_nonneg.mpr th)] at h
      exact (abs_le.mp h).2
    have endSin:=sine_floor (Rat.cast_nonneg.mp (tx.trans th)) high
    have weighted:=mul_le_mul_of_nonneg_left (show (gridSin r.T:ℝ)-Real.sin t≤(r.T:ℝ)-t by linarith only [lip,endSin]) p0
    have dp:=mul_le_mul_of_nonneg_right (toQ.trans unit) (sub_nonneg.mpr th)
    have sxy:=mul_le_mul_of_nonneg_right prod (Real.sin_nonneg_of_nonneg_of_le_pi tx (by linarith only [th,t1,Real.pi_gt_d2]))
    have rx:=credit_mono (pow_le_pow_left₀ (a0.trans xl) xh 2)
    have ry:=credit_mono (pow_le_pow_left₀ (b0.trans yl) yh 2)
    rw [←Rat.cast_pow,credit_cast] at rx ry
    have rprice : 2*(charge j:ℝ)+(slope j:ℝ)*(zLow r:ℝ)+
        (15.875*(r.T:ℝ)-(r.x:ℝ)*(r.y:ℝ)*(gridSin r.T:ℝ)/2+(creditQ (r.X^2):ℝ)+(creditQ (r.Y^2):ℝ))≤15.402:=by
      dsimp only [outsideCost,j] at ok ⊢
      have hR:=Rat.cast_le (K:=ℝ).mpr ok
      push_cast [Rat.cast_ofScientific] at hR
      exact hR
    dsimp only [goal]
    linarith only [rprice,bound,weighted,dp,sxy,rx,ry]
  have walk (k : ℕ) (r : Box) (loc : Fits r x y t) (yes : visit k r=true) : goal:=by
    induction k generalizing r with
    | zero=>exact leaf r loc yes
    | succ k ih=>
      simp only [visit,Bool.or_eq_true,Bool.and_eq_true] at yes
      rcases yes with accept|⟨l,h⟩
      · exact leaf r loc accept
      rcases B18.Ears.B18Actual.TwoEars.Fan.Double.choose_half r (direction r) loc with lo|hi
      · exact ih _ lo l
      · exact ih _ hi h
  exact walk 32 window fit boxes_checked

end
end DiskCovering.N30.Lower.B17.Rings.FourStep

namespace DiskCovering.N30.Lower.B17.Rings.FourStep
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_triangle sqDist_eq vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N30.Lower.B17.Mothers Mothers.FourStep
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars B18.TwoEars.Fan B18.OriginalEars B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=M.diagram.interiorSites)

def CapCharge (i : Fin P.size) : Prop:=
  let D:=M.diagram;let k:=B18.Planar.B18Actual.RunGeometry.first M P i;let l:=path D k 4
  let a:=point D k 0;let b:=point D k 4;let s:=D.center (P.vertex i)
  15.875*DiskCovering.Geometry.Basic.SignedAngle.value a b+endPrice D k+endPrice D l-15.402+
    area (P.outsideFace (previous P i)) upperRadius+area (P.outsideFace i) upperRadius≤
      (cross a s+cross s b)/(2*upperRadius^2)

theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=17) (i : Fin P.size)
    (four : B18.Planar.B18Actual.RunGeometry.steps M P whole i=4) : CapCharge M P i:=by
  let D:=M.diagram;let k:=B18.Planar.B18Actual.RunGeometry.first M P i;let l:=path D k 4
  let a:=point D k 0;let b:=point D k 4;let s:=D.center (P.vertex i)
  let x:=Mothers.DoubleEarPrice.radius D k;let y:=Mothers.DoubleEarPrice.radius D l;let t:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let z:=side a b;let W:=wedge a b s+area (P.outsideFace (previous P i)) upperRadius+area (P.outsideFace i) upperRadius
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have U : (q:ℝ)=1/upperRadius:=by norm_num [q,upperRadius,upperRadiusQ]
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  let bridge:=four_bridge M P whole (mixed_span_seventeen D hb hm.le hU) i four
  have xx : x=length a/upperRadius:=by change (q:ℝ)*length a=length a/upperRadius;rw [U];ring
  have yy : y=length b/upperRadius:=by change (q:ℝ)*length b=length b/upperRadius;rw [U];ring
  have xl:=B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU k;have yl:=B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU l
  change (q:ℝ)-1≤length a/upperRadius ∧ length a/upperRadius≤(q:ℝ) at xl
  change (q:ℝ)-1≤length b/upperRadius ∧ length b/upperRadius≤(q:ℝ) at yl
  rw [←xx] at xl
  rw [←yy] at yl
  have cap:=endpoint_angle D bridge hU
  change |t|<6/5 at cap
  have square : z=(x-y)^2+4*x*y*(Real.sin (t/2))^2:=by
    change sqDist a b/upperRadius^2=_
    rw [xx,yy,sqDist_eq,←length_sq,←length_sq,DiskCovering.Geometry.Basic.SignedAngle.gram_value]
    change (length a^2+length b^2-2*(length a*length b*Real.cos t))/upperRadius^2=_
    rw [show Real.cos t=1-2*Real.sin (t/2)^2 by
      have h : Real.cos t=2*Real.cos (t/2)^2-1:=by
        convert Real.cos_two_mul (t/2) using 1; ring_nf
      linarith only [h,Real.sin_sq_add_cos_sq (t/2)]]
    field_simp [u.ne']; ring
  have rodLen {u v : Fin D.m} (adj : VoronoiAdjacent D.center u v) :
      length (vsub (D.center u) (D.center v))≤2*D.rho:=by
    obtain ⟨_,w,a,b⟩:=adj
    exact Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (cell_distance_le D.covering a) (cell_distance_le D.covering b)
  have left:=rodLen bridge.left;have right:=rodLen bridge.right
  change length (vsub a s)≤2*D.rho at left
  change length (vsub s b)≤2*D.rho at right
  have reach:=length_vsub_triangle a s b
  have sq:=pow_le_pow_left₀ (length_nonneg _) (show length (vsub a b)≤4*upperRadius by linarith only [reach,left,right,hU]) 2
  rw [length_sq] at sq
  have lengthBound : z≤16:=(div_le_iff₀ (sq_pos_of_pos u)).mpr (by change sqDist a b≤(4*upperRadius)^2 at sq;linarith only [sq])
  have all (j : Fin 96) : W≤(slope j:ℝ)*z+2*(charge j:ℝ):=by
    simpa only [W,z,a,b,s,k,slope,Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_ofNat] using paid M P whole hm hb i four j
  have areaId : cross a b/(2*upperRadius^2)=x*y*Real.sin t/2:=by
    rw [xx,yy,DiskCovering.Geometry.Basic.SignedAngle.cross_value];dsimp only [t];field_simp [u.ne']
  have bill : W+15.875*t-x*y*Real.sin t/2+credit (x^2)+credit (y^2)≤15.402:=by
    rcases le_total 0 t with h|h
    · apply scalar _ square lengthBound all
      dsimp only [B18.Ears.B18Actual.TwoEars.Fan.Double.Fits,window]
      push_cast
      exact ⟨xl,yl,h,by linarith only [le_abs_self t,cap]⟩
    have baseline:=all 47
    have flat : slope 47=0 ∧ charge 47≤2.152:=by decide +kernel
    simp only [flat.1,Rat.cast_zero,zero_mul,zero_add] at baseline
    have fee : (charge 47:ℝ)≤2.152:=by simpa [Rat.cast_ofScientific] using Rat.cast_le (K:=ℝ).mpr flat.2
    have f0 : (0:ℝ)≤(q:ℝ)-1:=by norm_num [q,upperRadiusQ]
    have prod:=mul_nonneg (f0.trans xl.1) (f0.trans yl.1)
    have top:=(mul_le_mul xl.2 yl.2 (f0.trans yl.1) (by norm_num [q,upperRadiusQ])).trans
      (show (q:ℝ)*(q:ℝ)≤2*15.875 by norm_num [q,upperRadiusQ])
    have sin:=mul_le_mul_of_nonneg_left (Real.le_sin h) prod
    have tilt:=mul_le_mul_of_nonpos_right top h
    have leftTax : credit (x^2)≤2.5125:=min_le_left _ _
    have rightTax : credit (y^2)≤2.5125:=min_le_left _ _
    linarith only [baseline,fee,sin,tilt,leftTax,rightTax]
  change 15.875*t+credit (x^2)+credit (y^2)-15.402+_+_≤_
  rw [←areaId] at bill
  dsimp only [W,wedge] at bill
  simp only [sub_div,add_div] at bill ⊢
  linarith only [bill]

end
end DiskCovering.N30.Lower.B17.Rings.FourStep
