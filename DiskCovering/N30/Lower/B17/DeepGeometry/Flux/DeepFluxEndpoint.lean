module

public import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepPrice
public import DiskCovering.N30.Lower.B17.Mothers.OneEarPlanes
meta import DiskCovering.N30.Lower.B17.Rings.FourStep.FourStepPrice
meta import DiskCovering.N30.Lower.B17.Mothers.OneEarPlanes

public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.OneEar
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Mothers.OneEar
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars B18.TwoEars.Fan B18.OriginalEars
noncomputable section

def unitsQ (s : ℚ):ℕ:=⌊s*1000000000000⌋.toNat.sqrt
def unitsR (s : ℝ):ℕ:=⌊s*1000000000000⌋.toNat.sqrt
def fee (s : ℝ):=1.13*min 0.75 (max 0 ((unitsR s:ℝ)/1000000-((q:ℝ)-1)))
def feeQ (s : ℚ):ℚ:=1.13*min 0.75 (max 0 ((unitsQ s:ℚ)/1000000-(q-1)))

theorem fee_cast (x : ℚ) : fee (x:ℝ)=(feeQ x:ℝ):=by
  have same : unitsR (x:ℝ)=unitsQ x:=by
    simp only [unitsR,unitsQ,show (x:ℝ)*1000000000000=((x*1000000000000:ℚ):ℝ) by push_cast;rfl,Rat.floor_cast]
  simp [fee,feeQ,same]

theorem fee_mono : Monotone fee:=by
  intro x y h
  have u : unitsR x≤unitsR y:=Nat.sqrt_le_sqrt (Int.toNat_le_toNat (Int.floor_mono
    (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ)≤1000000000000))))
  unfold fee
  exact mul_le_mul_of_nonneg_left (min_le_min_left _ (max_le_max_left _ (sub_le_sub_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr u) (by norm_num)) _))) (by norm_num)

def plain : Tariff:=⟨9.62,2.4052,0.54⟩
def shared : Tariff:=⟨9.62,2.1224,0.54⟩
theorem base_checked : checkAt (fine:=true) (t:=plain) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide
theorem shared_checked : B18.TwoEars.Endpoints.RadiusCredit.tree (t:=shared) false (fun s=> -feeQ s) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
def ownerFee (i : Fin D.B):=fee ((Mothers.DoubleEarPrice.radius D i)^2)

theorem ordinary_bill (D : RadialStrictVoronoiCover n Root.radius) (j : Fin D.B) :
    9.62*edgeTurn D j-2.4052≤edgeCross D j/(2*upperRadius^2)-chordCapacity 0.54 (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
  have h:=affine_at_check true plain (by norm_num [plain]) (by norm_num [plain]) base_checked (Classification.B17Profile.Switch.SeventeenProfile.physical D j (D.rho_lt.trans radius_lt_upperRadius)).some
  dsimp only [edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord]
  simpa only [plain,Rat.cast_ofScientific] using h

theorem neighbor_bill (D : RadialStrictVoronoiCover n Root.radius) (j z : Fin D.B) (side : z=j ∨ z=N D j) :
    9.62*edgeTurn D j-2.1224-ownerFee D z≤edgeCross D j/(2*upperRadius^2)-chordCapacity 0.54 (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
  obtain ⟨S,A,B,_⟩:=located_pair D j (D.rho_lt.trans radius_lt_upperRadius)
  have h:=B18.TwoEars.Endpoints.RadiusCredit.certificate false (t:=shared) (fun s=> -feeQ s) (fun s=> -fee s)
    (fun _ _ h=>neg_le_neg (fee_mono h)) (fun x=>by rw [fee_cast,Rat.cast_neg])
    (by norm_num [shared]) (by norm_num [shared]) shared_checked S
  have lower : S.floorRadius≤(Mothers.DoubleEarPrice.radius D z)^2:=by
    rw [Mothers.DoubleEarPrice.radius,mul_pow,length_sq]
    rcases side with rfl|rfl;exact A;exact B
  norm_num only [shared,Bool.false_eq_true,ite_false,add_zero,Rat.cast_ofScientific] at h
  dsimp only [edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord]
  norm_num only [Rat.cast_ofScientific]
  unfold ownerFee
  linarith only [h,fee_mono lower]

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.OneEar

namespace DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.OneEar
open Root (upperRadiusQ)
open Mothers.OneEar
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile B18.TwoEars.Fan
open B18.Ears.B18Actual.TwoEars.Fan.Double (Box Fits)
open Rings.FourStep (gridSin zLow)
noncomputable section

def footLow (r : Box):=(q-(r.X+r.Y)/2)^2+4*q*(min r.x r.y)*(gridSin (max 0 (r.t/4-0.11)))^2
def turnCost (r : Box) (t : ℚ):=9.62*t-r.x*r.y*gridSin t/2
def plateau (r : Box):=max (turnCost r r.t) (turnCost r r.T)+feeQ (r.X^2)+feeQ (r.Y^2)
def paid (r : Box) : Bool:=decide (0≤r.x ∧ 0≤r.y ∧ r.X≤q ∧ r.Y≤q ∧ 0≤r.t ∧ r.T≤0.5654 ∧
  (1<footLow r ∨ 4<zLow r ∨ ∃i : Fin 8,plateau r+(price i).cap-(price i).quad*zLow r/4≤3.865))
def axis (r : Box):Fin 3:=if 7*(r.T-r.t)≥max (r.X-r.x) (r.Y-r.y) then 0 else if r.X-r.x≥r.Y-r.y then 2 else 1
def inspect : ℕ→Box→Bool
  | 0,r=>paid r
  | n+1,r=>paid r || (inspect n (r.children (axis r)).1 && inspect n (r.children (axis r)).2)
def polar : Box:=⟨q-1,q,q-1,q,0,0.5654⟩

theorem polar_checked : inspect 36 polar=true:=by native_decide

theorem turn_upper {r : Box} {x y t : ℝ} (fit : Fits r x y t) (rx : 0≤r.x) (ry : 0≤r.y)
    (a : 0≤r.t) (b : r.T≤0.5654) :
    9.62*t-x*y*Real.sin t/2≤(max (turnCost r r.t) (turnCost r r.T):ℚ):=by
  obtain ⟨⟨xl,_⟩,⟨yl,_⟩,l,u⟩:=fit
  have aa : (0:ℝ)≤(r.t:ℝ):=Rat.cast_nonneg.mpr a
  have bb : (r.T:ℝ)≤0.5654:=by simpa only [Rat.cast_ofScientific] using Rat.cast_le (K:=ℝ).mpr b
  have L : (r.t:ℝ)∈Set.Icc 0 Real.pi:=⟨aa,by linarith only [l,u,bb,Real.pi_gt_d2]⟩
  have U : (r.T:ℝ)∈Set.Icc 0 Real.pi:=⟨aa.trans (l.trans u),by linarith only [bb,Real.pi_gt_d2]⟩
  let k:=(r.x:ℝ)*(r.y:ℝ)/2
  have k0 : 0≤k:=div_nonneg (mul_nonneg (Rat.cast_nonneg.mpr rx) (Rat.cast_nonneg.mpr ry)) (by norm_num)
  have f : ConvexOn ℝ (Set.Icc 0 Real.pi) (fun t : ℝ=>9.62*t-k*Real.sin t):=
    (ConvexOn.smul (by norm_num : (0:ℝ)≤9.62) (convexOn_id (convex_Icc _ _))).sub
      (ConcaveOn.smul k0 strictConcaveOn_sin_Icc.concaveOn)
  have line:=f.le_max_of_mem_Icc L U (show t∈Set.Icc (r.t:ℝ) (r.T:ℝ) from ⟨l,u⟩)
  have side (s : ℚ) (low : 0≤s) (high : s≤1.2) :
      9.62*(s:ℝ)-k*Real.sin (s:ℝ)≤(turnCost r s:ℝ):=by
    have h:=mul_le_mul_of_nonneg_left (Rings.FourStep.sine_floor low high) k0
    dsimp only [turnCost,k] at h ⊢
    push_cast
    linarith only [h]
  have prod:=mul_le_mul xl yl (Rat.cast_nonneg.mpr ry) ((Rat.cast_nonneg.mpr rx).trans xl)
  have more:=mul_le_mul_of_nonneg_right prod (Real.sin_nonneg_of_nonneg_of_le_pi (aa.trans l) (u.trans U.2))
  have low:=Rat.cast_le.mp (l.trans u)
  have both:=max_le_max (side r.t a (by linarith only [low,b])) (side r.T (a.trans low) (by linarith only [b]))
  rw [Rat.cast_max]
  dsimp only [k] at line both
  linarith only [line.trans both,more]

theorem foot_lower {r : Box} {x y t h : ℝ} (fit : Fits r x y t)
    (rx : 0≤r.x) (ry : 0≤r.y) (X : r.X≤q) (Y : r.Y≤q) (_a : 0≤r.t) (b : r.T≤0.5654)
    (middle : min x y≤h ∧ h≤(x+y)/2) :
    (footLow r:ℝ)≤((q:ℝ)-h)^2+4*(q:ℝ)*h*Real.sin (max 0 (t/4-0.11))^2:=by
  obtain ⟨⟨xl,xh⟩,⟨yl,yh⟩,l,u⟩:=fit
  have QX : (r.X:ℝ)≤(q:ℝ):=Rat.cast_le.mpr X
  have QY : (r.Y:ℝ)≤(q:ℝ):=Rat.cast_le.mpr Y
  have B : (r.T:ℝ)≤0.5654:=by simpa only [Rat.cast_ofScientific] using Rat.cast_le (K:=ℝ).mpr b
  have g0 : 0≤(q:ℝ)-((r.X:ℝ)+(r.Y:ℝ))/2:=by linarith only [QX,QY]
  have gap:=pow_le_pow_left₀ g0 (show (q:ℝ)-((r.X:ℝ)+(r.Y:ℝ))/2≤(q:ℝ)-h by linarith only [xh,yh,middle.2]) 2
  let v:=max 0 (r.t/4-0.11)
  let w:=max 0 (t/4-0.11)
  have vw : (v:ℝ)≤w:=by dsimp only [v,w];push_cast;exact max_le_max_left _ (by linarith only [l])
  have small : w≤1.2:=max_le (by norm_num) (by linarith only [u,B])
  have low : 0≤v:=le_max_left _ _
  have near:=Rings.FourStep.sine_floor low (show v≤1.2 by exact Rat.cast_le.mp (by simpa only [Rat.cast_ofScientific] using vw.trans small))
  have hsin:=near.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by have h : (0:ℝ)≤(v:ℝ):=Rat.cast_nonneg.mpr low;linarith only [h,Real.pi_pos])
    (by linarith only [small,Real.pi_gt_d2]) vw)
  have square:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _) : 0≤(gridSin v:ℝ)) hsin 2
  have min0:=le_min (Rat.cast_nonneg.mpr rx : (0:ℝ)≤(r.x:ℝ)) (Rat.cast_nonneg.mpr ry : (0:ℝ)≤(r.y:ℝ))
  have mh:=(min_le_min xl yl).trans middle.1
  have mul:=mul_le_mul mh square (sq_nonneg _) (min0.trans mh)
  have weighted:=mul_le_mul_of_nonneg_left mul (by norm_num [q,upperRadiusQ] : (0:ℝ)≤4*(q:ℝ))
  change (footLow r:ℝ)≤((q:ℝ)-h)^2+4*(q:ℝ)*h*Real.sin w^2
  dsimp only [footLow];push_cast
  change _+4*(q:ℝ)*min (r.x:ℝ) (r.y:ℝ)*(gridSin v:ℝ)^2≤_
  linarith only [gap,weighted]

end
end DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux.OneEar
