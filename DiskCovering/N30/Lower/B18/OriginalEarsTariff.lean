module

public import DiskCovering.N30.Lower.B18.OriginalEarsExit
public import DiskCovering.N30.Lower.Classification.OwnerTriangle
public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices
meta import DiskCovering.N30.Lower.B18.OriginalEarsExit
meta import DiskCovering.N30.Lower.Classification.OwnerTriangle
meta import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Prices

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg vsub)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi B16.StarAngleSupport Classification.B17Profile.Switch.SeventeenProfile
open scoped BigOperators
noncomputable section

def sheet : Classification.B17Profile.Switch.SeventeenProfile.Tariff := ⟨9.12,2.0882,0.4⟩

theorem ordinary_checked :
    Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=sheet) 30 true ⟨0,32768,0,32768⟩=true := by native_decide

theorem shell_bound (x : ℝ) (hx : x∈Set.Icc 0 Real.pi) :
    faceSupport x-0.4*x≤0.9104 := by
  have H:=B16.StarAngleSupport.check_sound (k:=-0.4) (cap:=0.9104) 18 (a:=0) (b:=3.142)
    (by native_decide) (x:=x) (by norm_num;exact ⟨hx.1,by linarith only [hx.2,Real.pi_lt_d6]⟩)
  norm_num at H
  linarith only [H]

/-- The upper angle endpoint is used for the acute term and the lower one for
the supplementary angle. Both chord capacities retain the same real length. -/
structure ChordBill where
  lin : ℚ
  quad : ℚ
  angle : ℚ
  cap : ℚ

def endpoint (w l u : ℚ) := if 0≤w then w*u else w*l

private theorem endpoint_le {w l u : ℚ} {x : ℝ} (h : (l:ℝ)≤x ∧ x≤(u:ℝ)) : (w:ℝ)*x≤(endpoint w l u:ℝ):=by
  by_cases non : 0≤w
  · rw [endpoint,ite_eq_left non,Rat.cast_mul];exact mul_le_mul_of_nonneg_left h.2 (Rat.cast_nonneg.mpr non)
  · rw [endpoint,ite_eq_right non,Rat.cast_mul];exact mul_le_mul_of_nonpos_left h.1 (Rat.cast_nonpos.mpr (le_of_not_ge non))

def cutLeaf (c : ChordBill) (a b : ℕ) : Prop :=
  let d:=Classification.B17Profile.Switch.SeventeenProfile.Grid.sinHiAt true b
  let credit:=c.lin*d+c.quad*d^2
  credit+d*(1+Classification.B17Profile.Switch.SeventeenProfile.Grid.cosHiAt true a)+endpoint c.angle (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true a) (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true b)≤c.cap ∧
    credit+d*(1-Classification.B17Profile.Switch.SeventeenProfile.Grid.cosLoAt true b)+endpoint c.angle (3.141592-Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true b) (3.141593-Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true a)≤c.cap

instance (c : ChordBill) (a b : ℕ) : Decidable (cutLeaf c a b):=by unfold cutLeaf;infer_instance

def cutTree (c : ChordBill) : ℕ→ℕ→ℕ→Bool
  | 0,a,b => decide (cutLeaf c a b)
  | k+1,a,b => if cutLeaf c a b then true else
      cutTree c k a ((a+b)/2) && cutTree c k ((a+b)/2) b

def quadrilateralBill : ChordBill := ⟨1.714,0,0.4,3.405⟩

private theorem cut_checked : cutTree quadrilateralBill 15 0 32768=true:=by native_decide

theorem chord_support (c : ChordBill) (non : 0≤c.lin ∧ 0≤c.quad)
    (checked : cutTree c 15 0 32768=true) {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    (c.lin:ℝ)*d+(c.quad:ℝ)*d^2+chordCapacity (c.angle:ℝ) d≤(c.cap:ℝ) := by
  let x:=Real.arcsin d
  have xr : x∈Set.Icc 0 (Real.pi/2):=⟨Real.arcsin_nonneg.mpr lo,Real.arcsin_le_pi_div_two _⟩
  have sx : Real.sin x=d:=Real.sin_arcsin (by linarith) hi
  have cx : Real.cos x=Real.sqrt (1-d^2):=Real.cos_arcsin d
  let goal:=(c.lin:ℝ)*d+(c.quad:ℝ)*d^2+chordCapacity (c.angle:ℝ) d≤(c.cap:ℝ)
  have leaf {a b : ℕ} (ha : a≤32768) (hb : b≤32768)
      (low : (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true a:ℝ)≤x) (up : x≤(Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true b:ℝ))
      (h : cutLeaf c a b) : goal:=by
    obtain ⟨_,hs,cmin,cmax⟩:=Classification.B17Profile.Switch.SeventeenProfile.Grid.enclosesAt true ha hb xr low up
    rw [sx] at hs
    have A:=mul_le_mul hs (add_le_add_left cmax 1) (by linarith only [Real.neg_one_le_cos x]) (lo.trans hs)
    have B:=mul_le_mul hs (sub_le_sub_left cmin 1) (by linarith only [Real.cos_le_one x]) (lo.trans hs)
    have l₁:=mul_le_mul_of_nonneg_left hs (Rat.cast_nonneg.mpr non.1)
    have l₂:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo hs 2) (Rat.cast_nonneg.mpr non.2)
    have a₁:=endpoint_le (w:=c.angle) ⟨low,up⟩
    have ar : (((3.141592-Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true b):ℚ):ℝ)≤Real.pi-x ∧
        Real.pi-x≤(((3.141593-Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true a):ℚ):ℝ):=by
      push_cast;constructor <;> linarith only [Real.pi_gt_d6,Real.pi_lt_d6,low,up]
    have a₂:=endpoint_le (w:=c.angle) ar
    obtain ⟨l,r⟩:=h
    let D:ℝ:=Classification.B17Profile.Switch.SeventeenProfile.Grid.sinHiAt true b
    have L : (c.lin:ℝ)*D+(c.quad:ℝ)*D^2+D*(1+(Classification.B17Profile.Switch.SeventeenProfile.Grid.cosHiAt true a:ℝ))+(endpoint c.angle (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true a) (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true b):ℝ)≤(c.cap:ℝ):=by
      dsimp only [D]; exact_mod_cast l
    have U : (c.lin:ℝ)*D+(c.quad:ℝ)*D^2+D*(1-(Classification.B17Profile.Switch.SeventeenProfile.Grid.cosLoAt true b:ℝ))+(endpoint c.angle (3.141592-Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true b) (3.141593-Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true a):ℝ)≤(c.cap:ℝ):=by
      dsimp only [D]; exact_mod_cast r
    dsimp only [D] at L U
    have left : d*(1+Real.cos x)+(c.angle:ℝ)*x≤(c.cap:ℝ)-((c.lin:ℝ)*d+(c.quad:ℝ)*d^2):=by linarith only [A,L,l₁,l₂,a₁]
    have right : d*(1-Real.cos x)+(c.angle:ℝ)*(Real.pi-x)≤(c.cap:ℝ)-((c.lin:ℝ)*d+(c.quad:ℝ)*d^2):=by linarith only [B,U,l₁,l₂,a₂]
    have cap:=max_le left right
    dsimp only [goal]
    rw [chordCapacity,←cx]
    linarith only [cap]
  have rule (k : ℕ) (a b : ℕ) (ha : a≤32768) (hb : b≤32768) (yes : cutTree c k a b=true)
      (low : (Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true a:ℝ)≤x) (up : x≤(Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true b:ℝ)) : goal:=by
    induction k generalizing a b with
    | zero=>exact leaf ha hb low up (of_decide_eq_true yes)
    | succ k ih=>
      by_cases ok : cutLeaf c a b
      · exact leaf ha hb low up ok
      · simp only [cutTree,ite_eq_right ok,Bool.and_eq_true] at yes
        by_cases split : x≤(Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt true ((a+b)/2):ℝ)
        · exact ih a _ ha (by omega) yes.1 low split
        · exact ih _ b (by omega) hb yes.2 (le_of_not_ge split) up
  exact rule 15 0 32768 (by decide) le_rfl checked (by simpa [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt] using xr.1)
    (by norm_num [Classification.B17Profile.Switch.SeventeenProfile.Grid.radAt]; linarith only [xr.2,Real.pi_lt_d6])

private theorem cut_support {d : ℝ} (lo : 0≤d) (hi : d≤1) :
    1.714*d+chordCapacity 0.4 d≤3.405:=by
  simpa [quadrilateralBill] using chord_support quadrilateralBill (by norm_num [quadrilateralBill]) cut_checked lo hi

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ordinary_bill (hU : D.rho<upperRadius) (i : Fin D.B) :
    9.12*edgeTurn D i-2.0882≤edgeCross D i/(2*upperRadius^2)-chordCapacity 0.4 (Classification.B17Profile.Switch.SeventeenProfile.chord D i) := by
  simpa only [sheet, Rat.cast_ofScientific, edgeTurn, edgeCross, Classification.B17Profile.Switch.SeventeenProfile.chord] using Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true sheet (by norm_num [sheet]) (by norm_num [sheet]) ordinary_checked (Classification.B17Profile.Switch.SeventeenProfile.physical D i hU).some

abbrev chordSize (i : Fin D.B) :=
  length (vsub (point D i 0) (point D i 3))/(2*upperRadius)

theorem cut_bill (hb : D.B=18) (hU : D.rho<upperRadius) {i : Fin D.B} (P : TripleChord D i)
    {f : D.Face} (fa : vertex D i 0∈f.val) (fb : vertex D i 3∈f.val) :
    9.12*(∑ o∈steps D i 3,edgeTurn D o)-3.405 ≤
      cross (point D i 0) (point D i 3)/(2*upperRadius^2)-chordCapacity 0.4 (chordSize D i) := by
  let a:=point D i 0
  let b:=point D i 3
  let t:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let d:=chordSize D i
  have turn:=Classification.OwnerChord.turn_eq D (by decide) (by omega) hU P
  have t0 : 0≤t:=by dsimp only [t,a,b]; rw [←turn]; exact Finset.sum_nonneg (fun j _=>(Classification.OwnerEdgeGeometry.edge_bounds D hU j).1)
  have th : t≤0.5654:=(le_abs_self t).trans (outer_chord_gap D hU P).le
  have e : t=DiskCovering.Geometry.Basic.VectorAngle.angle a b:=(abs_of_nonneg t0).symm.trans (DiskCovering.Geometry.Basic.SignedAngle.abs_value a b)
  have far (j : Fin D.B) : 1-upperRadius≤length (D.center (O D j)):=
    (sub_le_sub_left hU.le 1).trans (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary _))
  have af : 1-upperRadius≤length a:=far _
  have bf : 1-upperRadius≤length b:=far _
  have m0 : 0<1-upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have cr:=Classification.EightRim.chord (p:=a) (q:=b) (m0.trans_le af)
  rw [←e] at cr
  have linear (x u : ℝ) (x0 : 0≤x) (xu : x≤u) : (1-u^2/6)*x≤Real.sin x:=by
    have h:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x0 xu 2) x0
    nlinarith only [h,Real.sin_ge_sub_cube x0]
  have half:=linear (t/2) (0.5654/2) (by linarith only [t0]) (by linarith only [th])
  have half0 : 0≤(1-(0.5654/2:ℝ)^2/6)*(t/2):=mul_nonneg (by norm_num) (by linarith only [t0])
  have halfPay:=(mul_le_mul (show 2*(1-upperRadius)≤length a+length b by linarith only [af,bf])
    half half0 (add_nonneg (length_nonneg _) (length_nonneg _))).trans cr
  have value:=mul_le_mul (mul_le_mul af bf m0.le (length_nonneg a)) (linear t 0.5654 t0 th)
    (mul_nonneg (by norm_num : (0:ℝ)≤1-0.5654^2/6) t0) (mul_nonneg (length_nonneg _) (length_nonneg _))
  change _≤length a*length b*Real.sin (DiskCovering.Geometry.Basic.SignedAngle.value a b) at value
  rw [←DiskCovering.Geometry.Basic.SignedAngle.cross_value] at value
  have d0 : 0≤d:=div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ])
  have endpoint:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f fa) (D.witness_rods f fb)
  change length (vsub a b)≤2*D.rho at endpoint
  have d1 : d≤1:=(div_le_one (by norm_num [upperRadius,upperRadiusQ])).mpr (by change length (vsub a b)≤2*upperRadius;linarith only [endpoint,hU])
  have line := cut_support d0 d1
  have identity : length (vsub a b)=d*(2*upperRadius):=by
    dsimp only [d,chordSize,a,b];field_simp [(by norm_num [upperRadius,upperRadiusQ] : upperRadius≠0)]
  rw [identity] at halfPay
  rw [turn]
  change 9.12*t-3.405≤cross a b/(2*upperRadius^2)-chordCapacity 0.4 d
  norm_num [upperRadius,upperRadiusQ] at halfPay value ⊢
  linarith only [line,halfPay,value,d0]

end
end DiskCovering.N30.Lower.B18.OriginalEars
