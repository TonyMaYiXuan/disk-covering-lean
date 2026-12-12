module

public import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N30.Lower.B16.OneDeep.Arc
public import DiskCovering.N30.Lower.B18.Ears.Double
meta import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.N30.Lower.B16.OneDeep.Arc
meta import DiskCovering.N30.Lower.B18.Ears.Double

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

theorem cut_checked : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree 0.528 0.08 0.198 0.1535 3.1376 32 true 0 3.1416 0 3.1416=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def cutBill (f : Subscribers D) (s : Fin D.m) (c j : Fin D.B):=
  area f.val upperRadius+0.528*sector D (Q D) f.val+0.08*angleAt (O D c) f.val+
    0.198*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (O D j) (O D c)+0.1535*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (O D c) s

theorem cut (hU : D.rho<upperRadius) {f : Subscribers D} (s : Fin D.m) {c j : Fin D.B}
    (eq : f.val.val∩Q D={s}) (ne : O D c≠O D j) (cm : O D c∈f.val.val) (jm : O D j∈f.val.val) :
    cutBill D f s c j≤3.1376:=by
  apply DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.original_legs D 0.528 0.08 0.198 0.1535 3.1376 (by norm_num) (by norm_num) _ hU eq ne cm jm
  intro x y px py total
  have z:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.supported 0.528 0.08 0.198 0.1535 3.1376 (by norm_num) (by norm_num) (by norm_num) cut_checked px py total
  simpa only [Rat.cast_ofScientific] using z

def Foot (x a : ℝ):=0≤a ∧ a≤0.22 ∧ ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-x)^2+0.9958*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*x*a^2≤1

theorem foot_of_phase (k : Fin D.B) (t : ℝ) (sign : 0<length (D.center (O D k))) (cap : |t|≤0.22)
    (phy : (length (D.center (O D k)))^2+1-upperRadius^2≤2*length (D.center (O D k))*Real.cos t) :
    Foot (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D k) |t|:=by
  have c:=B16.OneDeep.quadratic_cos (abs_nonneg t) cap
  rw [Real.cos_abs] at c
  have T:=mul_le_mul_of_nonneg_left c (show 0≤2*length (D.center (O D k)) by linarith only [sign])
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have qq : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]
  refine ⟨abs_nonneg _,cap,?_⟩
  rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius,qq]
  have raw : (1-length (D.center (O D k)))^2+0.9958*length (D.center (O D k))*|t|^2≤upperRadius^2:=by
    linarith only [phy,T]
  calc
    _=((1-length (D.center (O D k)))^2+0.9958*length (D.center (O D k))*|t|^2)/upperRadius^2:=by ring
    _≤1:=(div_le_one (sq_pos_of_pos U)).mpr raw

theorem footprints (hU : D.rho<upperRadius) (i : Fin D.B) :
    ∃a b : ℝ,Foot (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D i) a ∧ Foot (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D (N D (N D i))) b ∧
      edgeTurn D i+edgeTurn D (N D i)≤a+b+0.44:=by
  obtain ⟨α,β,first,a0,_,ua,ub,pa,_⟩:=switch_phases D hU i
  obtain ⟨γ,δ,last,_,b0,ug,ud,_,pd⟩:=switch_phases D hU (N D i)
  refine ⟨|α|,|δ|,foot_of_phase D i α a0 (by norm_num at ua ⊢;exact ua) pa,foot_of_phase D _ δ b0 (by norm_num at ud ⊢;exact ud) pd,?_⟩
  change DiskCovering.Geometry.Basic.SignedAngle.value _ _+DiskCovering.Geometry.Basic.SignedAngle.value _ _≤_
  rw [first,last]
  linarith only [(abs_le.mp ub).2,(abs_le.mp ug).1,neg_le_abs α,le_abs_self δ]

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length_nonneg length_sq sqNorm)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open scoped BigOperators
noncomputable section

abbrev RangeIndex:=Fin 47
def lower (i : RangeIndex):ℚ:=if i.val=0 then Classification.B17Profile.Switch.SeventeenProfile.q-1 else (358+(i.val:ℚ))/100
def upper (i : RangeIndex):ℚ:=if i.val=46 then Classification.B17Profile.Switch.SeventeenProfile.q else (359+(i.val:ℚ))/100

def offsetUnitsArr : Array ℕ := #[18344,18581,18726,18835,18921,18993,19053,19124,19242,19351,
  19452,19546,19633,19714,19789,19859,19925,19986,20044,20097,
  20147,20193,20236,20276,20313,20348,20379,20408,20435,20460,
  20482,20502,20520,20536,20551,20563,20574,20583,20590,20596,
  20600,20603,20604,20605,20605,20605,20605]
theorem offsetUnitsArr_size : offsetUnitsArr.size = 47 := rfl

def offset (i : RangeIndex) : ℚ:=
  (offsetUnitsArr[i.val]'(by rw [offsetUnitsArr_size]; exact i.isLt) : ℚ)/10000
def edgeRate (i : RangeIndex):Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨8.76,offset i,0.528⟩

theorem outer_checked : ∀i : RangeIndex,clipped (upper i) 30 true (⟨0,32768,0,32768⟩ : Strip (edgeRate i) true)=true:=by
  native_decide

theorem locate {x : ℝ} (lo : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤x) (hi : x≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) :
    ∃i : RangeIndex,(lower i:ℝ)≤x ∧ x≤(upper i:ℝ):=by
  have visit (k : ℕ) (small : k<47) (right : x≤(upper ⟨k,small⟩:ℝ)) : ∃i : RangeIndex,(lower i:ℝ)≤x ∧ x≤(upper i:ℝ):=by
    induction k with
    | zero=>exact ⟨0,by simpa [lower] using lo,right⟩
    | succ k ih=>
      have prev : k<47:=by omega
      by_cases left : x≤(upper ⟨k,prev⟩:ℝ)
      · exact ih prev left
      have a : k≠46:=by omega
      have eq : lower ⟨k+1,small⟩=upper ⟨k,prev⟩:=by simp [lower,upper,a];ring
      exact ⟨⟨k+1,small⟩,by rw [eq];exact le_of_not_ge left,right⟩
  exact visit 46 (by decide) (by simpa [upper] using hi)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ordinary (hU : D.rho<upperRadius) (i : Fin D.B) (j : RangeIndex) {z : Fin D.B}
    (side : z=i ∨ z=N D i) (hi : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D z≤(upper j:ℝ)) :
    8.76*edgeTurn D i-(offset j:ℝ)≤edgeCross D i/(2*upperRadius^2)-chordCapacity 0.528 (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  obtain ⟨S,L,H,_⟩:=located_pair D i hU
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have norm : (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D z)^2=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2*sqNorm (D.center (O D z)):=by
    rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius,div_pow,length_sq,show (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]]
    ring
  have sq : (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D z)^2≤(upper j:ℝ)^2:=pow_le_pow_left₀ (by rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius];exact div_nonneg (length_nonneg _) ur.le) hi 2
  rw [norm] at sq
  have cap : S.floorRadius≤(upper j:ℝ)^2:=by rcases side with rfl|rfl;exact L.trans sq;exact H.trans sq
  have fee:=ordinary_at (t:=edgeRate j) S cap (by norm_num [edgeRate]) (by norm_num [edgeRate]) (outer_checked j)
  change ((8.76:ℚ):ℝ)*edgeTurn D i-(offset j:ℝ)≤edgeCross D i/(2*upperRadius^2)-chordCapacity ((0.528:ℚ):ℝ) (Classification.B17Profile.Switch.SeventeenProfile.chord D i) at fee
  simpa only [Rat.cast_ofScientific] using fee

theorem baseline (hU : D.rho<upperRadius) (i : Fin D.B) :
    8.76*edgeTurn D i-2.0605≤edgeCross D i/(2*upperRadius^2)-chordCapacity 0.528 (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  have hi:=(DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU i).2
  have val : offset 46=2.0605:=by decide +kernel
  have p:=ordinary D hU i 46 (z:=i) (Or.inl rfl) (by simpa [upper] using hi)
  rw [val,Rat.cast_ofScientific] at p
  exact p

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
open Root (radius upperRadiusQ)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double (Box)
noncomputable section

def footSq (l u : ℚ):=(1-(Classification.B17Profile.Switch.SeventeenProfile.q-u)^2)/(0.9958*Classification.B17Profile.Switch.SeventeenProfile.q*l)

theorem foot_sq {x a : ℝ} (P : Foot x a) {l u : ℚ} (l0 : 0<l) (uQ : u≤Classification.B17Profile.Switch.SeventeenProfile.q)
    (low : (l:ℝ)≤x) (hi : x≤(u:ℝ)) : a^2≤(footSq l u:ℝ):=by
  have q0 : (0:ℝ)<(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  have L : (0:ℝ)<(l:ℝ):=Rat.cast_pos.mpr l0
  have U : (u:ℝ)≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=Rat.cast_le.mpr uQ
  have radius:=pow_le_pow_left₀ (sub_nonneg.mpr U) (sub_le_sub_left hi (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)) 2
  have xcap:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low (show 0≤0.9958*(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ) by positivity)) (sq_nonneg a)
  dsimp only [footSq];push_cast
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [P.2.2,radius,xcap]

def footMiss (r : Box):Prop:=
  let x:=footSq r.x r.X;let y:=footSq r.y r.Y;let s:=(r.t-0.44)^2-x-y
  0.44<r.t ∧ 0<s ∧ 4*x*y<s^2

instance (r : Box) : Decidable (footMiss r):=by unfold footMiss;infer_instance

def rest (r : Box) (j : RangeIndex):=
  -2.439+8.76*r.T+offset j-r.x*r.y*loSin r.t r.T/2-0.198*r.leg
def required (r : Box) (j : RangeIndex):=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.ceil5 (rest r j/0.08)
def ok (r : Box) (j : RangeIndex):Bool:=
  let h:=required r j
  decide (0<r.x ∧ 0<r.y ∧ r.X≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ r.Y≤Classification.B17Profile.Switch.SeventeenProfile.q ∧ |mid r.t r.T|≤7 ∧ |mid (r.t/2) (r.T/2)|≤7 ∧
    (4<r.leg ∨ footMiss r ∨ h≤0 ∨ (r.T+h≤3.14159 ∧ 0≤r.T ∧ |mid h h|≤7 ∧ |mid (r.t+h) (r.T+h)|≤7 ∧
      r.X*hiSin h h<r.y*loSin (r.t+h) (r.T+h))))

def axis (r : Box):Fin 3:=
  if 0.85*(r.X-r.x)≥0.8*(r.Y-r.y) ∧ 0.85*(r.X-r.x)≥9*(r.T-r.t) then 2
  else if 0.8*(r.Y-r.y)≥9*(r.T-r.t) then 1 else 0

def tree (j : RangeIndex) : ℕ→Box→Bool
  | 0,r=>ok r j
  | k+1,r=>ok r j || (tree j k (r.children (axis r)).1 && tree j k (r.children (axis r)).2)

def box (j : RangeIndex) : Box:=⟨Classification.B17Profile.Switch.SeventeenProfile.q-1,3.76,lower j,upper j,0.36,0.5654⟩

theorem rays_checked : ∀j : RangeIndex,tree j 28 (box j)=true:=by native_decide

theorem ray_support {t a v : ℝ} (S : CutAngles t a v) (j : RangeIndex) (fit : DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.Fits (box j) S.x S.y t)
    (quad : S.rod^2=(S.x-S.y)^2+4*S.x*S.y*(Real.sin (t/2))^2)
    {f g : ℝ} (F : Foot S.x f) (G : Foot S.y g) (width : t≤f+g+0.44) :
    -2.439+8.76*t+(offset j:ℝ)≤v+0.08*a+0.198*S.rod^2:=by
  let due:=-2.439+8.76*t+(offset j:ℝ)≤v+0.08*a+0.198*S.rod^2
  have leaf (r : Box) (here : DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.Fits r S.x S.y t) (yes : ok r j=true) : due:=by
    obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩:=here
    dsimp only [ok] at yes
    obtain ⟨px,py,X,Y,m1,m2,done⟩:=of_decide_eq_true yes
    obtain ⟨leg,val⟩:=DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.box_bounds S r ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩ px.le py.le m1 m2 quad
    rcases done with no|no|ok
    · have bad : 4<(r.leg:ℝ):=by exact_mod_cast no
      linarith only [bad,leg,pow_le_pow_left₀ S.rod_pos.le S.rod_hi 2]
    · obtain ⟨gt,pos,fail⟩:=no
      let A:=footSq r.x r.X;let B:=footSq r.y r.Y
      let e:=(r.t-0.44)^2-A-B
      have low : (0.44:ℝ)<(r.t:ℝ):=by simpa only [Rat.cast_ofScientific] using Rat.cast_lt (K:=ℝ).mpr gt
      have ep : (0:ℝ)<(e:ℝ):=Rat.cast_pos.mpr pos
      have bad : 4*(A:ℝ)*(B:ℝ)<(e:ℝ)^2:=by exact_mod_cast fail
      have f2:=foot_sq F px X xl xu
      have g2:=foot_sq G py Y yl yu
      have comp:=pow_le_pow_left₀ (sub_nonneg.mpr low.le) (show (r.t:ℝ)-0.44≤f+g by linarith only [tl,width]) 2
      have sum : (e:ℝ)≤2*f*g:=by dsimp only [e];push_cast;linarith only [comp,f2,g2]
      have square:=pow_le_pow_left₀ ep.le sum 2
      have prod:=mul_le_mul f2 g2 (sq_nonneg _) ((sq_nonneg _).trans f2)
      linarith only [bad,square,prod]
    let h:=required r j
    have H : (h:ℝ)≤a:=by
      rcases ok with done|⟨cap,_,m3,m4,strict⟩
      · exact (Rat.cast_nonpos.mpr done).trans S.ax.le
      rcases le_or_gt (h:ℝ) 0 with neg|pos
      · exact neg.trans S.ax.le
      have hh : (r.T:ℝ)+(h:ℝ)≤3.14159:=by simpa only [Rat.cast_add,Rat.cast_ofScientific] using Rat.cast_le (K:=ℝ).mpr cap
      have hp : (h:ℝ)<Real.pi:=by linarith only [hh,S.tx,tu,Real.pi_gt_d6]
      have ht:=Real.sin_nonneg_of_nonneg_of_le_pi pos.le hp.le
      have hs:=(enclosure h h m3 le_rfl le_rfl ht).2
      have T:=(enclosure (r.t+h) (r.T+h) m4 (by push_cast;linarith only [tl]) (by push_cast;linarith only [tu])
        (Real.sin_nonneg_of_nonneg_of_le_pi (add_pos S.tx pos).le (by linarith only [hh,tu,Real.pi_gt_d6]))).1
      have cap' : (r.X:ℝ)*(hiSin h h:ℝ)<(r.y:ℝ)*(loSin (r.t+h) (r.T+h):ℝ):=by exact_mod_cast strict
      have x0:=(Rat.cast_pos.mpr px : (0:ℝ)<r.x).le.trans xl
      have y0:=(Rat.cast_pos.mpr py : (0:ℝ)<r.y).le.trans yl
      exact DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.angle_floor S pos hp ((mul_le_mul xu hs ht (x0.trans xu)).trans_lt
        (cap'.trans_le (mul_le_mul yl T (Rat.cast_nonneg.mpr (le_max_left _ _)) y0)))
    have rat : rest r j≤0.08*h:=by
      have h0 : 100000*(rest r j/0.08)≤(⌈100000*(rest r j/0.08)⌉:ℚ):=Int.le_ceil _
      dsimp only [h,required,DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.ceil5];norm_num at h0 ⊢;ring_nf at h0 ⊢;linarith only [h0]
    have calcR : -2.439+8.76*(r.T:ℝ)+(offset j:ℝ)-(r.x:ℝ)*(r.y:ℝ)*(loSin r.t r.T:ℝ)/2-
        0.198*(r.leg:ℝ)≤0.08*(h:ℝ):=by
      dsimp only [rest] at rat
      simpa only [Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_ofScientific,Rat.cast_ofNat] using Rat.cast_le (K:=ℝ).mpr rat
    dsimp only [due]
    linarith only [calcR,H,tu,leg,val]
  have visit (n : ℕ) (r : Box) (here : DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.Fits r S.x S.y t) (yes : tree j n r=true) : due:=by
    induction n generalizing r with
    | zero=>exact leaf r here yes
    | succ n ih=>
      simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at yes
      rcases yes with ok|⟨left,right⟩
      · exact leaf r here ok
      rcases DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.choose_half r (axis r) here with lo|hi
      · exact ih _ lo left
      · exact ih _ hi right
  exact visit 28 (box j) fit (rays_checked j)

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ray (hU : D.rho<upperRadius) (i j : Fin D.B) (t : ℝ) (eq : t=angle (D.center (O D i)) (D.center (O D j)))
    (det : cross (D.center (O D i)) (D.center (O D j))≠0) (width : 0.36≤t ∧ t≤0.5654)
    (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D i≤3.76) (rod : length (vsub (D.center (O D j)) (D.center (O D i)))≤2*upperRadius)
    {f g : ℝ} (F : Foot (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D i) f) (G : Foot (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D j) g) (span : t≤f+g+0.44)
    (k : RangeIndex) (fit : (lower k:ℝ)≤DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D j ∧ DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D j≤(upper k:ℝ)) :
    let a:=D.center (O D i);let b:=D.center (O D j);
    -2.439+8.76*t+(offset k:ℝ)≤|cross a b|/(2*upperRadius^2)+0.08*eta D i j+0.198*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (O D j) (O D i):=by
  let c:=D.center (O D i);let b:=D.center (O D j)
  have xl:=(DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU i).1
  have yl0:=(DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU j).1
  have bound : (floorR:ℝ)≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1:=by norm_num [floorR,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  obtain ⟨S,X,Y,B⟩:=located_angles c b det (eq ▸ width.2) (bound.trans xl) (bound.trans yl0) rod
  have loc : DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.Fits (box k) S.x S.y (angle c b):=by
    rw [X,Y];dsimp only [DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.Fits,box]
    simp only [Rat.cast_sub,Rat.cast_one,Rat.cast_ofScientific]
    exact ⟨⟨xl,small⟩,fit,eq ▸ width⟩
  have pay:=ray_support S k loc (DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.original_square c b S X Y B) (X.symm ▸ F) (Y.symm ▸ G) (eq ▸ span)
  rw [B,←eq] at pay
  exact pay

theorem ends (hb : D.B=18) {span : MixedSpan D} (A : TwoCuts D span)
    (touch : N D (N D A.i)=A.j) :
    ∃a b : Fin D.B,a≠b ∧ a∉slots D A.i A.j ∧ b∉slots D A.i A.j ∧ N D a=A.i ∧ b=N D (N D A.j):=by
  obtain ⟨i,j,ne,im,jm,ls,rs⟩:=neighbor_edges D A hb
  have start : N D i=A.i:=ls.resolve_left (fun h=>im (by rw [h,touch];simp [slots]))
  have finish : j=N D (N D A.j):=rs.resolve_right (fun h=>jm (by rw [D.boundary.next_injective (h.trans touch.symm)];simp [slots]))
  exact ⟨i,j,ne,im,jm,start,finish⟩

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def SingleCosts {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) (z : Fin M.diagram.B) (a b : Fin M.diagram.m) : Prop:=
  let D:=M.diagram
  let other:=fun i=>if z=i then N D (N D i) else i
  Single.cutBill D A.x a z (other A.i)≤3.1376 ∧ Single.cutBill D A.y b z (other A.j)≤3.1376

/-- The two cut faces use the two actual shell vertices of one outside face.
Its opposite core face is attached to that same rim edge. -/
def SinglePatch {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span) (z : Fin M.diagram.B) : Prop:=
  let D:=M.diagram
  ∃i : Fin P.size,spokes M P z={i} ∧ P.support i=O D z ∧
    ((A.x.val.val∩Q D={P.vertex i} ∧ A.y.val.val∩Q D={P.vertex (finRotate P.size i)} ∧ SingleCosts M A z (P.vertex i) (P.vertex (finRotate P.size i))) ∨
      (A.y.val.val∩Q D={P.vertex i} ∧ A.x.val.val∩Q D={P.vertex (finRotate P.size i)} ∧ SingleCosts M A z (P.vertex (finRotate P.size i)) (P.vertex i))) ∧
    (P.insideFace i∈shellTriangles D ∨ ((P.insideFace i).val∩deepSites D.center).card=1)

theorem single_patch (whole : originalBlock M.root=Q M.diagram) {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span)
    (z : Fin M.diagram.B) (touch : Touch M.diagram A z) (one : (spokes M P z).card=1) : SinglePatch M P A z:=by
  let D:=M.diagram
  let C:=O D z
  have H:=account M P whole A z touch
  obtain ⟨i,eq⟩:=Finset.card_eq_one.mp one
  have mem : i∈spokes M P z:=by rw [eq];simp
  have support : P.support i=C:=(Finset.mem_filter.mp mem).2
  let a:=P.vertex i;let b:=P.vertex (finRotate P.size i)
  let f:=P.outsideFace i
  have val : f.val={a,b,C}:=by rw [show f=P.outsideFace i from rfl,P.outside_vertices,support]
  have aQ : a∈Q D:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1
  have bQ : b∈Q D:=originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem _)).1
  have incident (s : Fin D.m) (inside : s∈Q D) (member : s∈f.val) :
      s∈A.x.val.val ∨ s∈A.y.val.val:=by
    have free : s∉unitBoundaryCells D.center:=mem_interiorSites.mp inside
    have no : s≠C:=fun h=>out D z (by change C∈Q D;rw [← h];exact inside)
    obtain ⟨g,ne,sg,cg⟩:=DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face D.normalizedCover free f member (by rw [val];simp : C∈f.val) no
    have starC : g∈B16.StarFaceGeometry.star D.center C:=(mem_star _ _).mpr cg
    have lo : 0<(g.val∩Q D).card:=Finset.card_pos.mpr ⟨s,Finset.mem_inter.mpr ⟨sg,inside⟩⟩
    have hi : (g.val∩Q D).card≤3:=(Finset.card_le_card Finset.inter_subset_left).trans g.card.le
    rcases (show (g.val∩Q D).card=1 ∨ (g.val∩Q D).card=2 ∨ (g.val∩Q D).card=3 by omega) with g1|g2|g3
    · have hit : g∈B16.StarFaceGeometry.star D.center C∩layer D (Q D) 1:=Finset.mem_inter.mpr ⟨starC,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g1⟩⟩
      rw [H.cutFaces,Finset.mem_insert,Finset.mem_singleton] at hit
      rcases hit with rfl|rfl
      · exact Or.inl sg
      · exact Or.inr sg
    · have hit : g∈B16.StarFaceGeometry.star D.center C∩layer D (Q D) 2:=Finset.mem_inter.mpr ⟨starC,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g2⟩⟩
      rw [H.shellFaces,eq,Finset.image_singleton,Finset.mem_singleton] at hit
      exact (ne hit).elim
    · exact (Finset.disjoint_left.mp H.noCore starC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g3⟩)).elim
  have named (g : Subscribers D) (s : Fin D.m) (hs : s∈Q D) (mem : s∈g.val.val) : g.val.val∩Q D={s}:=by
    obtain ⟨t,same⟩:=Finset.card_eq_one.mp (Finset.mem_filter.mp g.property).2
    have both:=Finset.mem_inter.mpr ⟨mem,hs⟩
    rw [same,Finset.mem_singleton] at both
    simpa only [both] using same
  have different : a≠b:=P.consecutive_ne D.normalizedCover i
  have only (g : Subscribers D) (h : a∈g.val.val) : b∉g.val.val:=by
    intro bmem
    have eq:=named g a aQ h
    have bhit:=Finset.mem_inter.mpr ⟨bmem,bQ⟩
    rw [eq,Finset.mem_singleton] at bhit
    exact different bhit.symm
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  let other:=fun k=>if z=k then N D (N D k) else k
  have fee {s : Fin D.m} {k : Fin D.B} {g : Subscribers D} (he : Ear D g.val k) (same : g.val.val∩Q D={s})
      (tip : z=k ∨ z=N D (N D k)) : Single.cutBill D g s z (other k)≤3.1376:=by
    rcases tip with rfl|rfl
    · simp only [other,ite_eq_left rfl];exact Single.cut D hU s same he.distinct he.endpoints.1 he.endpoints.2
    · have ne : N D (N D k)≠k:=fun e=>he.distinct (congrArg (O D) e.symm)
      simp only [other,ite_eq_right ne];exact Single.cut D hU s same he.distinct.symm he.endpoints.2 he.endpoints.1
  have ends : (z=A.i ∨ z=N D (N D A.i)) ∧ (z=A.j ∨ z=N D (N D A.j)):=by
    rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact ⟨Or.inr h.symm,Or.inl rfl⟩
    · exact ⟨Or.inl rfl,Or.inr h.symm⟩
  refine ⟨i,eq,support,?_,?_⟩
  · rcases incident a aQ (by rw [val];simp) with ax|ay
    · have byMem:=(incident b bQ (by rw [val];simp)).resolve_left (only A.x ax)
      have L:=named A.x _ aQ ax;have R:=named A.y _ bQ byMem
      exact Or.inl ⟨L,R,fee A.first L ends.1,fee A.second R ends.2⟩
    · have bx:=(incident b bQ (by rw [val];simp)).resolve_right (only A.y ay)
      have L:=named A.x _ bQ bx;have R:=named A.y _ aQ ay
      exact Or.inr ⟨R,L,fee A.first L ends.1,fee A.second R ends.2⟩
  · by_cases pure : P.insideFace i∈shellTriangles D
    · exact Or.inl pure
    · exact Or.inr (Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole pure).1

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap vsub)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

def cosHi (l u : ℚ):=min 1 ((Exact.Interval.RationalTrig.cosRadianBounds (mid l u)).2+half l u)
def centerLeaf (l u : ℚ):=decide (|mid l u|≤7 ∧
  (1+cosHi l u)*max 0 (hiSin l u-0.614)-0.448*l≤-0.0893)
def centerTree : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>centerLeaf l u
  | n+1,l,u=>centerLeaf l u || (centerTree n l (mid l u) && centerTree n (mid l u) u)

theorem center_checked : centerTree 24 0.2 3.1416=true:=by native_decide

theorem cost_turn {a : ℝ} (pa : 0.2≤a) (ap : a≤Real.pi) :
    (1+Real.cos a)*max 0 (Real.sin a-0.614)-0.448*a≤-0.0893:=by
  let due:=(1+Real.cos a)*max 0 (Real.sin a-0.614)-0.448*a≤-0.0893
  have leaf (l u : ℚ) (lo : (l:ℝ)≤a) (hi : a≤(u:ℝ)) (ok : centerLeaf l u=true) : due:=by
    obtain ⟨domain,price⟩:=of_decide_eq_true ok
    have sh:=(enclosure l u domain lo hi (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [pa]) ap)).2
    have delta : |a-(mid l u:ℝ)|≤(half l u:ℝ):=by
      dsimp only [mid,half];push_cast;rw [abs_le];constructor <;> linarith only [lo,hi]
    have angle:=(abs_le.mp ((Real.abs_cos_sub_cos_le a (mid l u:ℝ)).trans delta)).2
    have c : Real.cos a≤(cosHi l u:ℝ):=by
      simp only [cosHi,Rat.cast_min,Rat.cast_one,Rat.cast_add,le_min_iff]
      exact ⟨Real.cos_le_one _,by linarith only [angle,(Exact.Interval.RationalTrig.cosRadian_enclosed (mid l u) domain).2]⟩
    have positive : 0≤1+Real.cos a:=by linarith only [Real.neg_one_le_cos a]
    have cost:=mul_le_mul (add_le_add_right c 1) (max_le_max_left 0 (sub_le_sub_right sh 0.614))
      (le_max_left _ _) (by linarith only [c,positive] : 0≤1+(cosHi l u:ℝ))
    have budget : (1+(cosHi l u:ℝ))*max 0 ((hiSin l u:ℝ)-0.614)-0.448*(l:ℝ)≤-0.0893:=by
      have p':=Rat.cast_le (K:=ℝ).mpr price;push_cast at p';simpa only [Rat.cast_ofScientific] using p'
    dsimp only [due]
    linarith only [cost,budget,lo]
  have visit (k : ℕ) (l u : ℚ) (lo : (l:ℝ)≤a) (hi : a≤(u:ℝ)) (ok : centerTree k l u=true) : due:=by
    induction k generalizing l u with
    | zero=>exact leaf l u lo hi ok
    | succ k ih=>
      simp only [centerTree,Bool.or_eq_true,Bool.and_eq_true] at ok
      rcases ok with pass|⟨left,right⟩
      · exact leaf l u lo hi pass
      rcases le_total a (mid l u:ℝ) with h|h
      · exact ih l _ lo h left
      · exact ih _ u h hi right
  exact visit 24 0.2 3.1416 (by exact_mod_cast pa) (by norm_num;linarith only [ap,Real.pi_lt_d6]) center_checked

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem leg_geometry (hU : D.rho<upperRadius) (f : D.Face) {c a b : Fin D.m}
    (cm : c∈f.val) (am : a∈f.val) (bm : b∈f.val) (ca : c≠a) (cb : c≠b) (ab : a≠b) :
    let h:=angleAt c f
    let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
    area f upperRadius-0.1535*(DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D c a+DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D c b)≤(1+Real.cos h)*max 0 (Real.sin h-0.614) ∧
    d^2≤(Real.sin h)^2:=by
  obtain ⟨r,r0,r1,tri,ar,rodH,rodA,rodB⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.circle_data D hU f cm am bm ca cb ab
  let h:=angleAt c f;let x:=angleAt a f;let y:=angleAt b f
  have H:=angle_domain cm;have X:=angle_domain am;have Y:=angle_domain bm
  have sinx:=Real.sin_nonneg_of_nonneg_of_le_pi X.1 X.2
  have siny:=Real.sin_nonneg_of_nonneg_of_le_pi Y.1 Y.2
  have sq : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D c a=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D a c:=by unfold DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq;rw [length_vsub_swap]
  have direct : 2*Real.sin x*Real.sin y≤1+Real.cos h:=by
    have eq : Real.cos (x+y)= -Real.cos h:=by rw [show x+y=Real.pi-h by linarith only [tri],Real.cos_pi_sub]
    have high:=Real.cos_le_one (x-y)
    rw [Real.cos_add] at eq
    rw [Real.cos_sub] at high
    linarith only [eq,high]
  have non : 0≤1+Real.cos h:=by linarith only [Real.neg_one_le_cos h]
  let v:=area f upperRadius-0.1535*(DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D c a+DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D c b)
  have aspect : v≤(1+Real.cos h)*max 0 (Real.sin h-0.614):=by
    dsimp only [v];rw [ar,sq,rodB,rodA]
    have simple : (Real.sin x-Real.sin y)^2≥0:=sq_nonneg _
    have slack:=mul_nonneg (sq_nonneg r) simple
    let k:=2*Real.sin x*Real.sin y
    have k0 : 0≤k:=by dsimp only [k];positivity
    have un : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
    have one : r^2*k≤1+Real.cos h:=by linarith only [mul_le_mul_of_nonneg_right un k0,direct]
    have nb:=mul_nonneg (sq_nonneg r) k0
    by_cases above : 0≤Real.sin h-0.614
    · rw [max_eq_right above]
      have pay:=mul_le_mul_of_nonneg_right one above
      dsimp only [k] at pay
      linarith only [pay,slack]
    · rw [max_eq_left (le_of_not_ge above),mul_zero]
      have pay:=mul_nonpos_of_nonneg_of_nonpos nb (le_of_not_ge above)
      dsimp only [k] at pay
      linarith only [pay,slack]
  refine ⟨aspect,?_⟩
  have rr : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  have eq : (length (vsub (D.center b) (D.center a))/(2*upperRadius))^2=(1/4)*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D b a:=by
    unfold DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq
    field_simp [show upperRadius≠0 by norm_num [upperRadius,upperRadiusQ]];ring
  rw [eq,rodH]
  linarith only [mul_le_mul_of_nonneg_right rr (sq_nonneg (Real.sin h))]

theorem middle_cases (hU : D.rho<upperRadius) (f : D.Face) {c a b : Fin D.m}
    (cm : c∈f.val) (am : a∈f.val) (bm : b∈f.val) (ca : c≠a) (cb : c≠b) (ab : a≠b) :
    let h:=angleAt c f
    let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
    let bill:=area f upperRadius-0.448*h-0.1535*(DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D c a+DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D c b)
    bill≤-0.0893 ∨ (bill≤0 ∧ d≤0.2 ∧ h≤0.2):=by
  obtain ⟨r,r0,r1,_,_,rodH,_,_⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.circle_data D hU f cm am bm ca cb ab
  let h:=angleAt c f
  have H:=angle_domain cm
  have aspect:=(leg_geometry D hU f cm am bm ca cb ab).1
  by_cases wide : 0.2≤h
  · exact Or.inl (by linarith only [aspect,cost_turn wide H.2])
  · right
    have hs:=Real.sin_le H.1
    have small : Real.sin h≤0.2:=hs.trans (le_of_not_ge wide)
    have clamp : max 0 (Real.sin h-0.614)=0:=max_eq_left (by linarith only [small])
    rw [clamp,mul_zero] at aspect
    refine ⟨?_,?_,le_of_not_ge wide⟩
    · linarith only [aspect,H.1]
    · have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
      let L:=length (vsub (D.center b) (D.center a))/upperRadius
      have l0 : 0≤L:=div_nonneg (length_nonneg _) ur.le
      have sh:=Real.sin_nonneg_of_nonneg_of_le_pi H.1 H.2
      have cap:=mul_le_mul r1 small sh (by norm_num)
      have normal : L^2=(2*r*Real.sin h)^2:=by change L^2=4*r^2*(Real.sin h)^2 at rodH;rw [rodH];ring
      have equal : L=2*r*Real.sin h:=(sq_eq_sq₀ l0 (mul_nonneg (by positivity) sh)).mp normal
      change length (vsub (D.center b) (D.center a))/(2*upperRadius)≤0.2
      calc _=L/2:=by dsimp only [L];ring
           _≤_:=by linarith only [equal,cap]

theorem middle_angle (hU : D.rho<upperRadius) (f : D.Face) {c a b : Fin D.m}
    (cm : c∈f.val) (am : a∈f.val) (bm : b∈f.val) (ca : c≠a) (cb : c≠b) (ab : a≠b) :
    let h:=angleAt c f
    let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
    let bill:=area f upperRadius-0.448*h-0.1535*(DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D c a+DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D c b)
    bill≤-0.0893 ∨ (bill≤0 ∧ d≤0.2):=by
  exact (middle_cases D hU f cm am bm ca cb ab).imp id (fun h=>⟨h.1,h.2.1⟩)

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg vsub)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

structure Rate where
  w : ℚ
  single : ℚ
  opposite : ℚ
  pair : ℚ

def row : Fin 2→Rate:=![⟨-0.13,1.1662,1.4386,1.9500⟩,⟨0.17,1.4828,1.1266,2.2356⟩]

private theorem scalar {a : ℝ} (x c : ℚ) (test : check x c 18 0 3.142=true) (h : a∈Set.Icc 0 Real.pi) :
    faceSupport a+(x:ℝ)*a≤(c:ℝ):=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar rfl rfl test h

theorem mark_single (k : Fin 2) {a : ℝ} (h : a∈Set.Icc 0 Real.pi) :
    faceSupport a+((row k).w:ℝ)*a≤((row k).single:ℝ):=
  scalar _ _ (by revert k; native_decide) h

theorem mark_opposite (k : Fin 2) {a : ℝ} (h : a∈Set.Icc 0 Real.pi) :
    faceSupport a-((row k).w:ℝ)*a≤((row k).opposite:ℝ):=by
  have p:=scalar (-(row k).w) (row k).opposite (by revert k; native_decide) h
  rw [Rat.cast_neg] at p;linarith only [p]

theorem flat_single {a : ℝ} (h : a∈Set.Icc 0 Real.pi) : faceSupport a≤1.2991:=by
  have p:=scalar 0 1.2991 (by native_decide) h
  norm_num at p ⊢;exact p

theorem rim_scalar {a : ℝ} (h : a∈Set.Icc 0 Real.pi) : faceSupport a-0.528*a≤0.7984:=by
  have p:=scalar (-0.528) 0.7984 (by native_decide) h
  norm_num at p;linarith only [p]

theorem same_edge (k : Fin 2) {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity ((row k).w:ℝ) d+chordCapacity (-0.528) d≤((row k).pair:ℝ):=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=0.528) (by norm_num) d0 d1
  · intro a h
    have v:=scalar (((row k).w-0.528)/2) ((row k).pair/2) (by revert k; native_decide) h
    push_cast at v;exact v
  · intro a lo hi
    fin_cases k <;> norm_num [row] <;>
      first | (by_cases h : a≤1 <;>
        linarith only [h,lo,Real.sin_le lo,Real.sin_le_one a,Real.pi_lt_d6,Real.pi_gt_d6])

theorem flat_pair {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity 0 d+chordCapacity (-0.528) d≤2.0718:=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=0.528) (by norm_num) d0 d1
  · intro a h
    have t:=scalar (-0.264) 1.0359 (by native_decide) h
    norm_num at t;linarith only [t]
  · intro a lo _;linarith only [Real.sin_le_one a,lo]

private theorem short_chord (v d : ℝ) (vhi : v≤0.17) (lo : 0≤d) (hi : d≤0.2) : chordCapacity v d≤0.94:=by
  let a:=Real.arcsin d
  have a0 : 0≤a:=Real.arcsin_nonneg.mpr lo
  have ap : a≤Real.pi:=(Real.arcsin_le_pi_div_two d).trans (by linarith only [Real.pi_pos])
  have s0:=Real.sqrt_nonneg (1-d^2)
  have s1 : Real.sqrt (1-d^2)≤1:=by
    have hh:=Real.sqrt_le_sqrt (show 1-d^2≤1 by linarith only [sq_nonneg d])
    simpa only [Real.sqrt_one] using hh
  have bound (g : ℝ) (g0 : 0≤g) (ug : g≤Real.pi) : v*g≤0.17*Real.pi:=
    mul_le_mul vhi ug g0 (by norm_num)
  have span:=mul_le_mul_of_nonneg_left s1 lo
  have plus:=bound a a0 ap
  have minus:=bound (Real.pi-a) (sub_nonneg.mpr ap) (by linarith only [a0])
  unfold chordCapacity
  apply max_le <;> linarith only [span,plus,minus,lo,hi,Real.pi_lt_d6,mul_nonneg lo s0]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def inner (k : Fin 2) (f : M.diagram.Face):=area f upperRadius+((row k).w:ℝ)*sector M.diagram (deepSites M.diagram.center) f
def outer (f : M.diagram.Face):=area f upperRadius-0.528*sector M.diagram (Finset.univ\Q M.diagram) f
def legBill (z : Fin M.diagram.B) (i : Fin P.size):=0.1535*(DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq M.diagram (O M.diagram z) (P.vertex i)+
  DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq M.diagram (O M.diagram z) (P.vertex (finRotate P.size i)))

theorem outer_corner (i : Fin P.size) (z : Fin M.diagram.B) (cl : P.support i=O M.diagram z) :
    sector M.diagram (Finset.univ\Q M.diagram) (P.outsideFace i)=angleAt (O M.diagram z) (P.outsideFace i):=by
  let D:=M.diagram
  let C:=O D z
  let O₁:=Finset.univ\Q D
  have no (t : Fin P.size) : P.vertex t∉O₁:=fun h=>(Finset.mem_sdiff.mp h).2 (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem t)).1)
  have co : C∈O₁:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out D z⟩
  have only : (P.outsideFace i).val∩O₁={C}:=by
    rw [P.outside_vertices,cl];ext u
    simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨e,m⟩;exact (e.resolve_left (fun h=>no _ (h ▸ m))).resolve_left (fun h=>no _ (h ▸ m))
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),co⟩
  rw [sector_on,show (P.outsideFace i).val∩(Finset.univ\Q M.diagram)={O M.diagram z} from only,Finset.sum_singleton]

theorem middle_pair (whole : originalBlock M.root=Q M.diagram) (k : Fin 2) (i : Fin P.size) (z : Fin M.diagram.B)
    (cl : P.support i=O M.diagram z) :
    inner M k (P.insideFace i)+outer M (P.outsideFace i)+0.08*angleAt (O M.diagram z) (P.outsideFace i)-legBill M P z i
      ≤(if P.insideFace i∈shellTriangles M.diagram then (1.2991:ℝ) else ((row k).single:ℝ))-0.0893:=by
  let D:=M.diagram;let C:=O D z;let a:=P.vertex i;let b:=P.vertex (finRotate P.size i)
  let fi:=P.insideFace i;let g:=P.outsideFace i
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have ab : a≠b:=P.consecutive_ne D.normalizedCover i
  have nb (j : Fin P.size) : C≠P.vertex j:=fun e=>out D z (by change C∈Q D;rw [e];exact originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem j)).1)
  have val : g.val={a,b,C}:=by rw [show g=P.outsideFace i from rfl,P.outside_vertices,cl]
  have geom:=middle_angle D hU g (c:=C) (a:=a) (b:=b) (by rw [val];simp) (by rw [val];simp)
    (by rw [val];simp) (nb i) (nb _) ab
  obtain ⟨af,bf⟩:=Classification.B16Profile.SixteenProfile.Shell.rim_inside M P i
  let d:=length (vsub (D.center b) (D.center a))/(2*upperRadius)
  have d0 : 0≤d:=div_nonneg (length_nonneg _) (by positivity)
  have selective (Z : Finset (Fin D.m)) (w cap : ℝ) (w1 : w≤0.17) (az : a∉Z) (bz : b∉Z)
      (count : (fi.val∩Z).card=1) (full : area fi upperRadius+w*sector D Z fi≤cap) (room : 1.03≤cap) :
      area fi upperRadius+w*sector D Z fi+outer M g+0.08*angleAt C g-legBill M P z i≤cap-0.0893:=by
    have chord:=one_face D w ur hU.le (Q:=Z) (f:=fi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,count⟩)
    rw [chord_of_pair D count ab af bf az bz] at chord
    dsimp only at geom
    dsimp only [outer,legBill];rw [outer_corner M P i z cl]
    rcases geom with below|⟨bare,short⟩
    · linarith only [below,full]
    · linarith only [bare,chord,short_chord w d w1 d0 short,room]
  by_cases pure : fi∈shellTriangles D
  · rw [ite_eq_left pure]
    let Z:=fi.val\{a,b}
    have sub : ({a,b}:Finset _)⊆fi.val:=Finset.insert_subset af (Finset.singleton_subset_iff.mpr bf)
    have cnt : (fi.val∩Z).card=1:=by
      rw [Finset.inter_eq_right.mpr (by exact Finset.sdiff_subset : Z⊆fi.val)]
      dsimp [Z];rw [Finset.card_sdiff_of_subset sub,fi.card,Finset.card_pair ab]
    have flat : area fi upperRadius+0*sector D Z fi≤1.2991:=by
      linarith only [Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le fi af,flat_single (angle_domain af)]
    have pay:=selective Z 0 1.2991 (by norm_num) (fun h=>(Finset.mem_sdiff.mp h).2 (by simp))
      (fun h=>(Finset.mem_sdiff.mp h).2 (by simp)) cnt flat (by norm_num)
    have set:= (pure_iff D ((core_iff D fi).mpr (by change ↑fi⊆Q M.diagram;rw [← whole];exact P.inside_subset i))).mp pure
    dsimp only [inner];rw [sector_on,set,Finset.sum_empty,mul_zero,add_zero]
    simpa only [zero_mul,add_zero] using pay
  · rw [ite_eq_right pure]
    have cnt:=(Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole pure).1
    have full:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D ((row k).w:ℝ) ((row k).single:ℝ) (fun _ h=>mark_single k h) hU fi cnt
    exact selective _ _ _ (by fin_cases k <;> norm_num [row]) (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2) cnt full (by fin_cases k <;> norm_num [row])

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_vsub_swap vsub)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.BoundaryFacePrices DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def floorBill : ℝ := 2*Real.pi*(8.76+0.528)-12*2.0605-2*(2.439+3.1376)

private theorem sides {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span)
    (touch : N M.diagram (N M.diagram A.i)=A.j) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius M.diagram A.j≤3.76)
    (widths : 0.36≤edgeTurn M.diagram A.i+edgeTurn M.diagram (N M.diagram A.i) ∧
      0.36≤edgeTurn M.diagram A.j+edgeTurn M.diagram (N M.diagram A.j)) :
    let D:=M.diagram
    let p:=fun j=>D.center (O D j)
    let Z:=fun j=>cross (p j) (p (N D (N D j)))/(2*upperRadius^2)
    let T:=fun j=>edgeTurn D j+edgeTurn D (N D j)
    ∃k l : RangeIndex,DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D A.i≤(upper k:ℝ) ∧ DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D (N D (N D A.j))≤(upper l:ℝ) ∧
    -2.439+8.76*T A.i+(offset k:ℝ)≤Z A.i+0.08*eta D A.j A.i+0.198*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (O D A.i) (O D A.j) ∧
    -2.439+8.76*T A.j+(offset l:ℝ)≤Z A.j+0.08*eta D A.j (N D (N D A.j))+0.198*DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (O D (N D (N D A.j))) (O D A.j):=by
  let D:=M.diagram
  let p:=fun j=>D.center (O D j)
  let T:=fun j=>edgeTurn D j+edgeTurn D (N D j)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have arc (f : Subscribers D) (i : Fin D.B) (ear : Ear D f.val i) :
      T i≤0.5654 ∧ T i=angle (p i) (p (N D (N D i))) ∧ 0<cross (p i) (p (N D (N D i))) ∧
        length (vsub (p i) (p (N D (N D i))))≤2*upperRadius:=
    ⟨(DiskCovering.N30.Lower.B18.OriginalEars.ear_geometry D hU f.property ear).t1,Classification.OwnerTriangle.double_angle D i hU,positive_cut D hU ear,
      (Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
        (D.witness_rods f.val ear.endpoints.1) (D.witness_rods f.val ear.endpoints.2)).trans (by linarith only [hU])⟩
  obtain ⟨wL,aL,detL,lenL⟩:=arc A.x A.i A.first
  obtain ⟨wR,aR,detR,lenR⟩:=arc A.y A.j A.second
  obtain ⟨f,g,F,G,spanL⟩:=footprints D hU A.i
  rw [touch] at aL detL lenL G
  obtain ⟨v,w,V,W,spanR⟩:=footprints D hU A.j
  obtain ⟨k,kl,kh⟩:=locate (DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU A.i).1 (DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU A.i).2
  obtain ⟨l,ll,lh⟩:=locate (DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU (N D (N D A.j))).1 (DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.region D hU (N D (N D A.j))).2
  have swapped : cross (p A.j) (p A.i)= -cross (p A.i) (p A.j):=by dsimp [cross];ring
  have rayL:=Single.ray D hU A.j A.i (T A.i) (aL.trans (angle_symm _ _))
    (by change cross (p A.j) (p A.i)≠0;rw [swapped];exact neg_ne_zero.mpr detL.ne') ⟨widths.1,wL⟩ small lenL
    G F (by linarith only [spanL]) k ⟨kl,kh⟩
  have rayR:=Single.ray D hU A.j (N D (N D A.j)) (T A.j) aR detR.ne' ⟨widths.2,wR⟩ small
    (by rw [length_vsub_swap];exact lenR) V W spanR l ⟨ll,lh⟩
  refine ⟨k,l,kh,lh,?_,?_⟩
  · change _≤cross (p A.i) (p (N D (N D A.i)))/(2*upperRadius^2)+_+_
    change _≤|cross (p A.j) (p A.i)|/(2*upperRadius^2)+_+_ at rayL
    rw [touch];simpa only [swapped,abs_neg,abs_of_pos detL] using rayL
  · dsimp only [T,p,D] at rayR;rw [abs_of_pos detR] at rayR;exact rayR

theorem boundary_at (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    {span : MixedSpan M.diagram}
    (A : TwoCuts M.diagram span) (touch : N M.diagram (N M.diagram A.i)=A.j) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius M.diagram A.j≤3.76)
    (widths : 0.36≤edgeTurn M.diagram A.i+edgeTurn M.diagram (N M.diagram A.i) ∧
      0.36≤edgeTurn M.diagram A.j+edgeTurn M.diagram (N M.diagram A.j))
    (i : Fin P.size) (single : spokes M P A.j={i})
    (bills : SingleCosts M A A.j (P.vertex i) (P.vertex (finRotate P.size i)) ∨
      SingleCosts M A A.j (P.vertex (finRotate P.size i)) (P.vertex i)) :
    let D:=M.diagram
    floorBill≤(∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,outer M f)+
      0.08*angleAt (O D A.j) (P.outsideFace i)-legBill M P A.j i:=by
  let D:=M.diagram
  let F:=layer D (Q D) 0
  let S:=layer D (Q D) 1
  let G:=layer D (Q D) 2
  let I:=layer D (Q D) 3
  let E:=(Finset.univ : Finset (Fin D.B))\slots D A.i A.j
  let U:=(Finset.univ : Finset (Subscribers D))\{A.x,A.y}
  let box:=fun f : D.Face=>area f upperRadius
  let so:=fun f : D.Face=>box f+0.528*sector D (Q D) f
  let B:=fun f : D.Face=>angleAt (O D A.j) f
  let K:=fun j=>chordCapacity 0.528 (Classification.B17Profile.Switch.SeventeenProfile.chord D j)
  let Hc:=fun f=>chordCapacity 0.528 (normalizedChord D upperRadius (Q D) f)
  let V:=fun i=>edgeCross D i/(2*upperRadius^2)
  let p:=fun j=>D.center (O D j)
  let Z:=fun j=>cross (p j) (p (N D (N D j)))/(2*upperRadius^2)
  let T:=fun j=>edgeTurn D j+edgeTurn D (N D j)
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have rest:=Finset.sum_le_sum (s:=U) (fun f _=>one_face D 0.528 ur hU.le f.property)
  change (∑f∈U,so f.val)≤∑f∈U,Hc f.val at rest
  have keys:=regular_chords_at D 0.528 (by norm_num) A
  change (∑f∈U,Hc f.val)≤∑j∈E,K j at keys
  have every:=Finset.sum_sdiff (Finset.subset_univ ({A.x,A.y}:Finset (Subscribers D))) (f:=fun f=>so f.val)
  change (∑f∈U,so f.val)+_= _ at every
  rw [Finset.sum_pair A.diff,←Finset.sum_subtype S (fun _=>Iff.rfl) so] at every
  have totalSO : (∑f∈S,so f)≤(∑j∈E,K j)+so A.x.val+so A.y.val:=by linarith only [rest,keys,every]
  obtain ⟨k,l,kl,lh,rayL,rayR⟩:=sides M A touch small widths
  obtain ⟨a,b,ab,an,bn,at',bt⟩:=ends D hb A touch
  let unmarked:=E\{a,b}
  have incl : ({a,b}:Finset (Fin D.B))⊆E:=Finset.insert_subset (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,an⟩)
    (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,bn⟩))
  have dis:=Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span A.diff
  rw [A.lx,A.ly] at dis;dsimp only [D] at dis
  have ne (j : Fin D.B) : j≠N D j:=fun e=>(boundary_labels D j).2.2 (congrArg (O D) e)
  have nc : unmarked.card=12:=by
    dsimp only [unmarked,E]
    rw [Finset.card_sdiff_of_subset incl,Finset.card_sdiff_of_subset (Finset.subset_univ _),slots,
      Finset.card_union_of_disjoint dis,Finset.card_pair (ne A.i),Finset.card_pair (ne A.j),
      Finset.card_pair ab,Finset.card_univ,Fintype.card_fin,hb]
  have outerSum (g : Fin D.B→ℝ) : (∑j∈unmarked,g j)+(g a+g b)=∑j∈E,g j:=by
    simpa only [Finset.sum_pair ab] using Finset.sum_sdiff incl (f:=g)
  have allSum (g : Fin D.B→ℝ) :
      (∑t∈E,g t)+((g A.i+g (N D A.i))+(g A.j+g (N D A.j)))=∑t,g t:=by
    have h:=Finset.sum_sdiff (Finset.subset_univ (slots D A.i A.j)) (f:=g)
    dsimp only [E,slots,D] at h ⊢
    have ne' (k : Fin M.diagram.B) : k≠N M.diagram k:=ne k
    rw [Finset.sum_union dis,Finset.sum_pair (ne' A.i),Finset.sum_pair (ne' A.j)] at h
    exact h
  have normal:=Finset.sum_le_sum (s:=unmarked) (fun j _=>baseline D hU j)
  change (∑j∈unmarked,(8.76*edgeTurn D j-2.0605))≤∑j∈unmarked,(V j-K j) at normal
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,nc,nsmul_eq_mul,Nat.cast_ofNat] at normal
  have left:=ordinary D hU a k (Or.inr at'.symm) kl
  have right:=ordinary D hU b l (Or.inl bt.symm) lh
  change 8.76*edgeTurn D a-(offset k:ℝ)≤V a-K a at left
  change 8.76*edgeTurn D b-(offset l:ℝ)≤V b-K b at right
  have ringBill : 8.76*(∑j∈E,edgeTurn D j)-12*2.0605-(offset k:ℝ)-(offset l:ℝ)≤(∑j∈E,V j)-(∑j∈E,K j):=by
    linarith only [normal,left,right,outerSum (edgeTurn D),outerSum V,outerSum K]
  have turns:=allSum (edgeTurn D)
  rw [full_turns] at turns
  change (∑t∈E,edgeTurn D t)+(T A.i+T A.j)=2*Real.pi at turns
  have allV : (∑t,V t)=∑f : D.Face,box f:=by change (∑t,edgeCross D t/(2*upperRadius^2))=_;rw [Classification.B17Profile.Outer.SeventeenProfile.total,←Finset.sum_div];simp only [edgeCross,Classification.OwnerAreaBudget.flux]
  have earsArea (f : Subscribers D) (j : Fin D.B) (link : Ear D f.val j) : box (face D j)=V j+V (N D j)-Z j:=by
    dsimp only [V,Z,p,edgeCross,box];rw [←add_div,←sub_div]
    exact (eq_div_iff (by positivity : 2*upperRadius^2≠0)).mpr (by simpa only [mul_comm] using ear_identity D link)
  have pure : (∑f∈F,box f)=box (face D A.i)+box (face D A.j):=by dsimp only [F]; rw [A.original, Finset.sum_pair A.distinct]
  have land:=layers D box
  change (∑f∈F,box f)+(∑f∈S,box f)+(∑f∈G,box f)+(∑f∈I,box f)=∑f,box f at land
  have ann:=flux M P whole
  dsimp only at ann;rw [whole] at ann
  have ang:=DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.split M P whole A A.j (Or.inl ⟨touch,rfl⟩)
  dsimp only at ang
  rw [A.original,corner_turn D hU A.first A.second touch A.distinct] at ang
  have shell:=(account M P whole A A.j (Or.inl ⟨touch,rfl⟩)).shellFaces
  rw [single,Finset.image_singleton] at shell
  have starEq : (∑f∈G,B f)=B (P.outsideFace i):=by
    have sub : B16.StarFaceGeometry.star D.center (O D A.j)∩G⊆G:=Finset.inter_subset_right
    have eq:=Finset.sum_subset (f:=B) sub (fun f hf miss=>by
      have no : O D A.j∉f.val:=fun h=>miss (Finset.mem_inter.mpr ⟨(mem_star _ _).mpr h,hf⟩)
      simp [B,angleAt,no])
    rw [shell,Finset.sum_singleton] at eq
    exact eq.symm
  have cut : so A.x.val+so A.y.val+0.08*(B A.x.val+B A.y.val)+
      0.198*(DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (O D A.i) (O D A.j)+DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (O D (N D (N D A.j))) (O D A.j))+legBill M P A.j i≤2*3.1376:=by
    have distinct : A.j≠A.i:=fun e=>A.first.distinct (congrArg (O D) (e.symm.trans touch.symm))
    rcases bills with ⟨x,y⟩|⟨x,y⟩ <;>
      simp only [cutBill,ite_eq_right distinct,ite_true] at x y <;>
      dsimp only [so,box,B,legBill,D] at x y ⊢ <;> linarith only [x,y]
  change eta D A.j A.i+eta D A.j (N D (N D A.j))=B A.x.val+B A.y.val+∑f∈G,B f at ang
  rw [starEq] at ang
  change _≤Z A.i+_+_ at rayL
  change _≤Z A.j+_+_ at rayR
  change (∑f∈S,sector D (Q D) f)-(∑f∈G,sector D (Finset.univ\Q D) f)=2*Real.pi at ann
  change floorBill≤(∑f∈I,box f)+(∑f∈G,outer M f)+0.08*B (P.outsideFace i)-legBill M P A.j i
  simp only [outer,Finset.sum_sub_distrib,←Finset.mul_sum,floorBill]
  simp only [so,Finset.sum_add_distrib,←Finset.mul_sum] at totalSO cut
  linarith only [turns,allV,allSum V,earsArea A.x A.i A.first,earsArea A.y A.j A.second,pure,land,
    ann,totalSO,cut,ang,ringBill,rayL,rayR]

theorem boundary (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) (u : (shellTriangles M.diagram).card≤2) {span : MixedSpan M.diagram}
    (A : TwoCuts M.diagram span) (touch : N M.diagram (N M.diagram A.i)=A.j) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius M.diagram A.j≤3.76)
    (i : Fin P.size) (single : spokes M P A.j={i})
    (bills : SingleCosts M A A.j (P.vertex i) (P.vertex (finRotate P.size i)) ∨
      SingleCosts M A A.j (P.vertex (finRotate P.size i)) (P.vertex i)) :
    let D:=M.diagram
    floorBill≤(∑f∈layer D (Q D) 3,area f upperRadius)+(∑f∈layer D (Q D) 2,outer M f)+
      0.08*angleAt (O D A.j) (P.outsideFace i)-legBill M P A.j i:=
  boundary_at M P hb whole A touch small (strong_widths M P hm hb whole size u A touch) i single bills

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def rebate (k : Fin 2) : ℝ:=if k=0 then 0.862 else 0.8421

private theorem core_face {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    (k : Fin 2) (f : M.diagram.Face) (hf : f∈layer M.diagram (Q M.diagram) 3) :
    inner M k f≤((row k).single:ℝ)+(if f∈shellTriangles M.diagram then 1.2991-((row k).single:ℝ) else 0)+
      (if f∈bothDeep M.diagram x y then ((row k).w:ℝ)*Real.pi+((row k).opposite:ℝ)-((row k).single:ℝ) else 0):=by
  let D:=M.diagram
  let Z:=deepSites D.center
  have count : Z.card=2:=by dsimp only [Z]; rw [deep, Finset.card_pair xy]
  have top : (f.val∩Z).card≤2:=count ▸ Finset.card_le_card Finset.inter_subset_right
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  by_cases pure : f∈shellTriangles D
  · have void:=(pure_iff D hf).mp pure
    have miss : f∉bothDeep D x y:=by
      intro h;have q:=(both_iff D xy deep f).mp h;rw [void,Finset.card_empty] at q;omega
    rw [ite_eq_left pure,ite_eq_right miss,inner,sector_on,void,Finset.sum_empty,mul_zero,add_zero]
    linarith only [Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le f (f.labels_mem 0),flat_single (angle_domain (f.labels_mem 0))]
  rw [ite_eq_right pure,add_zero]
  by_cases both : f∈bothDeep D x y
  · rw [ite_eq_left both]
    have h:=(both_iff D xy deep f).mp both
    let w:ℝ:=(row k).w
    have cut:=Finset.card_sdiff_add_card_inter f.val Z
    obtain ⟨s,one⟩:=Finset.card_eq_one.mp (show (f.val\Z).card=1 by have:=f.card;change (f.val∩Z).card=2 at h;omega)
    obtain ⟨sf,sz⟩:=Finset.mem_sdiff.mp (one.symm ▸ Finset.mem_singleton_self s)
    have eq : f.val∩Z=f.val.erase s:=by
      ext v;simp only [Finset.mem_inter,Finset.mem_erase]
      constructor
      · rintro ⟨vf,vz⟩;exact ⟨fun e=>sz (e ▸ vz),vf⟩
      · rintro ⟨ne,vf⟩
        refine ⟨vf,?_⟩
        by_contra no
        have mem : v∈f.val\Z:=Finset.mem_sdiff.mpr ⟨vf,no⟩
        exact ne (Finset.mem_singleton.mp (one ▸ mem))
    have sum:=Finset.sum_erase_add f.val (fun v=>angleAt v f) sf
    rw [face_angles D f] at sum
    have exactAngle : sector D Z f=Real.pi-angleAt s f:=by rw [sector_on,eq];linarith only [sum]
    change area f upperRadius+w*sector D Z f≤_
    rw [exactAngle,mul_sub]
    linarith only [Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le f sf,mark_opposite k (angle_domain sf)]
  · rw [ite_eq_right both,add_zero]
    have a : (f.val∩Z).card≠0:=fun e=>pure ((pure_iff D hf).mpr (Finset.card_eq_zero.mp e))
    have b : (f.val∩Z).card≠2:=fun e=>both ((both_iff D xy deep f).mpr e)
    have hl : (f.val∩Z).card≤2:=(Finset.card_le_card Finset.inter_subset_right).trans (by dsimp only [Z,D];rw [deep,Finset.card_pair xy])
    have one1 : (f.val∩deepSites D.center).card=1:=by change (f.val∩Z).card=1;omega
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D _ _ (fun _ h=>mark_single k h) hU f one1

private theorem line (whole : originalBlock M.root=Q M.diagram) (k : Fin 2) (i : Fin P.size) :
    inner M k (P.insideFace i)+outer M (P.outsideFace i)≤((row k).pair:ℝ)+
      (if P.insideFace i∈shellTriangles M.diagram then 2.0718-((row k).pair:ℝ) else 0):=by
  let D:=M.diagram
  by_cases pure : P.insideFace i∈shellTriangles D
  · rw [ite_eq_left pure,show ((row k).pair:ℝ)+(2.0718-((row k).pair:ℝ))=2.0718 by ring]
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.pure_pair_at M P _ _ _ (fun _=>flat_pair) whole i pure
  · rw [ite_eq_right pure,add_zero]
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i (deepSites D.center)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2)
      (Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole pure).1 (fun _=>same_edge k)

/-- The central mate is retained even when a pure face contains two shell edges.
The two deep/deep faces remain off the matched list. -/
theorem ledger (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) (u : (shellTriangles M.diagram).card≤2) {x y : Fin M.diagram.m}
    (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) (adj : VoronoiAdjacent M.diagram.center x y)
    (k : Fin 2) (i : Fin P.size) (z : Fin M.diagram.B) (cl : P.support i=O M.diagram z) :
    let D:=M.diagram
    let q:=row k
    ∃n r : ℕ,8≤n ∧ 10≤n+r ∧ r≤(shellTriangles D).card ∧
      (∑f∈layer D (Q D) 3,inner M k f)+(∑f∈layer D (Q D) 2,outer M f)+
        0.08*angleAt (O D z) (P.outsideFace i)-legBill M P z i≤
      (n:ℝ)*q.pair+(r:ℝ)*(2.0718-(q.pair:ℝ))-rebate k+
      (12-(n:ℝ))*q.single+(((shellTriangles D).card:ℝ)-r)*(1.2991-(q.single:ℝ))+
      2*((q.w:ℝ)*Real.pi+q.opposite-q.single)+(10-(n:ℝ))*0.7984:=by
  let D:=M.diagram
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let A:=shellTriangles D
  let Y:=bothDeep D x y
  let q:=row k
  let c:=inner M k
  let d:=outer M
  let delta:=0.08*angleAt (O D z) (P.outsideFace i)-legBill M P z i
  obtain ⟨V,many,inj,sub,multiplicity⟩:=representatives M P whole size u {i} (by
    intro a ha b hb _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)
  have member : i∈V:=sub (Finset.mem_singleton_self i)
  let I:=V.image P.insideFace
  let J:=V.image P.outsideFace
  have inside : I⊆F:=by
    intro f hf;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr (by change ↑(P.insideFace j)⊆Q M.diagram;rw [← whole];exact P.inside_subset j)
  have outside : J⊆G:=by
    have all : Finset.image P.outsideFace Finset.univ=G:=by dsimp only [G];rw [← whole];exact Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole
    dsimp only [J];rw [all.symm];exact Finset.subset_iff.mpr (by intro x hx;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx;exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have ic : I.card=V.card:=Finset.card_image_of_injOn inj
  have jc : J.card=V.card:=Finset.card_image_of_injective _ (rim_faces_injective M P)
  have fc : F.card=12:=ten_faces M P hm hb whole size
  have gc : G.card=10:=by dsimp only [G,D];rw [←whole];exact (show (layer M.diagram (originalBlock M.root) 2).card=P.size from two_count M P whole).trans size
  have yc : Y.card=2:=by dsimp only [Y]; rw [both_card D xy deep, ite_eq_left adj]
  have aSub : A⊆F:=by classical exact fun f hf=>(core_iff D f).mpr ((Finset.mem_filter.mp hf).2.trans (fun _ h=>(Finset.mem_filter.mp h).1))
  have dx : x∈deepSites D.center:=by rw [deep];simp
  have ySub : Y⊆F\I:=by
    intro f hf
    refine Finset.mem_sdiff.mpr ⟨at_deep D dx (Finset.mem_filter.mp hf).2.1,?_⟩
    intro hit;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hit
    have two:=(both_iff D xy deep _).mp hf
    by_cases pure : P.insideFace j∈A
    · have void:=(DiskCovering.N30.Lower.B18.TwoEars.pure_iff D ((core_iff D _).mpr (by change ↑(P.insideFace j)⊆Q M.diagram;rw [← whole];exact P.inside_subset j))).mp pure
      rw [void,Finset.card_empty] at two;omega
    · have one:=(Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole pure).1;dsimp only [D] at two;omega
  have remainA : (F\I)∩A=A\I:=by
    ext f;simp only [Finset.mem_inter,Finset.mem_sdiff]
    exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨aSub h.1,h.2⟩,h.1⟩⟩
  have aCount:=Finset.card_sdiff_add_card_inter A I
  rw [Finset.inter_comm A I] at aCount
  have center:=middle_pair M P whole k i z cl
  let b:=fun f : D.Face=>if f∈A then (2.0718:ℝ)-(q.pair:ℝ) else 0
  have special : c (P.insideFace i)+d (P.outsideFace i)+delta≤(q.pair:ℝ)+b (P.insideFace i)-rebate k:=by
    change c (P.insideFace i)+d (P.outsideFace i)+0.08*angleAt (O D z) (P.outsideFace i)-legBill M P z i≤
      (if P.insideFace i∈A then (1.2991:ℝ) else (q.single:ℝ))-0.0893 at center
    by_cases pure : P.insideFace i∈A
    · rw [ite_eq_left pure] at center
      simp only [b,ite_eq_left pure,delta]
      have save : (1.2991:ℝ)-0.0893≤(q.pair:ℝ)+(2.0718-(q.pair:ℝ))-rebate k:=by
        fin_cases k <;> norm_num [q,row,rebate]
      linarith only [center,save]
    · rw [ite_eq_right pure] at center
      simp only [b,ite_eq_right pure,add_zero,delta]
      have save : (q.single:ℝ)-0.0893≤(q.pair:ℝ)-rebate k:=by fin_cases k <;> norm_num [q,row,rebate]
      linarith only [center,save]
  have tariff (j : Fin P.size) :
      c (P.insideFace j)+d (P.outsideFace j)≤(q.pair:ℝ)+b (P.insideFace j)+
        (if j=i then -rebate k-delta else 0):=by
    by_cases eq : j=i
    · subst j;rw [ite_eq_left rfl];linarith only [special]
    · rw [ite_eq_right eq,add_zero];exact line M P whole k j
  have pairs:=Finset.sum_le_sum (s:=V) (fun j _=>tariff j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left member,Finset.sum_const,nsmul_eq_mul] at pairs
  have icost : (∑j∈V,c (P.insideFace j))=∑f∈I,c f:=(Finset.sum_image inj).symm
  have ocost : (∑j∈V,d (P.outsideFace j))=∑f∈J,d f:=(Finset.sum_image (rim_faces_injective M P).injOn).symm
  have bcost : (∑j∈V,b (P.insideFace j))=((I∩A).card:ℝ)*(2.0718-(q.pair:ℝ)):=by
    rw [←Finset.sum_image inj];simp only [b,I,Finset.sum_ite_mem,Finset.sum_const,nsmul_eq_mul]
  rw [icost,ocost,bcost] at pairs
  have left:=Finset.sum_le_sum (s:=F\I) (fun f hf=>core_face M xy deep k f (Finset.mem_sdiff.mp hf).1)
  change (∑f∈F\I,c f)≤∑f∈F\I,((q.single:ℝ)+(if f∈A then 1.2991-(q.single:ℝ) else 0)+
    (if f∈Y then (q.w:ℝ)*Real.pi+q.opposite-q.single else 0)) at left
  simp only [Finset.sum_add_distrib,Finset.sum_ite_mem,Finset.inter_eq_right.mpr ySub,remainA,Finset.sum_const,nsmul_eq_mul,yc,Nat.cast_ofNat] at left
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have right:=Finset.sum_le_sum (s:=G\J) (fun f hf=>two_face D 0.528 0.7984 (fun _ h=>rim_scalar h)
    (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le (Finset.mem_sdiff.mp hf).1)
  change (∑f∈G\J,d f)≤∑_∈G\J,(0.7984:ℝ) at right
  rw [Finset.sum_const,nsmul_eq_mul] at right
  have ci : ((F\I).card:ℝ)=12-V.card:=by
    have h:=Finset.card_sdiff_add_card_eq_card inside;rw [fc,ic] at h
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  have co : ((G\J).card:ℝ)=10-V.card:=by
    have h:=Finset.card_sdiff_add_card_eq_card outside;rw [gc,jc] at h
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  have ca : ((A\I).card:ℝ)=(A.card:ℝ)-(I∩A).card:=eq_sub_of_add_eq (by exact_mod_cast aCount)
  rw [ci,ca] at left;rw [co] at right
  refine ⟨V.card,(I∩A).card,many,multiplicity,Finset.card_le_card Finset.inter_subset_right,?_⟩
  change (∑f∈F,c f)+(∑f∈G,d f)+_-_≤_
  dsimp only [delta] at pairs
  linarith only [pairs,left,right,Finset.sum_sdiff (f:=c) inside,Finset.sum_sdiff (f:=d) outside]

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem ordered (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) {x y : Fin M.diagram.m} (xy : x≠y) (deep : deepSites M.diagram.center={x,y})
    (adj : VoronoiAdjacent M.diagram.center x y) (ulo : 1≤(shellTriangles M.diagram).card)
    (uhi : (shellTriangles M.diagram).card≤2) {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span)
    (touch : N M.diagram (N M.diagram A.i)=A.j) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius M.diagram A.j≤3.76)
    (one : (spokes M P A.j).card=1) : False:=by
  let D:=M.diagram
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let u:=(shellTriangles D).card
  let k : Fin 2:=if u=1 then 0 else 1
  let w:ℝ:=(row k).w
  obtain ⟨i,eq,cl,cuts,_⟩:=single_patch M P whole A A.j (Or.inl ⟨touch,rfl⟩) one
  have costs : SingleCosts M A A.j (P.vertex i) (P.vertex (finRotate P.size i)) ∨
      SingleCosts M A A.j (P.vertex (finRotate P.size i)) (P.vertex i):=by
    rcases cuts with ⟨_,_,left⟩|⟨_,_,right⟩
    · exact Or.inl left
    · exact Or.inr right
  have demand:=boundary M P hm hb whole size uhi A touch small i eq costs
  obtain ⟨n,r,many,count,present,cap⟩:=ledger M P hm hb whole size uhi xy deep adj k i A.j cl
  have zc : (deepSites D.center).card=2:=by rw [deep,Finset.card_pair xy]
  have full:=Classification.B17Profile.Path.SeventeenProfile.full_deep_angles D
  change (∑f∈F,sector D (deepSites D.center) f)=((deepSites D.center).card:ℝ)*(2*Real.pi) at full
  rw [zc,Nat.cast_ofNat] at full
  have weighted : (∑f∈F,inner M k f)=(∑f∈F,area f upperRadius)+4*Real.pi*w:=by
    dsimp only [inner,F,D,w];simp only [Finset.sum_add_distrib,←Finset.mul_sum];rw [full];ring
  change floorBill≤(∑f∈F,area f upperRadius)+(∑f∈G,outer M f)+_-_ at demand
  change (∑f∈F,inner M k f)+(∑f∈G,outer M f)+_-_≤_ at cap
  rw [weighted] at cap
  have bill : floorBill+4*Real.pi*w≤(n:ℝ)*(row k).pair+(r:ℝ)*(2.0718-((row k).pair:ℝ))-rebate k+
      (12-(n:ℝ))*(row k).single+((u:ℝ)-r)*(1.2991-((row k).single:ℝ))+
      2*(((row k).w:ℝ)*Real.pi+(row k).opposite-(row k).single)+(10-(n:ℝ))*0.7984:=by linarith only [cap,demand]
  have cr : (10:ℝ)≤(n:ℝ)+r:=by exact_mod_cast count
  have nr : (8:ℝ)≤n:=by exact_mod_cast many
  have rr : (r:ℝ)≤(u:ℝ):=by exact_mod_cast present
  have r0 : (0:ℝ)≤r:=by positivity
  have ux : u=1 ∨ u=2:=by change 1≤u at ulo;change u≤2 at uhi;omega
  rcases ux with h|h
  · norm_num [floorBill,w,k,h,row,rebate] at bill
    have rr' : (r:ℝ)≤1:=by simpa [h] using rr
    linarith only [bill,rr',cr,nr,r0,Real.pi_gt_d6,Real.pi_lt_d6]
  · norm_num [floorBill,w,k,h,row,rebate] at bill
    have rr' : (r:ℝ)≤2:=by simpa [h] using rr
    linarith only [bill,rr',cr,nr,r0,Real.pi_gt_d6,Real.pi_lt_d6]

/-- Ten shell sites and two deep sites leave at most one original outer ear. -/
theorem ten_at_most_one (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10) {x y : Fin M.diagram.m}
    (xy : x≠y) (deep : deepSites M.diagram.center={x,y}) : ears M.diagram≤1:=by
  let D:=M.diagram
  have twoMax:=DiskCovering.N30.Lower.B18.OriginalEars.at_most_two M hm hb
  by_contra! bad
  have two : ears D=2:=by dsimp only [D];omega
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  obtain ⟨A⟩:=two_cuts D (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1 M.root two
  obtain ⟨z,touch,_,_,small⟩:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.ten_shared M P hm hb two whole size xy deep A
  obtain ⟨adj,ulo,uhi,_⟩:=ten_shape M P hm hb two whole size xy deep
  have one:=Nat.le_antisymm (DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double.at_most_one M P hm hb whole size uhi A z touch small)
    (DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Zero.has_shell M P hm hb whole size uhi A z touch small)
  have physical : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D z=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (D.center (O D z)):=by
    rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius,show (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]];ring
  rw [←physical] at small
  rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ordered M P hm hb whole size xy deep adj ulo uhi A h small one
  · exact ordered M P hm hb whole size xy deep adj ulo uhi (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.swap D A) h small one

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Single
