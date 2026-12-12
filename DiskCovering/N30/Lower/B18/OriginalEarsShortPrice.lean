module

public import DiskCovering.N30.Lower.B18.OriginalEarsAnnulus
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Price
public import DiskCovering.Geometry.Wheel.PolarChordDistance
meta import DiskCovering.N30.Lower.B18.OriginalEarsAnnulus
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Price
meta import DiskCovering.Geometry.Wheel.PolarChordDistance

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi Classification.BoundaryFacePrices
open scoped BigOperators
noncomputable section

structure ShortRate where
  ordinary : Classification.B17Profile.Switch.SeventeenProfile.Tariff
  square : ℚ
  height : ℚ
  cut : ℚ

def ShortRate.line (r : ShortRate) : ChordBill := ⟨0,r.square,r.ordinary.angle,r.height⟩
def ShortRate.rod (r : ShortRate) : RodPrice := ⟨2,r.ordinary.m,r.cut⟩

def ShortRate.leaf (r : ShortRate) (l u : ℚ) : Prop :=
  let c:=r.rod.cosUpper l
  let b:=Classification.AngleSupport.lowerRoot c 21 0 c
  let s:=Classification.ThreeEdge.Price.sine l
  let v:=Classification.ThreeEdge.Price.cosine u
  c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-upperRadiusQ^2 ∧
   upperRadiusQ^2*(r.height+r.ordinary.m*u-r.cut)≤b^2*(s*v+r.square*s^2))

instance (r : ShortRate) (l u : ℚ) : Decidable (r.leaf l u):=by unfold ShortRate.leaf;infer_instance

def ShortRate.tree (r : ShortRate) : ℕ→ℚ→ℚ→Bool
  | 0,l,u=>decide (r.leaf l u)
  | k+1,l,u=>if r.leaf l u then true else r.tree k l ((l+u)/2) && r.tree k ((l+u)/2) u

def threeRate : ShortRate := ⟨sheet,0.75,2.445,3.335⟩

structure ShortRate.Accept (r : ShortRate) : Prop where
  slope : 0<r.ordinary.m
  angle : 0≤r.ordinary.angle
  positive : 0≤r.square
  chord : cutTree r.line 15 0 32768=true
  interval : r.tree 18 0 0.5654=true
  switch : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=r.ordinary) 30 true ⟨0,32768,0,32768⟩=true

theorem three_accepted : threeRate.Accept:=by
  refine ⟨by norm_num [threeRate,sheet],by norm_num [threeRate,sheet],by norm_num [threeRate,sheet],by native_decide,by native_decide,?_⟩
  exact ordinary_checked

private theorem short_real {r : ShortRate} (ok : r.Accept) {h t d A : ℝ}
    (h0 : 0≤h) (t0 : 0≤t) (tu : t≤0.5654) (d0 : 0≤d) (du : d≤1)
    (foot : h^2+1-upperRadius^2≤2*h*Real.cos (max 0 (t/2-11/50)))
    (area : A=h^2*(Real.sin (t/2)*Real.cos (t/2))/upperRadius^2)
    (rod : h*Real.sin (t/2)≤upperRadius*d) :
    (r.ordinary.m:ℝ)*t-(r.cut:ℝ)≤A-chordCapacity (r.ordinary.angle:ℝ) d:=by
  have q0 : 0≤(r.square:ℝ):=Rat.cast_nonneg.mpr ok.positive
  have m0 : 0<(r.ordinary.m:ℝ):=Rat.cast_pos.mpr ok.slope
  have Upos : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have tariff:=chord_support r.line ⟨le_rfl,ok.positive⟩ ok.chord d0 du
  dsimp only [ShortRate.line] at tariff
  rw [Rat.cast_zero,zero_mul,zero_add] at tariff
  have leaves {l u : ℚ} (lo : 0≤l) (hi : u≤2) (left : (l:ℝ)≤t) (right : t≤(u:ℝ)) (pass : r.leaf l u) :
      (r.ordinary.m:ℝ)*t-(r.cut:ℝ)≤A-chordCapacity (r.ordinary.angle:ℝ) d:=by
    let c:=r.rod.cosUpper l
    let b:=Classification.AngleSupport.lowerRoot c 21 0 c
    let s:=Classification.ThreeEdge.Price.sine l
    let v:=Classification.ThreeEdge.Price.cosine u
    have U2 : 0<upperRadius^2:=sq_pos_of_pos Upos
    have hiR : t≤2:=right.trans (by exact_mod_cast hi)
    have bound:=Classification.ThreeEdge.Price.lower_radius r.rod h0 lo left hiR (by simpa [ShortRate.rod] using foot)
    obtain ⟨b0,bc,sep,check⟩:=pass.resolve_left bound.1
    have bh:=bound.2 bc sep
    change (b:ℝ)≤h at bh
    have b0':0≤(b:ℝ):=by exact_mod_cast b0
    obtain ⟨sl,vl⟩:=Classification.ThreeEdge.Price.half_angles lo hi left right
    have s0 : 0≤(s:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have v0 : 0≤(v:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
    have hh:=pow_le_pow_left₀ b0' bh 2
    have hcross:=mul_le_mul hh (mul_le_mul sl vl v0 (s0.trans sl)) (mul_nonneg s0 v0) (sq_nonneg h)
    have srod:=(mul_le_mul bh sl s0 h0).trans rod
    have d2:=pow_le_pow_left₀ (mul_nonneg b0' s0) srod 2
    have wd:=mul_le_mul_of_nonneg_left d2 q0
    have calcR : upperRadius^2*((r.height:ℝ)+(r.ordinary.m:ℝ)*(u:ℝ)-(r.cut:ℝ))≤
        (b:ℝ)^2*((s:ℝ)*(v:ℝ)+(r.square:ℝ)*(s:ℝ)^2):=by
      have hc := Rat.cast_le (K:=ℝ).mpr check
      have hu : upperRadius=(upperRadiusQ:ℝ) := by norm_num [upperRadius,upperRadiusQ]
      dsimp only [b,s,v]
      rw [hu]
      push_cast at hc ⊢
      exact hc
    have time:=mul_le_mul_of_nonneg_left right m0.le
    have priced : (r.height:ℝ)+(r.ordinary.m:ℝ)*t-(r.cut:ℝ)≤A+(r.square:ℝ)*d^2:=by
      have exactArea: A*upperRadius^2=h^2*(Real.sin (t/2)*Real.cos (t/2)):=(eq_div_iff U2.ne').mp area
      have H : ((r.height:ℝ)+(r.ordinary.m:ℝ)*(u:ℝ)-(r.cut:ℝ))*upperRadius^2≤
          (A+(r.square:ℝ)*d^2)*upperRadius^2:=by nlinarith only [calcR,hcross,wd,exactArea]
      have H':=(le_of_mul_le_mul_right H U2)
      linarith only [H',time]
    linarith only [priced,tariff]
  have tree (k : ℕ) (l u : ℚ) (lo : 0≤l) (hi : u≤2) (left : (l:ℝ)≤t) (right : t≤(u:ℝ))
      (pass : r.tree k l u=true) : (r.ordinary.m:ℝ)*t-(r.cut:ℝ)≤A-chordCapacity (r.ordinary.angle:ℝ) d :=by
    induction k generalizing l u with
    | zero=>exact leaves lo hi left right (of_decide_eq_true pass)
    | succ k ih=>
      by_cases yes : r.leaf l u
      · exact leaves lo hi left right yes
      · simp only [ShortRate.tree,ite_eq_right yes,Bool.and_eq_true] at pass
        have lu:=Rat.cast_le.mp (left.trans right)
        by_cases side : t≤(((l+u)/2:ℚ):ℝ)
        · exact ih l _ lo (by linarith) left side pass.1
        · exact ih _ u (by linarith) hi (le_of_not_ge side) right pass.2
  exact tree 18 0 0.5654 (by norm_num) (by norm_num) (by simpa using t0) (by exact_mod_cast tu) ok.interval

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure EarGeometry (a b : Point) (t d : ℝ) : Prop where
  t0 : 0≤t
  t1 : t≤0.5654
  d0 : 0≤d
  d1 : d≤1
  foot : (Real.sqrt (length a*length b))^2+1-upperRadius^2≤
    2*Real.sqrt (length a*length b)*Real.cos (max 0 (t/2-11/50))
  area : cross a b/(2*upperRadius^2)=
    (Real.sqrt (length a*length b))^2*(Real.sin (t/2)*Real.cos (t/2))/upperRadius^2
  rod : Real.sqrt (length a*length b)*Real.sin (t/2)≤upperRadius*d
  square : (2*upperRadius*d)^2=(length a-length b)^2+4*length a*length b*(Real.sin (t/2))^2

theorem ear_geometry (hU : D.rho<upperRadius) {f : D.Face} {i : Fin D.B}
    (hf : f∈layer D (Q D) 1) (ear : Ear D f i) :
    EarGeometry (D.center (O D i)) (D.center (O D (N D (N D i))))
      (Classification.OwnerTriangle.g D i+Classification.OwnerTriangle.g D (N D i)) (normalizedChord D upperRadius (Q D) f) := by
  let a:=point D i 0
  let b:=point D i 2
  let t:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let h:=Real.sqrt (length a*length b)
  let d:=length (vsub a b)/(2*upperRadius)
  have next : path D i 2=N D (N D i):=by rw [path_step D i 1,path_step D i 0]; rfl
  have fa : O D i∈f.val:=ear.endpoints.1
  have fb : vertex D i 2∈f.val:=by dsimp only [vertex]; rw [next]; exact ear.endpoints.2
  have ne : O D i≠vertex D i 2:=by dsimp only [vertex]; rw [next]; exact ear.distinct
  obtain ⟨z,zf,zo⟩:=Finset.not_subset.mp (mixed D f hf)
  have diff (j : Fin D.B) : z≠O D j:=fun e=>zo (e.symm ▸ D.boundary.owner_boundary j)
  let pathB : Bridge D i (path D i 2):=⟨z,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,zo⟩,
    original_pair D (diff _).symm fa zf,original_pair D (diff _) zf fb⟩
  have foot:=Classification.ShortCaps.footprint D pathB (Or.inl rfl) hU
  have hp:=Classification.OwnerTriangle.chord D i hU f ear.endpoints.1 ear.endpoints.2
  let turn:=Classification.OwnerTriangle.g D i+Classification.OwnerTriangle.g D (N D i)
  have et : turn=t:=by
    have named:=steps_turn D pathB (show 2≤D.B from by have : 7≤D.B:=D.boundary.seven_le_count D.normalizedCover D.rho_half;omega) (by decide) hU
    rw [steps,Finset.sum_image (path_injOn D i (k:=2) (by have : 7≤D.B:=D.boundary.seven_le_count D.normalizedCover D.rho_half;omega))] at named
    simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,edgeTurn,Classification.OwnerTriangle.g,
      Classification.OwnerTriangle.p,turn,t,a,b,path_step D i 0,show path D i 0=i from rfl,N] using named
  have hu : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have t0 : 0≤t:=et ▸ hp.1
  have tu : t≤0.5654:=(le_abs_self t).trans (outer_chord_gap D hU (original_pair D ne fa fb)).le
  have h0 : 0≤h:=Real.sqrt_nonneg _
  have h2 : h^2=length a*length b:=Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))
  have gm : 2*h≤length a+length b:=by
    apply (sq_le_sq₀ (by positivity) (add_nonneg (length_nonneg _) (length_nonneg _))).mp
    nlinarith only [h2,sq_nonneg (length a-length b)]
  have af : 0<length a:=(by norm_num [upperRadius,upperRadiusQ] : 0<1-upperRadius).trans_le
    ((sub_le_sub_left hU.le 1).trans (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary i)))
  have cr:=Classification.EightRim.chord (q:=b) af
  have angle : t=DiskCovering.Geometry.Basic.VectorAngle.angle a b:=(abs_of_nonneg t0).symm.trans (DiskCovering.Geometry.Basic.SignedAngle.abs_value a b)
  rw [←angle] at cr
  have d0 : 0≤d:=div_nonneg (length_nonneg _) (by positivity)
  have eLen:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f fa) (D.witness_rods f fb)
  change length (vsub a b)≤2*D.rho at eLen
  have d1 : d≤1:=(div_le_one (by positivity)).mpr (show length (vsub a b)≤2*upperRadius by linarith only [eLen,hU])
  have len : length (vsub a b)=d*(2*upperRadius):=by dsimp only [d];field_simp [hu.ne']
  have ds : 0≤Real.sin (t/2):=Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [t0]) (by linarith only [tu,Real.pi_gt_three])
  have K:=(mul_le_mul_of_nonneg_right gm ds).trans cr
  rw [len] at K
  have dt:=Real.sin_two_mul (t/2)
  rw [show 2*(t/2)=t by ring] at dt
  have ar : cross a b/(2*upperRadius^2)=h^2*(Real.sin (t/2)*Real.cos (t/2))/upperRadius^2:=by
    rw [h2,DiskCovering.Geometry.Basic.SignedAngle.cross_value]
    change length a*length b*Real.sin t/(2*upperRadius^2)=_
    rw [dt];field_simp [hu.ne']
  have pair:=chord_of_pair D (Finset.mem_filter.mp hf).2 ne.symm fb fa (out D _) (out D _) upperRadius
  rw [pair,←next]
  change EarGeometry a b turn d
  rw [et]
  refine ⟨t0,tu,d0,d1,by simpa only [Nat.reduceSub,Nat.cast_one,one_mul] using foot,ar,by linarith only [K],?_⟩
  obtain ⟨u,_,ha⟩:=DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase af
  have hb:=DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase (q:=b) af ha
  have chord:=DiskCovering.Geometry.Wheel.PolarChordDistance.sqDist_polar_halfangle ha hb (eta:=t)
    (by rw [show u+DiskCovering.Geometry.Basic.SignedAngle.value a b-u=t by dsimp only [t];ring])
  rw [show 2*upperRadius*d=length (vsub a b) by rw [len];ring,length_sq]
  change sqDist a b=_
  rw [chord]
  linear_combination (length a-length b)^2*(Real.sin_sq_add_cos_sq (t/2))

theorem ear_bill {r : ShortRate} (ok : r.Accept) (hU : D.rho<upperRadius) {f : D.Face} {i : Fin D.B}
    (hf : f∈layer D (Q D) 1) (ear : Ear D f i) :
    (r.ordinary.m:ℝ)*(Classification.OwnerTriangle.g D i+Classification.OwnerTriangle.g D (N D i))-(r.cut:ℝ) ≤
      cross (D.center (O D i)) (D.center (O D (N D (N D i))))/(2*upperRadius^2)-
        chordCapacity (r.ordinary.angle:ℝ) (normalizedChord D upperRadius (Q D) f) := by
  have geom:=ear_geometry D hU hf ear
  exact short_real ok (Real.sqrt_nonneg _) geom.t0 geom.t1 geom.d0 geom.d1 geom.foot geom.area geom.rod

end
end DiskCovering.N30.Lower.B18.OriginalEars
