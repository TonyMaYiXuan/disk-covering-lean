module

public import DiskCovering.N30.Lower.B18.TwoEarsTurn
meta import DiskCovering.N30.Lower.B18.TwoEarsTurn

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

def slope : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨9.54,1.913,0⟩

private theorem normal_checked : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=slope) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

def mid (l u : ℚ):=(l+u)/2
def half (l u : ℚ):=(u-l)/2
def loSin (l u : ℚ) := max 0 ((Exact.Interval.RationalTrig.sinRadianBounds (mid l u)).1-half l u)
def hiSin (l u : ℚ) := min 1 ((Exact.Interval.RationalTrig.sinRadianBounds (mid l u)).2+half l u)

theorem enclosure (l u : ℚ) {a : ℝ} (within : |mid l u|≤7)
    (low : (l:ℝ)≤a) (high : a≤(u:ℝ)) (pos : 0≤Real.sin a) :
    (loSin l u:ℝ)≤Real.sin a ∧ Real.sin a≤(hiSin l u:ℝ):=by
  have e : |a-(mid l u:ℝ)|≤(half l u:ℝ):=by
    dsimp only [mid,half];push_cast;rw [abs_le];constructor <;> linarith only [low,high]
  have d:=abs_le.mp ((Real.abs_sin_sub_sin_le a (mid l u:ℝ)).trans e)
  obtain ⟨L,U⟩:=Exact.Interval.RationalTrig.sinRadian_enclosed (mid l u) within
  simp only [loSin,hiSin,Rat.cast_max,Rat.cast_min,Rat.cast_zero,Rat.cast_one,Rat.cast_add,Rat.cast_sub,max_le_iff,le_min_iff]
  exact ⟨⟨pos,by linarith only [d.1,L]⟩,⟨Real.sin_le_one _,by linarith only [d.2,U]⟩⟩

def floorR : ℚ:=3.586
def due (u b : ℚ):=2*(9.54*u+b-3.25)
def accepted (l u a b : ℚ) : Bool:=
  let sl:=loSin l u
  let al:=loSin a b
  let au:=hiSin a b
  let bl:=loSin (l+a) (u+b)
  let bu:=hiSin (l+a) (u+b)
  let K:=floorR^2*sl
  let V:=due u b
  decide (|mid l u|≤7 ∧ |mid a b|≤7 ∧ |mid (l+a) (u+b)|≤7 ∧
    (3.141593<l+a ∨ 2*au<floorR*sl ∨ 2*bu<floorR*sl ∨ V≤K ∨ V*bu≤K*al ∨ V*au≤K*bl))

def radialTree : ℕ→Bool→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,_,l,u,a,b=>accepted l u a b
  | k+1,s,l,u,a,b=>if accepted l u a b then true else
      if s then radialTree k false l u a (mid a b) && radialTree k false l u (mid a b) b
      else radialTree k true l (mid l u) a b && radialTree k true (mid l u) u a b

theorem radial_checked : radialTree 23 true 0 0.5654 0 3.1416=true:=by native_decide

/-- The normalized radii are those of the two endpoints of the same cut.
The two sine ratios retain their common chord even in a reflex owner fan. -/
structure CutAngles (t a area : ℝ) where
  x : ℝ
  y : ℝ
  rod : ℝ
  tx : 0<t
  tu : t≤0.5654
  ax : 0<a
  sum : t+a<Real.pi
  flo : (floorR:ℝ)≤x
  flr : (floorR:ℝ)≤y
  rod_pos : 0<rod
  rod_hi : rod≤2
  atC : y*Real.sin t=rod*Real.sin a
  atE : x*Real.sin t=rod*Real.sin (t+a)
  measured : 2*area=x*y*Real.sin t

theorem radial_cut {t a v : ℝ} (S : CutAngles t a v) : 9.54*t+a-3.25≤v:=by
  let m:ℝ:=floorR
  have m0 : 0≤m:=by norm_num [m,floorR]
  have x0:=m0.trans S.flo
  have y0:=m0.trans S.flr
  have st:=Real.sin_pos_of_pos_of_lt_pi S.tx (by linarith only [S.sum,S.ax])
  have sa:=Real.sin_pos_of_pos_of_lt_pi S.ax (by linarith only [S.sum,S.tx])
  have sb:=Real.sin_pos_of_pos_of_lt_pi (add_pos S.tx S.ax) S.sum
  have relation : S.x*Real.sin a=S.y*Real.sin (t+a):=by
    apply mul_left_cancel₀ S.rod_pos.ne'
    linear_combination S.y*S.atE-S.x*S.atC
  have area:=S.measured
  have v0 : 0≤2*v:=by rw [area];positivity
  have mint : m*Real.sin t≤2*Real.sin a:=
    (mul_le_mul_of_nonneg_right S.flr st.le).trans (S.atC.symm ▸ mul_le_mul_of_nonneg_right S.rod_hi sa.le)
  have mint' : m*Real.sin t≤2*Real.sin (t+a):=
    (mul_le_mul_of_nonneg_right S.flo st.le).trans (S.atE.symm ▸ mul_le_mul_of_nonneg_right S.rod_hi sb.le)
  have base : m^2*Real.sin t≤2*v:=by
    rw [area,pow_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul S.flo S.flr m0 x0) st.le
  have left : m^2*Real.sin t*Real.sin a≤2*v*Real.sin (t+a):=by
    calc
      _ ≤ (S.x^2*Real.sin t)*Real.sin a:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ m0 S.flo 2) st.le) sa.le
      _ = _:=by rw [area];linear_combination S.x*Real.sin t*relation
  have right : m^2*Real.sin t*Real.sin (t+a)≤2*v*Real.sin a:=by
    calc
      _ ≤ (S.y^2*Real.sin t)*Real.sin (t+a):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ m0 S.flr 2) st.le) sb.le
      _ = _:=by rw [area];linear_combination -S.y*Real.sin t*relation
  have leaf (l u b c : ℚ) (tl : (l:ℝ)≤t) (th : t≤(u:ℝ)) (al : (b:ℝ)≤a) (ah : a≤(c:ℝ))
      (yes : accepted l u b c=true) : 9.54*t+a-3.25≤v:=by
    dsimp only [accepted] at yes
    obtain ⟨h₁,h₂,h₃,ok⟩:=of_decide_eq_true yes
    obtain ⟨sl,_⟩:=enclosure l u h₁ tl th st.le
    obtain ⟨L,U⟩:=enclosure b c h₂ al ah sa.le
    obtain ⟨L',U'⟩:=enclosure (l+b) (u+c) h₃ (by push_cast;linarith only [tl,al]) (by push_cast;linarith only [th,ah]) sb.le
    let K:=floorR^2*loSin l u
    let B:=due u c
    have kn : 0≤(K:ℝ):=by dsimp [K,loSin];push_cast;positivity
    have lower : (K:ℝ)≤m^2*Real.sin t:=by dsimp only [K,m];push_cast;exact mul_le_mul_of_nonneg_left sl (sq_nonneg _)
    have upper : 2*(9.54*t+a-3.25)≤(B:ℝ):=by dsimp only [B,due];push_cast;linarith only [th,ah]
    rcases ok with bad|bad|bad|pay|pay|pay
    · have h : (3.141593:ℝ)<(l:ℝ)+(b:ℝ):=by
        have hc:=(Rat.cast_lt (K:=ℝ)).mpr bad
        push_cast at hc
        exact hc
      linarith only [h,tl,al,S.sum,Real.pi_lt_d6]
    · have h : 2*(hiSin b c:ℝ)<m*(loSin l u:ℝ):=by
        have hc:=(Rat.cast_lt (K:=ℝ)).mpr bad
        dsimp only [m]
        push_cast at hc
        exact hc
      linarith only [h,mint,mul_le_mul_of_nonneg_left sl m0,U]
    · have h : 2*(hiSin (l+b) (u+c):ℝ)<m*(loSin l u:ℝ):=by
        have hc:=(Rat.cast_lt (K:=ℝ)).mpr bad
        dsimp only [m]
        push_cast at hc
        exact hc
      linarith only [h,mint',mul_le_mul_of_nonneg_left sl m0,U']
    · have h : (B:ℝ)≤(K:ℝ):=by exact_mod_cast pay
      linarith only [lower,h,upper,base]
    · have h : (B:ℝ)*(hiSin (l+b) (u+c):ℝ)≤(K:ℝ)*(loSin b c:ℝ):=by exact_mod_cast pay
      have h₁:=mul_le_mul L lower kn sa.le
      have h₂:=mul_le_mul_of_nonneg_left U' v0
      have res : (B:ℝ)≤2*v:=le_of_mul_le_mul_right (by nlinarith only [h,h₁,h₂,left]) (sb.trans_le U')
      linarith only [res,upper]
    · have h : (B:ℝ)*(hiSin b c:ℝ)≤(K:ℝ)*(loSin (l+b) (u+c):ℝ):=by exact_mod_cast pay
      have h₁:=mul_le_mul L' lower kn sb.le
      have h₂:=mul_le_mul_of_nonneg_left U v0
      have res : (B:ℝ)≤2*v:=le_of_mul_le_mul_right (by nlinarith only [h,h₁,h₂,right]) (sa.trans_le U)
      linarith only [res,upper]
  have tree (k : ℕ) (s : Bool) (l u b c : ℚ) (tl : (l:ℝ)≤t) (th : t≤(u:ℝ)) (al : (b:ℝ)≤a) (ah : a≤(c:ℝ))
      (yes : radialTree k s l u b c=true) : 9.54*t+a-3.25≤v:=by
    induction k generalizing s l u b c with
    | zero=>exact leaf l u b c tl th al ah yes
    | succ k ih=>
      by_cases hit : accepted l u b c=true
      · exact leaf l u b c tl th al ah hit
      cases s
      · simp only [radialTree,ite_eq_right hit,Bool.false_eq_true,ite_false,Bool.and_eq_true] at yes
        rcases le_total t (mid l u:ℝ) with e|e
        · exact ih true _ _ _ _ tl e al ah yes.1
        · exact ih true _ _ _ _ e th al ah yes.2
      · simp only [radialTree,ite_eq_right hit,ite_true,Bool.and_eq_true] at yes
        rcases le_total a (mid b c:ℝ) with e|e
        · exact ih false _ _ _ _ tl th al e yes.1
        · exact ih false _ _ _ _ tl th e ah yes.2
  exact tree 23 true 0 0.5654 0 3.1416 (by simpa using S.tx.le) (by exact_mod_cast S.tu)
    (by simpa using S.ax.le) (by norm_num;linarith only [S.sum,S.tx,Real.pi_lt_d6]) radial_checked

theorem abs_cross (a b : Point) : |cross a b|=length a*length b*Real.sin (angle a b):=by
  rcases le_total 0 (cross a b) with h|h
  · rw [abs_of_nonneg h,cross_eq_of_nonneg h]
  · rw [abs_of_nonpos h,cross_eq_of_nonpos h];ring

def triangle (c b : Point) (crossed : cross c b≠0) (width : angle c b≤0.5654)
    (lc : (floorR:ℝ)≤length c/upperRadius) (lb : (floorR:ℝ)≤length b/upperRadius)
    (rod : length (vsub b c)≤2*upperRadius) :
    CutAngles (angle c b) (angle (vsub (0,0) c) (vsub b c)) (|cross c b|/(2*upperRadius^2)):=by
  let t:=angle c b
  let a:=angle (vsub (0,0) c) (vsub b c)
  let g:=angle (vsub c b) (vsub (0,0) b)
  have hU : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have vzero (p : Point) : vsub p (0,0)=p:=by ext <;> simp [vsub]
  have atc : cross (vsub (0,0) c) (vsub b c)= -cross c b:=by dsimp [cross,vsub];ring
  have atb : cross (vsub c b) (vsub (0,0) b)= -cross c b:=by dsimp [cross,vsub];ring
  have nc : cross (vsub (0,0) c) (vsub b c)≠0:=by rw [atc];exact neg_ne_zero.mpr crossed
  have nb : cross (vsub c b) (vsub (0,0) b)≠0:=by rw [atb];exact neg_ne_zero.mpr crossed
  have zeroCross : cross (vsub c (0,0)) (vsub b (0,0))≠0:=by rwa [vzero,vzero]
  have sum:=DiskCovering.Geometry.Basic.TriangleChordAngles.triangle_angle_sum zeroCross
  rw [vzero,vzero,angle_symm (vsub b c) (vsub (0,0) c),angle_symm (vsub (0,0) b) (vsub c b)] at sum
  change t+a+g=Real.pi at sum
  have sinG : Real.sin g=Real.sin (t+a):=by rw [show g=Real.pi-(t+a) by linarith only [sum],Real.sin_pi_sub]
  have sine:=abs_cross c b
  have hc : 0<length c:=lt_of_not_ge (fun h=>by
    have z:=le_antisymm h (length_nonneg c)
    rw [z,zero_mul,zero_mul] at sine
    exact (abs_pos.mpr crossed).ne' sine)
  have hb : 0<length b:=lt_of_not_ge (fun h=>by
    have z:=le_antisymm h (length_nonneg b)
    rw [z,mul_zero,zero_mul] at sine
    exact (abs_pos.mpr crossed).ne' sine)
  have aa:=abs_cross (vsub (0,0) c) (vsub b c)
  have bb:=abs_cross (vsub c b) (vsub (0,0) b)
  rw [atc,abs_neg,length_vsub_swap (0,0) c,vzero] at aa
  rw [atb,abs_neg,length_vsub_swap c b,length_vsub_swap (0,0) b,vzero] at bb
  change |cross c b|=length c*length (vsub b c)*Real.sin a at aa
  change |cross c b|=length (vsub b c)*length b*Real.sin g at bb
  rw [sinG] at bb
  have L : 0<length (vsub b c):=lt_of_not_ge (fun h=>by
    rw [le_antisymm h (length_nonneg _),mul_zero,zero_mul] at aa
    exact (abs_pos.mpr crossed).ne' aa)
  have shareC : length b*Real.sin t=length (vsub b c)*Real.sin a:=by
    apply mul_left_cancel₀ hc.ne'
    linarith only [sine,aa]
  have shareB : length c*Real.sin t=length (vsub b c)*Real.sin (t+a):=by
    apply mul_left_cancel₀ hb.ne'
    linarith only [sine,bb]
  refine ⟨_,_,length (vsub b c)/upperRadius,(angle_pos_lt_pi_of_cross_ne crossed).1,width,
    (angle_pos_lt_pi_of_cross_ne nc).1,?_,lc,lb,div_pos L hU,(div_le_iff₀ hU).mpr rod,?_,?_,?_⟩
  · linarith only [sum,(angle_pos_lt_pi_of_cross_ne nb).1]
  · convert (congrArg (fun w : ℝ=>w/upperRadius) shareC) using 1 <;> ring
  · convert (congrArg (fun w : ℝ=>w/upperRadius) shareB) using 1 <;> ring
  · rw [sine]
    field_simp [hU.ne']

theorem located_angles (c b : Point) (crossed : cross c b≠0) (width : angle c b≤0.5654)
    (lc : (floorR:ℝ)≤length c/upperRadius) (lb : (floorR:ℝ)≤length b/upperRadius)
    (rod : length (vsub b c)≤2*upperRadius) :
    ∃ S : CutAngles (angle c b) (angle (vsub (0,0) c) (vsub b c)) (|cross c b|/(2*upperRadius^2)),
      S.x=length c/upperRadius ∧ S.y=length b/upperRadius ∧ S.rod=length (vsub b c)/upperRadius:=
  ⟨triangle c b crossed width lc lb rod,rfl,rfl,rfl⟩

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ray_bill (hU : D.rho<upperRadius) {i : Fin D.B} {f : Subscribers D} (link : Ear D f.val i) :
    let j:=N D (N D i)
    let g:=edgeTurn D i+edgeTurn D (N D i)
    let V:=cross (D.center (O D i)) (D.center (O D j))/(2*upperRadius^2)
    (9.54*g+eta D i j-3.25≤V) ∧ (9.54*g+eta D j i-3.25≤V):=by
  let a:=D.center (O D i)
  let b:=D.center (O D (N D (N D i)))
  have width:=(DiskCovering.N30.Lower.B18.OriginalEars.ear_geometry D hU f.property link).t1
  have eq:=Classification.OwnerTriangle.double_angle D i hU
  change edgeTurn D i+edgeTurn D (N D i)=angle a b at eq
  dsimp only [Classification.OwnerTriangle.g,Classification.OwnerTriangle.p] at width
  dsimp only [edgeTurn] at eq ⊢
  rw [eq] at width ⊢
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have radius (k : Fin D.B) : (floorR:ℝ)≤length (D.center (O D k))/upperRadius:=by
    apply (le_div_iff₀ ur).mpr
    have low:=boundary_center_far D.covering (D.boundary.owner_boundary k)
    have acc : (floorR:ℝ)*upperRadius≤1-upperRadius:=by norm_num [floorR,upperRadius,upperRadiusQ]
    linarith only [hU,low,acc]
  have pc : 0<cross a b:=positive_cut D hU link
  have pc' : cross b a= -cross a b:=by dsimp only [cross];ring
  have rod : length (vsub a b)≤2*upperRadius:=(Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
    (D.witness_rods f.val link.endpoints.1) (D.witness_rods f.val link.endpoints.2)).trans (by linarith only [hU])
  have ea:=radial_cut (triangle a b pc.ne' width (radius _) (radius _) (by simpa only [length_vsub_swap b a] using rod))
  have eb:=radial_cut (triangle b a (by rw [pc'];exact neg_ne_zero.mpr pc.ne') (by rw [angle_symm b a];exact width)
    (radius _) (radius _) rod)
  rw [abs_of_pos pc] at ea
  rw [pc',abs_neg,abs_of_pos pc,angle_symm b a] at eb
  exact ⟨ea,eb⟩

theorem ordinary (hU : D.rho<upperRadius) (i : Fin D.B) :
    9.54*edgeTurn D i-1.913≤edgeCross D i/(2*upperRadius^2)-chordCapacity 0 (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  simpa [slope,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] using Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true slope
    (by norm_num [slope]) (by norm_num [slope]) normal_checked (Classification.B17Profile.Switch.SeventeenProfile.physical D i hU).some

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan
