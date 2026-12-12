module

public import DiskCovering.N30.Lower.B18.Ears.Widths
meta import DiskCovering.N30.Lower.B18.Ears.Widths

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B18.TwoEars.Endpoints
noncomputable section

structure Box where
  x : ℚ
  X : ℚ
  y : ℚ
  Y : ℚ
  t : ℚ
  T : ℚ

def Box.gap (r : Box):=max 0 (max (r.x-r.Y) (r.y-r.X))
def Box.leg (r : Box):=r.gap^2+4*r.x*r.y*(loSin (r.t/2) (r.T/2))^2
def Box.bill (r : Box) (reb : ℚ):=r.x*r.y*loSin r.t r.T/2+0.095*r.leg+reb+2.485-9.5*r.T
def Box.h (r : Box) (reb : ℚ):=((⌊100000*(r.bill reb/0.86)⌋:ℤ):ℚ)/100000
def Box.ok (r : Box) (reb : ℚ):Bool:=
  let h:=r.h reb
  decide (0≤r.x ∧ 0≤r.y ∧ |mid r.t r.T|≤7 ∧ |mid (r.t/2) (r.T/2)|≤7 ∧
    (4<r.leg ∨ 3.141593≤r.t+h ∨ (0<h ∧ h<3.14159 ∧ |mid h h|≤7 ∧ |mid (r.t+h) (r.T+h)|≤7 ∧
      r.Y*hiSin (r.t+h) (r.T+h)<r.x*loSin h h)))

def Box.axis (r : Box):Fin 3:=
  if 8*(r.T-r.t)≥(r.Y-r.y)/2 ∧ 8*(r.T-r.t)≥(r.X-r.x)/4 then 0 else
  if (r.Y-r.y)/2≥(r.X-r.x)/4 then 1 else 2

def Box.children (r : Box) : Fin 3→Box×Box
  | 0=>({r with T:=mid r.t r.T},{r with t:=mid r.t r.T})
  | 1=>({r with Y:=mid r.y r.Y},{r with y:=mid r.y r.Y})
  | 2=>({r with X:=mid r.x r.X},{r with x:=mid r.x r.X})

def tree (reb : ℚ):ℕ→Box→Bool
  | 0,r=>r.ok reb
  | k+1,r=>r.ok reb || (tree reb k (r.children r.axis).1 && tree reb k (r.children r.axis).2)

def initial (j : Fin 8) : Box:=⟨Classification.B17Profile.Switch.SeventeenProfile.q-1,3.76,low j,min (high j) Classification.B17Profile.Switch.SeventeenProfile.q,0.36,0.5654⟩

theorem checked : ∀ j : Fin 8,tree (allowance j) 32 (initial j)=true:=by native_decide

def Fits (r : Box) (x y t : ℝ):=
  ((r.x:ℝ)≤x ∧ x≤(r.X:ℝ)) ∧ ((r.y:ℝ)≤y ∧ y≤(r.Y:ℝ)) ∧ ((r.t:ℝ)≤t ∧ t≤(r.T:ℝ))

theorem choose_half (r : Box) (k : Fin 3) {x y t : ℝ} (fit : Fits r x y t) :
    Fits (r.children k).1 x y t ∨ Fits (r.children k).2 x y t:=by
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩:=fit
  fin_cases k
  · rcases le_total t (mid r.t r.T:ℝ) with lo|hi
    · exact Or.inl ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,lo⟩
    · exact Or.inr ⟨⟨xl,xu⟩,⟨yl,yu⟩,hi,tu⟩
  · rcases le_total y (mid r.y r.Y:ℝ) with lo|hi
    · exact Or.inl ⟨⟨xl,xu⟩,⟨yl,lo⟩,tl,tu⟩
    · exact Or.inr ⟨⟨xl,xu⟩,⟨hi,yu⟩,tl,tu⟩
  · rcases le_total x (mid r.x r.X:ℝ) with lo|hi
    · exact Or.inl ⟨⟨xl,lo⟩,⟨yl,yu⟩,tl,tu⟩
    · exact Or.inr ⟨⟨hi,xu⟩,⟨yl,yu⟩,tl,tu⟩

theorem angle_upper {t a v h : ℝ} (S : CutAngles t a v) (pos : 0<h) (_small : h<Real.pi)
    (compare : S.y*Real.sin (t+h)<S.x*Real.sin h) : a≤h:=by
  have st:=Real.sin_pos_of_pos_of_lt_pi S.tx (by linarith only [S.sum,S.ax])
  have sa:=Real.sin_pos_of_pos_of_lt_pi S.ax (by linarith only [S.sum,S.tx])
  have y0 : 0<S.y:=(by norm_num [floorR] : (0:ℝ)<(floorR:ℝ)).trans_le S.flr
  have ratio : S.x*Real.sin a=S.y*Real.sin (t+a):=by
    apply mul_left_cancel₀ S.rod_pos.ne'
    linear_combination S.y*S.atE-S.x*S.atC
  have bigger:=mul_lt_mul_of_pos_right compare sa
  have id : (S.y*Real.sin (t+h)-S.x*Real.sin h)*Real.sin a=S.y*Real.sin t*Real.sin (a-h):=by
    rw [Real.sin_add] at ratio
    rw [Real.sin_add,Real.sin_sub]
    linear_combination -Real.sin h*ratio
  by_contra! nope
  have sign:=Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr nope) (show a-h<Real.pi by linarith only [S.sum,S.tx,pos])
  linarith only [mul_pos (mul_pos y0 st) sign,bigger,id]

theorem box_bounds {t a v : ℝ} (S : CutAngles t a v) (r : Box) (fit : Fits r S.x S.y t)
    (xpos : 0≤r.x) (ypos : 0≤r.y) (m1 : |mid r.t r.T|≤7) (m2 : |mid (r.t/2) (r.T/2)|≤7)
    (quad : S.rod^2=(S.x-S.y)^2+4*S.x*S.y*(Real.sin (t/2))^2) :
    (r.leg:ℝ)≤S.rod^2 ∧ (r.x:ℝ)*(r.y:ℝ)*(loSin r.t r.T:ℝ)/2≤v:=by
  obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩:=fit
  have x0 : 0≤(r.x:ℝ):=Rat.cast_nonneg.mpr xpos
  have y0 : 0≤(r.y:ℝ):=Rat.cast_nonneg.mpr ypos
  have xy:=mul_le_mul xl yl y0 (x0.trans xl)
  have st:= (enclosure r.t r.T m1 tl tu (Real.sin_nonneg_of_nonneg_of_le_pi S.tx.le (by linarith only [S.ax,S.sum]))).1
  have sh:= (enclosure (r.t/2) (r.T/2) m2
      (by push_cast;exact div_le_div_of_nonneg_right tl (by norm_num))
      (by push_cast;exact div_le_div_of_nonneg_right tu (by norm_num))
      (Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg S.tx.le (by norm_num))
        ((div_le_self S.tx.le (by norm_num)).trans (by linarith only [S.ax,S.sum])))).1
  have g : (r.gap:ℝ)≤|S.x-S.y|:=by
    simp only [Box.gap,Rat.cast_max,Rat.cast_zero,Rat.cast_sub,max_le_iff]
    exact ⟨abs_nonneg _,by linarith only [xl,yu,le_abs_self (S.x-S.y)],by linarith only [yl,xu,neg_le_abs (S.x-S.y)]⟩
  have gg : (r.gap:ℝ)^2≤(S.x-S.y)^2:=by
    simpa only [sq_abs] using pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _)) g 2
  have half0 : 0≤(loSin (r.t/2) (r.T/2):ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
  have prod:=mul_le_mul xy (pow_le_pow_left₀ half0 sh 2) (sq_nonneg _) (mul_nonneg (x0.trans xl) (y0.trans yl))
  have leg : (r.leg:ℝ)≤S.rod^2:=by
    dsimp only [Box.leg]
    push_cast
    linarith only [gg,mul_le_mul_of_nonneg_left prod (by norm_num : (0:ℝ)≤4),quad]
  have val:=mul_le_mul xy st (Rat.cast_nonneg.mpr (le_max_left _ _)) (mul_nonneg (x0.trans xl) (y0.trans yl))
  exact ⟨leg,by linarith only [val,S.measured]⟩

theorem ray_support {t a v : ℝ} (S : CutAngles t a v) (j : Fin 8) (fit : Fits (initial j) S.x S.y t)
    (quad : S.rod^2=(S.x-S.y)^2+4*S.x*S.y*(Real.sin (t/2))^2) :
    -2.485+9.5*t≤v-0.86*a+0.095*S.rod^2+(allowance j:ℝ):=by
  let reb:=allowance j
  let due:=-2.485+9.5*t≤v-0.86*a+0.095*S.rod^2+(reb:ℝ)
  have leaf (r : Box) (fit : Fits r S.x S.y t) (yes : r.ok reb=true) : due:=by
    obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩:=fit
    dsimp only [Box.ok] at yes
    obtain ⟨xpos,ypos,m1,m2,done⟩:=of_decide_eq_true yes
    have x0 : 0≤(r.x:ℝ):=Rat.cast_nonneg.mpr xpos
    have y0 : 0≤(r.y:ℝ):=Rat.cast_nonneg.mpr ypos
    obtain ⟨leg,val⟩:=box_bounds S r ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩ xpos ypos m1 m2 quad
    rcases done with impossible|ok
    · have bad : 4<(r.leg:ℝ):=by exact_mod_cast impossible
      have limit:=pow_le_pow_left₀ S.rod_pos.le S.rod_hi 2
      linarith only [limit,leg,bad]
    let h:=r.h reb
    have high : a≤(h:ℝ):=by
      rcases ok with pi|⟨pos,cap,inside,outside,strict⟩
      · have e : 3.141593≤(r.t:ℝ)+(h:ℝ):=by simpa [Rat.cast_ofScientific] using Rat.cast_le (K:=ℝ).mpr pi
        linarith only [e,tl,S.sum,Real.pi_lt_d6]
      have pos' : 0<(h:ℝ):=Rat.cast_pos.mpr pos
      have small : (h:ℝ)<Real.pi:=by
        have e : (h:ℝ)<3.14159:=by simpa [Rat.cast_ofScientific] using Rat.cast_lt (K:=ℝ).mpr cap
        linarith only [e,Real.pi_gt_d6]
      by_cases stop : Real.pi≤t+(h:ℝ)
      · linarith only [S.sum,stop]
      have H:= (enclosure h h inside le_rfl le_rfl (Real.sin_nonneg_of_nonneg_of_le_pi pos'.le small.le)).1
      have T:=(enclosure (r.t+h) (r.T+h) outside (by push_cast;linarith only [tl]) (by push_cast;linarith only [tu])
        (Real.sin_nonneg_of_nonneg_of_le_pi (add_pos S.tx pos').le (le_of_not_ge stop))).2
      have e : (r.Y:ℝ)*(hiSin (r.t+h) (r.T+h):ℝ)<(r.x:ℝ)*(loSin h h:ℝ):=by exact_mod_cast strict
      exact angle_upper S pos' small ((mul_le_mul yu T (Real.sin_nonneg_of_nonneg_of_le_pi (add_pos S.tx pos').le (le_of_not_ge stop)) ((y0.trans yl).trans yu)).trans_lt
        (e.trans_le (mul_le_mul xl H (Rat.cast_nonneg.mpr (le_max_left _ _)) (x0.trans xl))))
    have floor : 0.86*h≤r.bill reb:=by
      have hbound:=Int.floor_le (100000*(r.bill reb/0.86))
      dsimp only [h,Box.h]
      norm_num at hbound ⊢
      linarith only [hbound]
    have floorR' : 0.86*(h:ℝ)≤(r.x:ℝ)*(r.y:ℝ)*(loSin r.t r.T:ℝ)/2+0.095*(r.leg:ℝ)+(reb:ℝ)+2.485-9.5*(r.T:ℝ):=by
      dsimp only [Box.bill] at floor
      have hR:=Rat.cast_le (K:=ℝ).mpr floor
      push_cast [Rat.cast_ofScientific] at hR
      exact hR
    dsimp only [due]
    linarith only [val,S.measured,high,floorR',leg,tu]
  have visit (n : ℕ) (r : Box) (here : Fits r S.x S.y t) (yes : tree reb n r=true) : due:=by
    induction n generalizing r with
    | zero=>exact leaf r here yes
    | succ n ih=>
      simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at yes
      rcases yes with ok|⟨l,u⟩
      · exact leaf r here ok
      rcases choose_half r r.axis here with low|up
      · exact ih _ low l
      · exact ih _ up u
  exact visit 32 (initial j) fit (checked j)

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq length_vsub_swap vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

theorem face_checked : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree (1/2) (-0.86) 0.095 0 1.59 28 true 0 3.1416 0 3.1416=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem original (hU : D.rho<upperRadius) {f : Subscribers D} {c j : Fin D.B}
    (ne : O D c≠O D j) (cm : O D c∈f.val.val) (jm : O D j∈f.val.val) :
    area f.val upperRadius+(1/2)*sector D (Q D) f.val-0.86*angleAt (O D c) f.val+
      0.095*(length (vsub (D.center (O D j)) (D.center (O D c)))/upperRadius)^2≤1.59:=by
  have a:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.original_with D (-0.86) 0.095 1.59 (by norm_num) (fun x y hx hy ht=>by
    have z:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.supported (1/2) (-0.86) 0.095 0 1.59 (by norm_num) (by norm_num) (by norm_num) face_checked hx hy ht
    norm_num only [Rat.cast_neg,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_zero] at z
    linarith only [z])
    hU (f:=f) ne cm jm
  linarith only [a]

theorem region (hU : D.rho<upperRadius) (i : Fin D.B) :
    (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D i ∧ DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D i≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=by
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have qi : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius:=by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]
  have norm : length (D.center (O D i))≤1:=(sq_le_sq₀ (length_nonneg _) (by norm_num)).mp (by
    rw [length_sq];nlinarith only [D.radial_wall (O D i),sq_nonneg D.rho])
  rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius,qi]
  constructor
  · rw [le_div_iff₀ ur,show (1/upperRadius-1)*upperRadius=1-upperRadius by field_simp [ur.ne']]
    exact (sub_le_sub_left hU.le 1).trans (boundary_center_far D.covering (D.boundary.owner_boundary i))
  · exact div_le_div_of_nonneg_right norm ur.le

theorem original_square (c b : Point) {a v : ℝ} (S : CutAngles (angle c b) a v)
    (X : S.x=length c/upperRadius) (Y : S.y=length b/upperRadius)
    (B : S.rod=length (vsub b c)/upperRadius) :
    S.rod^2=(S.x-S.y)^2+4*S.x*S.y*(Real.sin (angle c b/2))^2:=by
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have hc : 0<length c:=(mul_pos (by norm_num [floorR] : 0<(floorR:ℝ)) ur).trans_le ((le_div_iff₀ ur).mp (X ▸ S.flo))
  obtain ⟨α,_,hcα⟩:=DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.exists_phase hc
  have hbα:=DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase (q:=b) hc hcα
  have chord:=DiskCovering.Geometry.Wheel.PolarChordDistance.sqDist_polar_halfangle hcα hbα (eta:=angle c b)
    (by rw [show α+DiskCovering.Geometry.Basic.SignedAngle.value c b-α=DiskCovering.Geometry.Basic.SignedAngle.value c b by ring,DiskCovering.Geometry.Basic.SignedAngle.cos_value])
  have id : length (vsub b c)^2=(length c-length b)^2+4*length c*length b*(Real.sin (angle c b/2))^2:=by
    have L : length (vsub b c)^2=sqDist c b:=by rw [length_vsub_swap];exact length_sq _
    rw [L,chord]
    linear_combination (length c-length b)^2*(Real.sin_sq_add_cos_sq (angle c b/2))
  rw [X,Y,B]
  field_simp [ur.ne']
  nlinarith only [id]

theorem ray (hU : D.rho<upperRadius) (i j : Fin D.B) (t : ℝ) (eq : t=angle (D.center (O D i)) (D.center (O D j)))
    (det : cross (D.center (O D i)) (D.center (O D j))≠0)
    (width : 0.36≤t ∧ t≤0.5654) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D i≤3.76)
    (rod : length (vsub (D.center (O D j)) (D.center (O D i)))≤2*upperRadius) :
    let a:=D.center (O D i);
    let b:=D.center (O D j);
    -2.485+9.5*t≤|cross a b|/(2*upperRadius^2)-0.86*eta D i j+0.095*(length (vsub b a)/upperRadius)^2+DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value D j := by
  let c:=D.center (O D i);let b:=D.center (O D j)
  obtain ⟨s,yl,yu,reb⟩:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.band D hU j
  have xl:=(region D hU i).1
  have yl0:=(region D hU j).1
  have yu0:=(region D hU j).2
  have l : (floorR:ℝ)≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1:=by norm_num [floorR,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  obtain ⟨S,X,Y,B⟩:=located_angles c b det (eq ▸ width.2) (l.trans xl) (l.trans yl0) rod
  have normalized:=original_square c b S X Y B
  have fit : Fits (initial s) S.x S.y (angle c b):=by
    rw [X,Y];dsimp only [Fits,initial]
    simp only [Rat.cast_min,Rat.cast_sub,Rat.cast_one,Rat.cast_ofScientific,le_min_iff]
    exact ⟨⟨xl,small⟩,⟨yl,yu,yu0⟩,eq ▸ width⟩
  have p:=ray_support S s fit normalized
  rw [B,←eq] at p
  dsimp only [eta] at *
  linarith only [p,reb]

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B16Profile.SixteenProfile
open B16.StarFaceGeometry B16.StarAngleSupport DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section

private theorem strong {d : ℝ} (d0 : 0≤d) (d1 : d≤1) :
    chordCapacity 0 d+chordCapacity (-1.36) d≤1.348:=by
  apply Classification.B16Profile.SixteenProfile.OnePath.joint_at (p:=1.36) (by norm_num) d0 d1
  · intro a ha
    exact Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.68) (C:=0.674) (by norm_num) (by norm_num) (by native_decide) ha
  · intro a lo _
    by_cases l : a≤1
    · linarith only [Real.sin_le lo,l]
    · linarith only [Real.sin_le_one a,le_of_not_ge l]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem core (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (whole : originalBlock M.root=Q M.diagram) (size : P.size=10) (u : (shellTriangles M.diagram).card≤2)
    (z : Fin M.diagram.B) :
    let D:=M.diagram
    (∑ f∈layer D (Q D) 3,area f upperRadius)+
      (∑ f∈layer D (Q D) 2,(collarDue D f-0.86*angleAt (O D z) f))≤23.632-0.7506*((spokes M P z).card:ℝ):=by
  let D:=M.diagram
  let C:=O D z
  let F:=layer D (Q D) 3
  let G:=layer D (Q D) 2
  let K:=spokes M P z
  let d:=fun f : D.Face=>collarDue D f-0.86*angleAt C f
  let c:=fun f : D.Face=>area f upperRadius
  obtain ⟨V,many,inj,sub,_⟩:=representatives M P whole size u K (inside_injective M P z)
  let I:=V.image P.insideFace
  let J:=V.image P.outsideFace
  have pairAt (i : Fin P.size) (p fee : ℝ) (price : ∀ δ : ℝ,0≤δ → δ≤1 →chordCapacity 0 δ+chordCapacity (-p) δ≤fee) :
      c (P.insideFace i)+(area (P.outsideFace i) upperRadius-p*sector D (Finset.univ\Q D) (P.outsideFace i))≤fee:=by
    by_cases pure : P.insideFace i∈shellTriangles D
    · have pay:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.pure_pair_at M P 0 p fee price whole i pure
      simpa only [zero_mul,add_zero] using pay
    have pay:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i (deepSites D.center) (p:=p) (q:=0)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
      (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2)
      (Classification.B17Profile.Ten.SeventeenProfile.nonpure_incidence M P whole pure).1 price
    simpa only [zero_mul,add_zero] using pay
  have base (i : Fin P.size) : c (P.insideFace i)+d (P.outsideFace i)≤2.0986:=by
    dsimp only [d,collarDue]
    linarith only [pairAt i (1/2) 2.0986 (fun _=>unweighted_pair),lower_angle D C (P.outsideFace i)]
  have small (i : Fin P.size) (hit : i∈K) : c (P.insideFace i)+d (P.outsideFace i)≤1.348:=by
    let O₁:=Finset.univ\Q D
    have cl : P.support i=C:=(Finset.mem_filter.mp hit).2
    have no (k : Fin P.size) : P.vertex k∉O₁:=fun h=>(Finset.mem_sdiff.mp h).2 (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem k)).1)
    have co : C∈O₁:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out D z⟩
    have only : (P.outsideFace i).val∩O₁={C}:=by
      rw [P.outside_vertices,cl]
      ext u
      simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨e,m⟩;exact (e.resolve_left (fun h=>no _ (h ▸ m))).resolve_left (fun h=>no _ (h ▸ m))
      · rintro rfl;exact ⟨Or.inr (Or.inr rfl),co⟩
    have eq : sector D O₁ (P.outsideFace i)=angleAt C (P.outsideFace i):=by rw [sector_on,only,Finset.sum_singleton]
    have b:=pairAt i 1.36 1.348 (fun _=>strong)
    change c (P.insideFace i)+(area (P.outsideFace i) upperRadius-1.36*sector D O₁ (P.outsideFace i))≤1.348 at b
    dsimp only [d,collarDue]
    change c (P.insideFace i)+(area (P.outsideFace i) upperRadius-(1/2)*sector D O₁ (P.outsideFace i)-0.86*angleAt C (P.outsideFace i))≤1.348
    rw [eq] at b ⊢
    linarith only [b]
  have fc : F.card=12:=ten_faces M P hm hb whole size
  have gc : G.card=10:=by
    dsimp only [G,D]
    rw [←whole]
    exact (show (layer M.diagram (originalBlock M.root) 2).card=P.size from two_count M P whole).trans size
  have inside : I⊆F:=by
    intro f hf;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hf
    exact (core_iff D _).mpr (by dsimp only [D];rw [show interiorSites M.diagram.center=originalBlock M.root from whole.symm];exact P.inside_subset i)
  have outside : J⊆G:=by
    have all:=Classification.B17Profile.Path.SeventeenProfile.outer_image M P whole
    have hl2 : layer M.diagram (originalBlock M.root) 2 = G := by dsimp only [G,D];rw [whole]
    rw [show G=Finset.univ.image P.outsideFace from (all.trans hl2).symm]
    exact Finset.image_subset_image (Finset.subset_univ V)
  have ic : I.card=V.card:=Finset.card_image_of_injOn inj
  have jc : J.card=V.card:=Finset.card_image_of_injective _ (rim_faces_injective M P)
  let bill:=fun i=>c (P.insideFace i)+d (P.outsideFace i)
  have c1:=Finset.sum_le_sum (s:=V\K) (fun i _=>base i)
  have c2:=Finset.sum_le_sum (s:=K) (fun i hi=>small i hi)
  rw [Finset.sum_const,nsmul_eq_mul] at c1 c2
  have count : ((V\K).card:ℝ)+(K.card:ℝ)=V.card:=by exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have p : (∑i∈V,bill i)≤(V.card:ℝ)*2.0986-0.7506*(K.card:ℝ):=by
    linarith only [c1,c2,count,Finset.sum_sdiff sub (f:=bill)]
  simp only [bill,Finset.sum_add_distrib] at p
  have inner : (∑ i∈V,c (P.insideFace i))=∑ f∈I,c f:=(Finset.sum_image inj).symm
  have outer : (∑ i∈V,d (P.outsideFace i))=∑ f∈J,d f:=(Finset.sum_image (rim_faces_injective M P).injOn).symm
  rw [inner,outer] at p
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have ur : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have fees:=Finset.sum_le_sum (s:=F\I) (fun f _=>show c f≤1.2993 by
    change area f upperRadius≤1.2993
    linarith only [Classification.B17Profile.Marked.SeventeenProfile.scaled_face D hU.le f (f.labels_mem 0),(ten_supports (angle_domain (f.labels_mem 0))).1])
  have out:=Finset.sum_le_sum (s:=G\J) (fun f hf=>show d f≤0.8224 by
    have fee:=two_face D (1/2) 0.8224 (fun _ ha=>by linarith only [half_support ha]) ur hU.le (Finset.mem_sdiff.mp hf).1
    dsimp only [d,collarDue]
    linarith only [fee,lower_angle D C f])
  change (∑ f∈G\J,d f)≤∑ _∈G\J,(0.8224:ℝ) at out
  rw [Finset.sum_const,nsmul_eq_mul] at fees out
  have ci : ((F\I).card:ℝ)+(I.card:ℝ)=F.card:=by exact_mod_cast Finset.card_sdiff_add_card_eq_card inside
  have co : ((G\J).card:ℝ)+(J.card:ℝ)=G.card:=by exact_mod_cast Finset.card_sdiff_add_card_eq_card outside
  rw [ic,fc] at ci
  rw [jc,gc] at co
  norm_num only [Nat.cast_ofNat] at ci co
  have eight : (8:ℝ)≤V.card:=by exact_mod_cast many
  change (∑ f∈F,c f)+(∑ f∈G,d f)≤23.632-0.7506*(K.card:ℝ)
  linarith only [p,fees,out,ci,co,eight,Finset.sum_sdiff (f:=c) inside,Finset.sum_sdiff (f:=d) outside]

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double

namespace DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length length_vsub_swap vsub)
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.TwoEars.Fan
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.BoundaryFacePrices DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

include P in
theorem split (whole : originalBlock M.root=Q M.diagram) {span : MixedSpan M.diagram}
    (A : TwoCuts M.diagram span) (z : Fin M.diagram.B) (touch : Touch M.diagram A z) :
    let D:=M.diagram
    let B:=angleAt (O D z)
    (∑f∈(Finset.univ : Finset D.Face)\layer D (Q D) 0,B f)=B A.x.val+B A.y.val+(∑f∈layer D (Q D) 2,B f):=by
  let D:=M.diagram
  let G:=layer D (Q D) 2
  let U:=(Finset.univ : Finset D.Face)\layer D (Q D) 0
  let pair:=({A.x.val,A.y.val}:Finset D.Face)
  let C:=O D z
  have account:=DiskCovering.N30.Lower.B18.TwoEars.Fan.account M P whole A z touch
  have counts (f : Subscribers D) : (f.val.val∩Q D).card=1:=(Finset.mem_filter.mp f.property).2
  have cut_count (f : D.Face) (hf : f∈pair) : (f.val∩Q D).card=1:=by
    rcases Finset.mem_insert.mp hf with rfl|hit
    · exact counts A.x
    · have eq:=Finset.mem_singleton.mp hit
      rw [eq];exact counts A.y
  have dis : Disjoint pair G:=Finset.disjoint_left.mpr (fun f hf hg=>by
    have h:=cut_count f hf;have v:=(Finset.mem_filter.mp hg).2;omega)
  have sub : pair∪G⊆U:=by
    intro f hf
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,fun h=>?_⟩
    have no:=(Finset.mem_filter.mp h).2
    rcases Finset.mem_union.mp hf with left|right
    · have one:=cut_count f left;omega
    · have two:=(Finset.mem_filter.mp right).2;omega
  have zero (f : D.Face) (h : f∈U) (miss : f∉pair∪G) : angleAt C f=0:=by
    have absent : C∉f.val:=by
      intro hit
      have inStar : f∈B16.StarFaceGeometry.star D.center C:=(mem_star _ _).mpr hit
      have cap:=(Finset.card_le_card (Finset.inter_subset_left (s₁:=f.val) (s₂:=Q D))).trans f.card.le
      rcases (show (f.val∩Q D).card=0 ∨ (f.val∩Q D).card=1 ∨ (f.val∩Q D).card=2 ∨ (f.val∩Q D).card=3 by omega) with n|n|n|n
      · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩)
      · exact miss (Finset.mem_union_left _ (by rw [show pair={A.x.val,A.y.val} from rfl,←account.cutFaces];exact Finset.mem_inter.mpr ⟨inStar,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩))
      · exact miss (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩))
      · exact Finset.disjoint_left.mp account.noCore inStar (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩)
    simp [angleAt,absent]
  have eq:=Finset.sum_subset sub zero
  rw [Finset.sum_union dis,show pair={A.x.val,A.y.val} from rfl,Finset.sum_pair (show A.x.val≠A.y.val from fun e=>A.diff (Subtype.ext e))] at eq
  exact eq.symm

private theorem ordered (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) (u : (shellTriangles M.diagram).card≤2) {span : MixedSpan M.diagram} (A : TwoCuts M.diagram span)
    (touch : N M.diagram (N M.diagram A.i)=A.j) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius M.diagram A.j≤3.76)
    : (spokes M P A.j).card≤1:=by
  let D:=M.diagram
  let C:=O D A.j
  let v:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.value D
  let box:=fun f : D.Face=>area f upperRadius
  let so:=fun f : D.Face=>box f+(1/2)*sector D (Q D) f
  let p:=fun i=>D.center (O D i)
  let Z:=fun i=>cross (p i) (p (N D (N D i)))/(2*upperRadius^2)
  let T:=fun i=>edgeTurn D i+edgeTurn D (N D i)
  let leg:=fun i=>(length (vsub (p (N D (N D i))) (p i))/upperRadius)^2
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have widths:=strong_widths M P hm hb whole size u A touch
  have arc (f : Subscribers D) (i : Fin D.B) (ear : Ear D f.val i) :
      T i≤0.5654 ∧ T i=angle (p i) (p (N D (N D i))) ∧ 0<cross (p i) (p (N D (N D i))) ∧
        length (vsub (p i) (p (N D (N D i))))≤2*upperRadius:=
    ⟨(DiskCovering.N30.Lower.B18.OriginalEars.ear_geometry D hU f.property ear).t1,Classification.OwnerTriangle.double_angle D i hU,positive_cut D hU ear,
      (Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk D.radius_nonneg
        (D.witness_rods f.val ear.endpoints.1) (D.witness_rods f.val ear.endpoints.2)).trans (by linarith only [hU])⟩
  obtain ⟨wL,aL,detL,lenL⟩:=arc A.x A.i A.first
  obtain ⟨wR,aR,detR,lenR⟩:=arc A.y A.j A.second
  rw [touch] at aL detL lenL
  have swapped : cross (p A.j) (p A.i)= -cross (p A.i) (p A.j):=by dsimp [cross];ring
  have rayL:=ray D hU A.j A.i (T A.i) (aL.trans (angle_symm _ _))
    (by change cross (p A.j) (p A.i)≠0;rw [swapped];exact neg_ne_zero.mpr detL.ne') ⟨widths.1,wL⟩ small lenL
  have rayR:=ray D hU A.j (N D (N D A.j)) (T A.j) aR detR.ne' ⟨widths.2,wR⟩ small
    (by rw [length_vsub_swap];exact lenR)
  have xcost : -2.485+9.5*T A.i≤Z A.i-0.86*eta D A.j A.i+0.095*leg A.i+v A.i:=by
    dsimp only [Z,leg];rw [touch,length_vsub_swap (p A.j) (p A.i)]
    change -2.485+9.5*T A.i≤|cross (p A.j) (p A.i)|/(2*upperRadius^2)-_+_+_ at rayL
    rw [swapped,abs_neg,abs_of_pos detL] at rayL
    exact rayL
  have ycost : -2.485+9.5*T A.j≤Z A.j-0.86*eta D A.j (N D (N D A.j))+0.095*leg A.j+v (N D (N D A.j)):=by
    change -2.485+9.5*T A.j≤|cross (p A.j) (p (N D (N D A.j)))|/(2*upperRadius^2)-_+_+_ at rayR
    simpa only [abs_of_pos detR] using rayR
  have cutL : so A.x.val-0.86*angleAt C A.x.val+0.095*leg A.i≤1.59:=by
    obtain ⟨l,r⟩:=A.first.endpoints
    rw [touch] at r
    have ne : O D A.j≠O D A.i:=by rw [←touch];exact A.first.distinct.symm
    have pay:=original D hU (f:=A.x) ne r l
    change _+_-_+0.095*(length (vsub (p A.i) (p A.j))/upperRadius)^2≤_ at pay
    dsimp only [leg];rw [touch,length_vsub_swap (p A.j) (p A.i)]
    exact pay
  have cutR : so A.y.val-0.86*angleAt C A.y.val+0.095*leg A.j≤1.59:=
    original D hU (f:=A.y) A.second.distinct A.second.endpoints.1 A.second.endpoints.2
  have ang:=split M P whole A A.j (Or.inl ⟨touch,rfl⟩)
  dsimp only at ang
  rw [A.original,corner_turn D hU A.first A.second touch A.distinct] at ang
  have paid:=DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Zero.ordered_budget M P hb whole A touch
  have cap:=core M P hm hb whole size u A.j
  dsimp only at cap
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at cap
  change 20*Real.pi-14*2.3245+(v A.i+Z A.i-9.5*T A.i-so A.x.val)+
    (v (N D (N D A.j))+Z A.j-9.5*T A.j-so A.y.val)≤_ at paid
  by_contra! many
  have two : (2:ℝ)≤(spokes M P A.j).card:=by exact_mod_cast (show 2≤(spokes M P A.j).card by omega)
  linarith only [two,paid,cap,xcost,ycost,cutL,cutR,ang,Real.pi_gt_d6]

theorem at_most_one (hm : M.diagram.m=30) (hb : M.diagram.B=18) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) (u : (shellTriangles M.diagram).card≤2) {span : MixedSpan M.diagram}
    (A : TwoCuts M.diagram span) (z : Fin M.diagram.B) (touch : Touch M.diagram A z)
    (small : (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (M.diagram.center (O M.diagram z))≤3.76) : (spokes M P z).card≤1:=by
  by_cases long : 2<(spokes M P z).card
  · exact (not_lt_of_ge (DiskCovering.N30.Lower.B18.TwoEars.Fan.at_most_two M P hm hb whole size A z touch) long).elim
  have eq : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius M.diagram z=(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)*length (M.diagram.center (O M.diagram z)):=by
    rw [DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius,show (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ]];ring
  rw [←eq] at small
  rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact ordered M P hm hb whole size u A h small
  · exact ordered M P hm hb whole size u (DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.swap M.diagram A) h small

end
end DiskCovering.N30.Lower.B18.Ears.B18Actual.TwoEars.Fan.Double
