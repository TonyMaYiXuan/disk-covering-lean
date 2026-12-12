module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.EarNames
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.EmptyRay
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.EarNames
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.EmptyRay

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Many
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_sq sqNorm vsub)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open TwoEars.Fan.Double (Box)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Basic.VectorAngle B16.StarFaceGeometry
noncomputable section

def tax (s : ℝ):=max 0 (0.145*(3.835^2-s))
def taxQ (s : ℚ):=max 0 (0.145*(3.835^2-s))
def rate : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨9.6,2.361,1/2⟩
theorem edge_checked : DiskCovering.N30.Lower.B18.TwoEars.Endpoints.RadiusCredit.tree (t:=rate) true taxQ 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

def credit {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (j : Fin D.B):=
  tax ((Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)^2*sqNorm (D.center (O D j)))

theorem ordinary {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius) (j : Fin D.B) :
    9.6*edgeTurn D j-2.361+credit D j+credit D (N D j)≤
      edgeCross D j/(2*upperRadius^2)-chordCapacity (1/2) (Classification.B17Profile.Switch.SeventeenProfile.chord D j):=by
  obtain ⟨S,_,_,map⟩:=Classification.B17Profile.Switch.SeventeenProfile.located_pair D j hU
  have anti : Antitone tax:=fun a b h=>max_le_max_left _ (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (by norm_num))
  have cast (s : ℚ) : tax (s:ℝ)=(taxQ s:ℝ):=by norm_num [tax,taxQ]
  have pay:=DiskCovering.N30.Lower.B18.TwoEars.Endpoints.RadiusCredit.certificate true taxQ tax anti cast (t:=rate) (by norm_num [rate]) (by norm_num [rate]) edge_checked S
  norm_num only [ite_true,rate,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at pay
  norm_num only [credit,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord]
  rcases map with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r] at pay
  · exact pay
  · linarith only [pay]

def bill (r : Box):=r.x*r.y*loSin r.t r.T/2+0.107*r.leg+taxQ (r.Y^2)+2.593-9.6*r.T
def inclination (r : Box):=((⌊100000*(bill r/0.96)⌋:ℤ):ℚ)/100000
def ok (r : Box) : Bool:=
  let h:=inclination r
  decide (0≤r.x ∧ 0≤r.y ∧ |mid r.t r.T|≤7 ∧ |mid (r.t/2) (r.T/2)|≤7 ∧
    (4<r.leg ∨ 3.141593≤r.t+h ∨ (0<h ∧ h<3.14159 ∧ |mid h h|≤7 ∧ |mid (r.t+h) (r.T+h)|≤7 ∧
      r.Y*hiSin (r.t+h) (r.T+h)<r.x*loSin h h)))

def tree : ℕ→Box→Bool
  | 0,r=>ok r
  | k+1,r=>ok r || (tree k (r.children (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty.axis r)).1 && tree k (r.children (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty.axis r)).2)

theorem rays_checked : tree 40 DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty.box=true:=by native_decide
theorem face_checked : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree (1/2) (-0.96) 0.107 0 1.579 32 true 0 3.1416 0 3.1416=true:=by native_decide

theorem ray_support {t a v : ℝ} (S : CutAngles t a v) (fit : TwoEars.Fan.Double.Fits DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty.box S.x S.y t)
    (quad : S.rod^2=(S.x-S.y)^2+4*S.x*S.y*(Real.sin (t/2))^2) :
    -2.593+9.6*t≤v-0.96*a+0.107*S.rod^2+tax (S.y^2):=by
  let due:=-2.593+9.6*t≤v-0.96*a+0.107*S.rod^2+tax (S.y^2)
  have leaf (r : Box) (fit : TwoEars.Fan.Double.Fits r S.x S.y t) (yes : ok r=true) : due:=by
    obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩:=fit
    dsimp only [ok] at yes
    obtain ⟨xpos,ypos,m1,m2,done⟩:=of_decide_eq_true yes
    have x0 : 0≤(r.x:ℝ):=Rat.cast_nonneg.mpr xpos
    have y0 : 0≤(r.y:ℝ):=Rat.cast_nonneg.mpr ypos
    obtain ⟨leg,val⟩:=TwoEars.Fan.Double.box_bounds S r ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩ xpos ypos m1 m2 quad
    rcases done with impossible|ok
    · have bad : 4<(r.leg:ℝ):=by exact_mod_cast impossible
      have limit:=pow_le_pow_left₀ S.rod_pos.le S.rod_hi 2
      linarith only [limit,leg,bad]
    set h:=inclination r with hdef
    have high : a≤(h:ℝ):=by
      rcases ok with pi|⟨pos,cap,inside,outside,strict⟩
      · have e : (3.141593:ℝ)≤(r.t:ℝ)+(h:ℝ):=by
          have c:=(Rat.cast_le (K:=ℝ)).mpr pi
          simpa only [Rat.cast_add,Rat.cast_ofScientific] using c
        linarith only [e,tl,S.sum,Real.pi_lt_d6]
      have pos' : 0<(h:ℝ):=Rat.cast_pos.mpr pos
      have small : (h:ℝ)<Real.pi:=by
        have e : (h:ℝ)<3.14159:=by
          have c:=(Rat.cast_lt (K:=ℝ)).mpr cap
          simpa only [Rat.cast_ofScientific] using c
        linarith only [e,Real.pi_gt_d6]
      by_cases stop : Real.pi≤t+(h:ℝ)
      · linarith only [S.sum,stop]
      have H:= (enclosure h h inside le_rfl le_rfl (Real.sin_nonneg_of_nonneg_of_le_pi pos'.le small.le)).1
      have T:=(enclosure (r.t+h) (r.T+h) outside (by push_cast;linarith only [tl]) (by push_cast;linarith only [tu])
        (Real.sin_nonneg_of_nonneg_of_le_pi (add_pos S.tx pos').le (le_of_not_ge stop))).2
      have e : (r.Y:ℝ)*(hiSin (r.t+h) (r.T+h):ℝ)<(r.x:ℝ)*(loSin h h:ℝ):=by exact_mod_cast strict
      exact TwoEars.Fan.Double.angle_upper S pos' small ((mul_le_mul yu T (Real.sin_nonneg_of_nonneg_of_le_pi (add_pos S.tx pos').le (le_of_not_ge stop)) ((y0.trans yl).trans yu)).trans_lt
        (e.trans_le (mul_le_mul xl H (Rat.cast_nonneg.mpr (le_max_left _ _)) (x0.trans xl))))
    have floor : 0.96*h≤bill r:=by
      have hbound:=Int.floor_le (100000*(bill r/0.96))
      dsimp only [h,inclination]
      norm_num at hbound ⊢
      linarith only [hbound]
    have floorR' : 0.96*(h:ℝ)≤(r.x:ℝ)*(r.y:ℝ)*(loSin r.t r.T:ℝ)/2+0.107*(r.leg:ℝ)+(taxQ (r.Y^2):ℝ)+2.593-9.6*(r.T:ℝ):=by
      dsimp only [bill] at floor
      have c:=(Rat.cast_le (K:=ℝ)).mpr floor
      simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_ofScientific] using c
    have reb : (taxQ (r.Y^2):ℝ)≤tax (S.y^2):=by
      dsimp only [taxQ,tax];push_cast
      exact max_le_max_left _ (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (pow_le_pow_left₀ (y0.trans yl) yu 2) _) (by norm_num))
    dsimp only [due]
    linarith only [val,high,floorR',leg,tu,reb]
  have visit (n : ℕ) (r : Box) (here : TwoEars.Fan.Double.Fits r S.x S.y t) (yes : tree n r=true) : due:=by
    induction n generalizing r with
    | zero=>exact leaf r here yes
    | succ n ih=>
      simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at yes
      rcases yes with ok|⟨l,u⟩
      · exact leaf r here ok
      rcases TwoEars.Fan.Double.choose_half r (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty.axis r) here with low|up
      · exact ih _ low l
      · exact ih _ up u
  exact visit 40 DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty.box fit rays_checked

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ray (hU : D.rho<upperRadius) (i j : Fin D.B) (t : ℝ) (eq : t=angle (D.center (O D i)) (D.center (O D j)))
    (det : cross (D.center (O D i)) (D.center (O D j))≠0)
    (width : 0.285≤t ∧ t≤0.5654) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D i≤3.805)
    (rod : length (vsub (D.center (O D j)) (D.center (O D i)))≤2*upperRadius) :
    let a:=D.center (O D i)
    let b:=D.center (O D j)
    (-2.593)+9.6*t≤|cross a b|/(2*upperRadius^2)+(-0.96)*eta D i j+0.107*(length (vsub b a)/upperRadius)^2+credit D j:=by
  let c:=D.center (O D i);let b:=D.center (O D j)
  have xl:=(TwoEars.Fan.Double.region D hU i).1
  have yy:=TwoEars.Fan.Double.region D hU j
  have l : (floorR:ℝ)≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1:=by norm_num [floorR,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  obtain ⟨S,X,Y,B⟩:=located_angles c b det (eq ▸ width.2) (l.trans xl) (l.trans yy.1) rod
  have fit : TwoEars.Fan.Double.Fits DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty.box S.x S.y (angle c b):=by
    rw [X,Y];dsimp only [TwoEars.Fan.Double.Fits,DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty.box]
    simp only [Rat.cast_sub,Rat.cast_one,Rat.cast_ofScientific]
    exact ⟨⟨xl,small⟩,yy,eq ▸ width⟩
  have pay:=ray_support S fit (TwoEars.Fan.Double.original_square c b S X Y B)
  have tax : tax (S.y^2)=credit D j:=by
    rw [Y,credit,show (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ],div_pow,length_sq]
    congr 1
    dsimp only [b];ring
  rw [B,tax,←eq] at pay
  have ee : eta D i j=angle (vsub (0,0) c) (vsub b c):=rfl
  linarith only [pay,ee]

theorem original (hU : D.rho<upperRadius) {f : Subscribers D} {c j : Fin D.B}
    (ne : O D c≠O D j) (cm : O D c∈f.val.val) (jm : O D j∈f.val.val) :
    area f.val upperRadius+(1/2)*sector D (Q D) f.val+(-0.96)*angleAt (O D c) f.val+
      0.107*(length (vsub (D.center (O D j)) (D.center (O D c)))/upperRadius)^2≤1.579:=by
  apply DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.original_with D (-0.96) 0.107 1.579 (by norm_num) _ hU ne cm jm
  intro x y hx hy ht
  have z:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.supported (1/2) (-0.96) 0.107 0 1.579 (by norm_num) (by norm_num) (by norm_num) face_checked hx hy ht
  norm_num only [Rat.cast_neg,Rat.cast_ofScientific,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_zero] at z
  linarith only [z]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Many
