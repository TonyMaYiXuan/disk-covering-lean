module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.EarNames
public import DiskCovering.N30.Lower.B18.K9.Path.Rebate
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.EarNames
meta import DiskCovering.N30.Lower.B18.K9.Path.Rebate

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_sq vsub)
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan
open TwoEars.Fan.Double (Box)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Basic.VectorAngle B16.StarFaceGeometry
noncomputable section

def rest (r : Box) := 1.388+9.6*r.T-r.x*r.y*loSin r.t r.T/2-0.36*r.leg-Path.NinePath.Rebate.rationalBill (r.Y^2)
def required (r : Box) := DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.ceil5 (rest r/1.3)
def ok (r : Box) : Bool :=
  let h:=required r
  decide (0<r.x ∧ 0<r.y ∧ |mid r.t r.T|≤7 ∧ |mid (r.t/2) (r.T/2)|≤7 ∧
    (4<r.leg ∨ h≤0 ∨ (r.T+h≤3.14159 ∧ |mid h h|≤7 ∧ |mid (r.t+h) (r.T+h)|≤7 ∧
      r.X*hiSin h h<r.y*loSin (r.t+h) (r.T+h))))

def axis (r : Box) : Fin 3:=
  if r.X-r.x≥1.3*(r.Y-r.y) ∧ r.X-r.x≥9*(r.T-r.t) then 2
  else if 1.3*(r.Y-r.y)≥9*(r.T-r.t) then 1 else 0

def tree : ℕ→Box→Bool
  | 0,r=>ok r
  | n+1,r=>ok r || (tree n (r.children (axis r)).1 && tree n (r.children (axis r)).2)

def box : Box:=⟨Classification.B17Profile.Switch.SeventeenProfile.q-1,3.805,Classification.B17Profile.Switch.SeventeenProfile.q-1,Classification.B17Profile.Switch.SeventeenProfile.q,0.285,0.5654⟩

theorem rays_checked : tree 32 box=true:=by native_decide
theorem face_checked : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.faceTree (1/2) 1.3 0.36 0 4.642 28 true 0 3.1416 0 3.1416=true:=by native_decide

theorem ray_support {t a v : ℝ} (S : CutAngles t a v) (fit : TwoEars.Fan.Double.Fits box S.x S.y t)
    (quad : S.rod^2=(S.x-S.y)^2+4*S.x*S.y*(Real.sin (t/2))^2) :
    1.388+9.6*t≤v+1.3*a+0.36*S.rod^2+Path.NinePath.Rebate.bill (S.y^2):=by
  let due:=1.388+9.6*t≤v+1.3*a+0.36*S.rod^2+Path.NinePath.Rebate.bill (S.y^2)
  have leaf (r : Box) (here : TwoEars.Fan.Double.Fits r S.x S.y t) (yes : ok r=true) : due:=by
    obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩:=here
    dsimp only [ok] at yes
    obtain ⟨px,py,m1,m2,done⟩:=of_decide_eq_true yes
    obtain ⟨leg,val⟩:=TwoEars.Fan.Double.box_bounds S r ⟨⟨xl,xu⟩,⟨yl,yu⟩,tl,tu⟩ px.le py.le m1 m2 quad
    rcases done with no|ok
    · have bad : 4<(r.leg:ℝ):=by exact_mod_cast no
      linarith only [bad,leg,pow_le_pow_left₀ S.rod_pos.le S.rod_hi 2]
    let h:=required r
    have H : (h:ℝ)≤a:=by
      rcases ok with done|⟨cap,m3,m4,strict⟩
      · exact (Rat.cast_nonpos.mpr done).trans S.ax.le
      rcases le_or_gt (h:ℝ) 0 with neg|pos
      · exact neg.trans S.ax.le
      have hh : (r.T:ℝ)+(h:ℝ)≤3.14159:=by
        have h':=(Rat.cast_le (K:=ℝ)).mpr cap
        push_cast at h'
        exact h'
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
    have rat : rest r≤1.3*h:=by
      have h0:=Int.le_ceil (100000*(rest r/1.3))
      have h1 : rest r/1.3≤h:=by
        dsimp only [h,required,DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.ceil5]
        linarith only [h0]
      rw [mul_comm]
      exact (div_le_iff₀ (by norm_num)).mp h1
    have calcR : 1.388+9.6*(r.T:ℝ)-(r.x:ℝ)*(r.y:ℝ)*(loSin r.t r.T:ℝ)/2-
        0.36*(r.leg:ℝ)-(Path.NinePath.Rebate.rationalBill (r.Y^2):ℝ)≤1.3*(h:ℝ):=by
      have h':=(Rat.cast_le (K:=ℝ)).mpr rat
      dsimp only [rest] at h'
      push_cast at h'
      exact h'
    have tax : (Path.NinePath.Rebate.rationalBill (r.Y^2):ℝ)≤Path.NinePath.Rebate.bill (S.y^2):=by
      dsimp only [Path.NinePath.Rebate.rationalBill,Path.NinePath.Rebate.bill];push_cast
      apply max_le_max_left
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (pow_le_pow_left₀ ((Rat.cast_pos.mpr py).le.trans yl) yu 2) _) (by norm_num)
    dsimp only [due]
    linarith only [calcR,H,tu,leg,val,tax]
  have visit (n : ℕ) (r : Box) (here : TwoEars.Fan.Double.Fits r S.x S.y t) (yes : tree n r=true) : due:=by
    induction n generalizing r with
    | zero=>exact leaf r here yes
    | succ n ih=>
      simp only [tree,Bool.or_eq_true,Bool.and_eq_true] at yes
      rcases yes with ok|⟨left,right⟩
      · exact leaf r here ok
      rcases TwoEars.Fan.Double.choose_half r (axis r) here with lo|hi
      · exact ih _ lo left
      · exact ih _ hi right
  exact visit 32 box fit rays_checked

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ray (hU : D.rho<upperRadius) (i j : Fin D.B) (t : ℝ) (eq : t=angle (D.center (O D i)) (D.center (O D j)))
    (det : cross (D.center (O D i)) (D.center (O D j))≠0)
    (width : 0.285≤t ∧ t≤0.5654) (small : DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.radius D i≤3.805)
    (rod : length (vsub (D.center (O D j)) (D.center (O D i)))≤2*upperRadius) :
    let a:=D.center (O D i)
    let b:=D.center (O D j)
    1.388+9.6*t≤|cross a b|/(2*upperRadius^2)+1.3*eta D i j+0.36*(length (vsub b a)/upperRadius)^2+Path.NinePath.Rebate.value D j:=by
  let c:=D.center (O D i);let b:=D.center (O D j)
  have xl:=(TwoEars.Fan.Double.region D hU i).1
  have yy:=TwoEars.Fan.Double.region D hU j
  have l : (floorR:ℝ)≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1:=by norm_num [floorR,Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ]
  obtain ⟨S,X,Y,B⟩:=located_angles c b det (eq ▸ width.2) (l.trans xl) (l.trans yy.1) rod
  have fit : TwoEars.Fan.Double.Fits box S.x S.y (angle c b):=by
    rw [X,Y];dsimp only [TwoEars.Fan.Double.Fits,box]
    simp only [Rat.cast_sub,Rat.cast_one,Rat.cast_ofScientific]
    exact ⟨⟨xl,small⟩,yy,eq ▸ width⟩
  have pay:=ray_support S fit (TwoEars.Fan.Double.original_square c b S X Y B)
  have tax : Path.NinePath.Rebate.bill (S.y^2)=Path.NinePath.Rebate.value D j:=by
    rw [Y,Path.NinePath.Rebate.value,show (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)=1/upperRadius by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadius,upperRadiusQ],div_pow,length_sq]
    congr 1
    dsimp only [b];ring
  rw [B,tax,←eq] at pay
  exact pay

theorem original (hU : D.rho<upperRadius) {f : Subscribers D} {c j : Fin D.B}
    (ne : O D c≠O D j) (cm : O D c∈f.val.val) (jm : O D j∈f.val.val) :
    area f.val upperRadius+(1/2)*sector D (Q D) f.val+1.3*angleAt (O D c) f.val+
      0.36*(length (vsub (D.center (O D j)) (D.center (O D c)))/upperRadius)^2≤4.642:=by
  apply DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.original_with D 1.3 0.36 4.642 (by norm_num) _ hU ne cm jm
  intro x y hx hy ht
  have z:=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.supported (1/2) 1.3 0.36 0 4.642 (by norm_num) (by norm_num) (by norm_num) face_checked hx hy ht
  norm_num only [Rat.cast_ofScientific,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_zero] at z
  linarith only [z]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Empty
