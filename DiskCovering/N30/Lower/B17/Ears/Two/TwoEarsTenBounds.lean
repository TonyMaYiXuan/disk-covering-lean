module

public import DiskCovering.N30.Lower.B17.Mothers.DeepEarPrice
public import DiskCovering.N30.Lower.B17.Mothers.HighEarPrice
public import DiskCovering.N30.Lower.B18.TwoEarsZeroFace
public import DiskCovering.N30.Lower.Classification.B16Profile.ColorCounts
public import DiskCovering.N30.Lower.Classification.B16Profile.OnePathPrice
public import DiskCovering.N30.Lower.B17.Ears.Two.DoubleEars
meta import DiskCovering.N30.Lower.B17.Mothers.DeepEarPrice
meta import DiskCovering.N30.Lower.B17.Mothers.HighEarPrice
meta import DiskCovering.N30.Lower.B18.TwoEarsZeroFace
meta import DiskCovering.N30.Lower.Classification.B16Profile.ColorCounts
meta import DiskCovering.N30.Lower.Classification.B16Profile.OnePathPrice
meta import DiskCovering.N30.Lower.B17.Ears.Two.DoubleEars

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.AngleSupport
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B18
open DiskCovering.N30.Lower.Classification Classification.B16Profile.SixteenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarAngleSupport B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi
open B18.TwoEars.Fan
noncomputable section
def piBill (w : ℚ) := if 0≤w then w*3.141593 else w*3.141592

theorem pi_bound (w : ℚ) : (w:ℝ)*Real.pi≤(piBill w:ℝ) := by
  by_cases h : 0≤w
  · rw [piBill,ite_eq_left h]; push_cast
    exact mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (by exact_mod_cast h)
  · rw [piBill,ite_eq_right h]; push_cast
    exact mul_le_mul_of_nonpos_left Real.pi_gt_d6.le (by exact_mod_cast (le_of_not_ge h))
theorem face (p w cap : ℚ) (p0 : 0≤p)
    (accepted : B18.TwoEars.Fan.Zero.faceTree p w 0 0 cap 36 true 0 3.1416 0 3.1416=true)
    {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    {x y : Fin D.m} (xy : x≠y) (f : D.Face) (xf : x∈f.val) (yf : y∈f.val) :
    area f upperRadius+(p:ℝ)*angleAt x f+(w:ℝ)*angleAt y f≤cap:=by
  obtain ⟨z,zf,zx,zy⟩:=face_exists_third_label f x y
  obtain ⟨r,r0,r1,total,ar,_,_,_⟩:=B18.TwoEars.Fan.Zero.circle_data D hU f xf yf zf xy zx.symm zy.symm
  let a:=angleAt x f;let b:=angleAt y f;let c:=angleAt z f
  have A:=angle_domain xf;have B:=angle_domain yf;have C:=angle_domain zf
  have t:=B18.TwoEars.Fan.Zero.supported p w 0 0 cap p0 le_rfl le_rfl accepted A.1 B.1 (by linarith only [total,C.1])
  have sum : Real.sin (a+b)=Real.sin c:=by rw [show a+b=Real.pi-c by linarith only [total],Real.sin_pi_sub]
  change 2*Real.sin a*Real.sin b*Real.sin (a+b)+_+_+_+_≤_ at t
  rw [sum] at t
  have r2 : r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ r0 r1 2
  have h:=mul_le_mul_of_nonneg_right r2 (mul_nonneg (mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi A.1 A.2) (Real.sin_nonneg_of_nonneg_of_le_pi B.1 B.2))
    (Real.sin_nonneg_of_nonneg_of_le_pi C.1 C.2))
  rw [ar]
  norm_num only [Rat.cast_zero,zero_mul,mul_zero,add_zero] at t
  linarith only [t,h]
private theorem scalar {a : ℝ} (x c : ℚ) (test : check x c 18 0 3.142=true) (h : a∈Set.Icc 0 Real.pi) :
    faceSupport a+(x:ℝ)*a≤(c:ℝ):=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar rfl rfl test h
theorem flat_single {a : ℝ} (h : a∈Set.Icc 0 Real.pi) : faceSupport a≤1.2991:=by
  have p:=scalar 0 1.2991 (by native_decide) h
  simpa [Rat.cast_ofScientific] using p

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.AngleSupport

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Angles
open DiskCovering.N30.Lower.B18
open DiskCovering.N30.Lower.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile B16.StarFaceGeometry B18.TwoEars.Fan
open DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

structure Fees where
  a : ℚ
  b : ℚ
  xEdge : ℚ
  yEdge : ℚ
  fee : ℚ

variable (P : Fees)

def leafAt (v : ℚ) (l h a b : ℚ) : Bool:=
  decide (3.141593<l+a ∨ (|mid l h|≤7 ∧ |mid a b|≤7 ∧ |mid (l+a) (h+b)|≤7 ∧
    2*hiSin l h*hiSin a b*hiSin (l+a) (h+b)+P.a*h+P.b*b-
      P.xEdge*(loSin l h)^2-P.yEdge*(loSin a b)^2-v*(loSin (l+a) (h+b))^2≤P.fee))

def treeAt (v : ℚ) : ℕ→Bool→ℚ→ℚ→ℚ→ℚ→Bool
  | 0,_,l,h,a,b=>leafAt P v l h a b
  | n+1,s,l,h,a,b=>if leafAt P v l h a b then true else if s then
      treeAt v n false l (mid l h) a b && treeAt v n false (mid l h) h a b
    else treeAt v n true l h a (mid a b) && treeAt v n true l h (mid a b) b

abbrev tree:=treeAt P 0

theorem angle_bill_at (v : ℚ) (kv : 0≤v) (a0 : 0≤P.a) (b0 : 0≤P.b) (kx : 0≤P.xEdge) (ky : 0≤P.yEdge)
    (checked : treeAt P v 36 true 0 3.1416 0 3.1416=true) {x y : ℝ} (x0 : 0≤x) (y0 : 0≤y) (total : x+y≤Real.pi) :
    2*Real.sin x*Real.sin y*Real.sin (x+y)+(P.a:ℝ)*x+(P.b:ℝ)*y-
      (P.xEdge:ℝ)*(Real.sin x)^2-(P.yEdge:ℝ)*(Real.sin y)^2-(v:ℝ)*(Real.sin (x+y))^2≤(P.fee:ℝ):=by
  let goal:=2*Real.sin x*Real.sin y*Real.sin (x+y)+(P.a:ℝ)*x+(P.b:ℝ)*y-(P.xEdge:ℝ)*(Real.sin x)^2-(P.yEdge:ℝ)*(Real.sin y)^2-(v:ℝ)*(Real.sin (x+y))^2≤(P.fee:ℝ)
  have sx:=Real.sin_nonneg_of_nonneg_of_le_pi x0 (by linarith only [total,y0])
  have sy:=Real.sin_nonneg_of_nonneg_of_le_pi y0 (by linarith only [total,x0])
  have st:=Real.sin_nonneg_of_nonneg_of_le_pi (add_nonneg x0 y0) total
  have accept (l h a b : ℚ) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ)) (yl : (a:ℝ)≤y) (yh : y≤(b:ℝ)) (ok : leafAt P v l h a b=true) : goal:=by
    dsimp only [leafAt] at ok
    rcases of_decide_eq_true ok with bad|⟨bx,by',bt,cost⟩
    · have e : (3.141593:ℝ)<(l:ℝ)+(a:ℝ):=by simpa [Rat.cast_ofScientific] using Rat.cast_lt (K:=ℝ).mpr bad
      linarith only [e,total,xl,yl,Real.pi_lt_d6]
    have X:=enclosure l h bx xl xh sx
    have Y:=enclosure a b by' yl yh sy
    have T:=enclosure (l+a) (h+b) bt (by push_cast;linarith only [xl,yl]) (by push_cast;linarith only [xh,yh]) st
    have det:=mul_le_mul (mul_le_mul X.2 Y.2 sy (sx.trans X.2)) T.2 st (mul_nonneg (sx.trans X.2) (sy.trans Y.2))
    have cost' : 2*(hiSin l h:ℝ)*(hiSin a b:ℝ)*(hiSin (l+a) (h+b):ℝ)+(P.a:ℝ)*(h:ℝ)+(P.b:ℝ)*(b:ℝ)-
      (P.xEdge:ℝ)*(loSin l h:ℝ)^2-(P.yEdge:ℝ)*(loSin a b:ℝ)^2-(v:ℝ)*(loSin (l+a) (h+b):ℝ)^2≤(P.fee:ℝ):=by exact_mod_cast cost
    have xx:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _ : 0≤loSin l h)) X.1 2
    have yy:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _ : 0≤loSin a b)) Y.1 2
    have zz:=pow_le_pow_left₀ (Rat.cast_nonneg.mpr (le_max_left _ _ : 0≤loSin (l+a) (h+b))) T.1 2
    linarith only [mul_le_mul_of_nonneg_left zz (Rat.cast_nonneg.mpr kv),mul_le_mul_of_nonneg_left xx (Rat.cast_nonneg.mpr kx),
      mul_le_mul_of_nonneg_left yy (Rat.cast_nonneg.mpr ky),det,cost',mul_le_mul_of_nonneg_left xh (Rat.cast_nonneg.mpr a0),
      mul_le_mul_of_nonneg_left yh (Rat.cast_nonneg.mpr b0)]
  have run (n : ℕ) (s : Bool) (l h a b : ℚ) (xl : (l:ℝ)≤x) (xh : x≤(h:ℝ))
      (yl : (a:ℝ)≤y) (yh : y≤(b:ℝ)) (ok : treeAt P v n s l h a b=true) : goal:=by
    induction n generalizing s l h a b with
    | zero=>exact accept _ _ _ _ xl xh yl yh ok
    | succ n ih=>
      by_cases yes : leafAt P v l h a b=true
      · exact accept _ _ _ _ xl xh yl yh yes
      cases s
      · simp only [treeAt,ite_eq_right yes,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true] at ok
        rcases le_total y (mid a b:ℝ) with left|right
        · exact ih true _ _ _ _ xl xh yl left ok.1
        · exact ih true _ _ _ _ xl xh right yh ok.2
      · simp only [treeAt,ite_eq_right yes,↓reduceIte,Bool.and_eq_true] at ok
        rcases le_total x (mid l h:ℝ) with left|right
        · exact ih false _ _ _ _ xl left yl yh ok.1
        · exact ih false _ _ _ _ right xh yl yh ok.2
  apply run 36 true 0 3.1416 0 3.1416 _ _ _ _ checked
  · simpa using x0
  · norm_num;linarith only [total,y0,Real.pi_lt_d6]
  · simpa using y0
  · norm_num;linarith only [total,x0,Real.pi_lt_d6]

theorem angle_bill (a0 : 0≤P.a) (b0 : 0≤P.b) (kx : 0≤P.xEdge) (ky : 0≤P.yEdge)
    (checked : tree P 36 true 0 3.1416 0 3.1416=true) {x y : ℝ} (x0 : 0≤x) (y0 : 0≤y) (total : x+y≤Real.pi) :
    2*Real.sin x*Real.sin y*Real.sin (x+y)+(P.a:ℝ)*x+(P.b:ℝ)*y-
      (P.xEdge:ℝ)*(Real.sin x)^2-(P.yEdge:ℝ)*(Real.sin y)^2≤(P.fee:ℝ):=by
  simpa only [Rat.cast_zero,zero_mul,sub_zero] using angle_bill_at P 0 le_rfl a0 b0 kx ky checked x0 y0 total

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Angles

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.B16Profile.SixteenProfile Classification.B16Profile.SixteenProfile.Rim DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification Classification.B16Profile.SixteenProfile Classification.B16Profile.SixteenProfile.Rim Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile B16.StarFaceGeometry
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def core (w : Fin D.m→ℝ) (f : D.Face) :=
  area f upperRadius+∑ v∈deepSites D.center,w v*angleAt v f

theorem total (w : Fin D.m→ℝ) :
    (∑ f∈layer D (Q D) 3,core D w f)=(∑ f∈layer D (Q D) 3,area f upperRadius)+
      (∑ v∈deepSites D.center,w v)*(2*Real.pi) := by
  unfold core
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=layer D (Q D) 3) (t:=deepSites D.center),Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro v deep
  rw [←Finset.mul_sum]
  have sub : B16.StarFaceGeometry.star D.center v⊆layer D (Q D) 3:=fun f h=>at_deep D deep ((mem_star _ _).mp h)
  rw [all_angles D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1) sub]

theorem on_face (w : Fin D.m→ℝ) (f : D.Face) :
    core D w f=area f upperRadius+∑ v∈f.val∩deepSites D.center,w v*angleAt v f := by
  unfold core
  congr 1
  symm
  apply Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right
  · intro v hv
    have ne : v∉f.val:=fun h=>(Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨h,(Finset.mem_sdiff.mp hv).1⟩)
    simp [angleAt,ne]
  · intro v hv; rfl

def Double (w : Fin D.m→ℝ) (x y : Fin D.m) (cap : ℝ) : Prop :=
  ∀ f : D.Face,x∈f.val → y∈f.val →
    area f upperRadius+w x*angleAt x f+w y*angleAt y f≤cap

theorem two_value (w : Fin D.m→ℝ) {x y z : Fin D.m} (deep : deepSites D.center={x,y,z})
    (xy : x≠y) (xz : x≠z) (yz : y≠z) {f : D.Face} (no : z∉f.val) :
    core D w f=area f upperRadius+w x*angleAt x f+w y*angleAt y f := by
  have zero : angleAt z f=0:=by simp [angleAt,no]
  simp [core,deep,xy,xz,yz,zero,add_assoc]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (W : Word M P)

theorem single_value (w : Fin M.diagram.m→ℝ) (i : Index M P) :
    core M.diagram w (W.inner i)=area (W.inner i) upperRadius+
      w (W.apex i)*sector M.diagram (deepSites M.diagram.center) (W.inner i) := by
  rw [on_face,sector_on,inner_deep M P W i,Finset.sum_singleton,Finset.sum_singleton]
theorem core_sum (hk : P.size=10) (w : Fin M.diagram.m→ℝ) :
    (∑ f∈layer M.diagram (Q M.diagram) 3,core M.diagram w f)=
      (∑ f∈residue M P W,core M.diagram w f)+
      (∑ f∈shellTriangles M.diagram,core M.diagram w f)+(∑ i,core M.diagram w (W.inner i)) := by
  have used:=Finset.sum_sdiff (f:=core M.diagram w) (used_subset M P W)
  change (∑ f∈residue M P W,core M.diagram w f)+
    (∑ f∈(shellTriangles M.diagram∪fans M P W),core M.diagram w f)=_ at used
  rw [Finset.sum_union (separated M P W),fans,Finset.sum_image (inner_injective M P W hk).injOn] at used
  rw [add_assoc]; exact used.symm

theorem group_sum (A : Fin M.diagram.m→ℝ) {x y z : Fin M.diagram.m}
    (deep : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    (∑ i,A (W.apex i))=(Classification.B16Profile.SixteenProfile.Rim.fiber M P W x).card*A x+(Classification.B16Profile.SixteenProfile.Rim.fiber M P W y).card*A y+
      (Classification.B16Profile.SixteenProfile.Rim.fiber M P W z).card*A z := by
  have eq:=Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=deepSites M.diagram.center) (g:=W.apex)
    (fun i _=>W.depth i) A
  rw [deep] at eq
  simpa [Classification.B16Profile.SixteenProfile.Rim.fiber,xy,xz,yz,Finset.sum_const,nsmul_eq_mul,add_assoc] using eq.symm
def Triple (w : Fin D.m→ℝ) (x y z : Fin D.m) (cap : ℝ) : Prop :=
  ∀ f : D.Face,x∈f.val → y∈f.val → z∈f.val →
    area f upperRadius+w x*angleAt x f+w y*angleAt y f+w z*angleAt z f≤cap

def triangleBill (A : Fin D.m→ℝ) (x y z : Fin D.m) (Dxy Dyz Dzx C : ℝ) :=
  (((neighbors D.center x).card-3:ℕ):ℝ)*A x+(((neighbors D.center y).card-3:ℕ):ℝ)*A y+
    (((neighbors D.center z).card-3:ℕ):ℝ)*A z+Dxy+Dyz+Dzx+C
theorem triangle_price_of_four (fourFaces : (residue M P W).card=4) (hk : P.size=10) {x y z : Fin M.diagram.m}
    (Z : deepSites M.diagram.center={x,y,z}) (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (K : Classification.B17Profile.Marked.SeventeenProfile.Patch M.diagram x y z) (w A : Fin M.diagram.m→ℝ) (Dxy Dyz Dzx C : ℝ)
    (billXY : Double M.diagram w x y Dxy) (billYZ : Double M.diagram w y z Dyz)
    (billZX : Double M.diagram w z x Dzx) (billXYZ : Triple M.diagram w x y z C) :
    (∑ i,A (W.apex i))+(∑ f∈residue M P W,core M.diagram w f)≤triangleBill M.diagram A x y z Dxy Dyz Dzx C := by
  let D:=M.diagram
  obtain ⟨partition,tl,tm,tr,lm,lr,mr⟩:=Classification.B16Profile.SixteenProfile.Rim.triangle_of_four M P W fourFaces xy xz yz Z K
  have freq (a : Fin D.m) (h : a∈deepSites D.center) : (Classification.B16Profile.SixteenProfile.Rim.fiber M P W a).card=(neighbors D.center a).card-3:=by
    have n:=triangle_frequency_of_four M P W fourFaces hk xy xz yz Z K h
    dsimp only [D] at *
    omega
  have zy : deepSites D.center={y,z,x}:=by rw [Z]; ext a; simp [or_left_comm,or_comm]
  have zx : deepSites D.center={z,x,y}:=by rw [Z]; ext a; simp [or_left_comm,or_comm]
  have tx : x∈K.t.val:=by rw [K.central]; simp
  have ty : y∈K.t.val:=by rw [K.central]; simp
  have tz : z∈K.t.val:=by rw [K.central]; simp
  have central : core D w K.t≤C:=by
    dsimp only [D]
    simpa [core,Z,xy,xz,yz,add_assoc] using billXYZ K.t tx ty tz
  have left : core D w K.l≤Dxy:=by
    rw [two_value D w Z xy xz yz K.left.2.2]
    exact billXY _ K.left.1 K.left.2.1
  have middle : core D w K.m≤Dzx:=by
    rw [two_value D w zx xz.symm yz.symm xy K.middle.2.2]
    exact billZX _ K.middle.2.1 K.middle.1
  have right : core D w K.r≤Dyz:=by
    rw [two_value D w zy yz xy.symm xz.symm K.right.2.2]
    exact billYZ _ K.right.1 K.right.2.1
  rw [group_sum M P W A Z xy xz yz,freq x (by rw [Z]; simp),freq y (by rw [Z]; simp),
    freq z (by rw [Z]; simp),partition]
  simp only [Finset.sum_insert (by simp [tl,tm,tr] : K.t∉({K.l,K.m,K.r}:Finset _)),
    Finset.sum_insert (by simp [lm,lr] : K.l∉({K.m,K.r}:Finset _)),Finset.sum_pair mr]
  unfold triangleBill
  linarith only [central,left,middle,right]

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.Labels

namespace DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.RadialFlux
open Root (radius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_sq)
open Mothers.RadialEar
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.B17Profile.Switch.SeventeenProfile
open B18.TwoEars B18.OriginalEars DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {k : ℕ} (p : Profile k)
local notation "rad" => Mothers.DoubleEarPrice.radius D

private theorem paired_ordinary (ha : 0≤p.alpha) (hm : 0<p.slope) (hp : 0≤p.angle)
    (checked : B18.TwoEars.Endpoints.RadiusCredit.tree (t:=marked p) false (taxQ p) 30 true ⟨0,32768,0,32768⟩=true) (hU : D.rho<upperRadius) (i j : Fin D.B) (side : j=i ∨ j=N D i) :
    (p.slope:ℝ)*edgeTurn D i-(p.paired:ℝ)+tax p ((rad j)^2)≤edgeCross D i/(2*upperRadius^2)-chordCapacity (p.angle:ℝ) (Classification.B17Profile.Switch.SeventeenProfile.chord D i):=by
  obtain ⟨S,A,B,_⟩:=located_pair D i hU
  have anti : Antitone (tax p):=fun _ _ h=>max_le_max_left _ (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (Rat.cast_nonneg.mpr ha))
  have emb (x : ℚ) : tax p (x:ℝ)=(taxQ p x:ℝ):=by simp [tax,taxQ]
  have paid:=B18.TwoEars.Endpoints.RadiusCredit.certificate false (taxQ p) (tax p) anti emb (t:=marked p) hm hp checked S
  norm_num only [marked,Bool.false_eq_true,ite_false,add_zero,Rat.cast_ofScientific] at paid
  have low : S.floorRadius≤(rad j)^2:=by rw [Mothers.DoubleEarPrice.radius,mul_pow,length_sq];rcases side with rfl|rfl;exact A;exact B
  dsimp only [edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord,O,N]
  linarith only [paid,anti low]

theorem scaled_square {a b : Point} {t d : ℝ} (G : EarGeometry a b t d) :
    4*d^2=(((q:ℝ)*length a)-((q:ℝ)*length b))^2+
      4*((q:ℝ)*length a)*((q:ℝ)*length b)*(Real.sin (t/2))^2:=by
  have qi : (q:ℝ)*upperRadius=1:=by norm_num [q,upperRadiusQ,upperRadius]
  calc
    4*d^2 = (q:ℝ)^2*(2*upperRadius*d)^2 := by
      rw [show (q:ℝ)^2*(2*upperRadius*d)^2=4*d^2*((q:ℝ)*upperRadius)^2 by ring,qi];ring
    _ = _ := by rw [G.square];ring

theorem boundary (ha : 0≤p.alpha) (hs : 0<p.slope) (hp : 0≤p.angle) (hr : floorR≤p.roof)
    (regular_checked : checkAt (fine:=true) (t:=base p) 30 true ⟨0,32768,0,32768⟩=true)
    (marked_checked : B18.TwoEars.Endpoints.RadiusCredit.tree (t:=marked p) false (taxQ p) 30 true ⟨0,32768,0,32768⟩=true)
    (lines_checked : ∀i,0≤(line p i).quad ∧ cutTree (line p i) 15 0 32768=true)
    (radial_checked : tree p 34 floorR p.roof 0 0.5654=true) (hm : D.m≤30) (hb : D.B=17) (two : ears D=2)
    (hU : D.rho<upperRadius) (root : InteriorVertex D.center) :
    (p.slope:ℝ)*(2*Real.pi)-11*(p.plain:ℝ)-2*((p.paired:ℝ)+(p.cost:ℝ))+(∑f∈layer D (Q D) 1,dueAt D (p.angle:ℝ) f)+(∑f∈layer D (Q D) 0,area f upperRadius)≤
      ∑ f : D.Face,area f upperRadius:=by
  have floor (i : Fin D.B) : (floorR:ℝ)≤rad i:=by
    have far:=(sub_le_sub_left hU.le 1).trans (boundary_center_far D.covering (D.boundary.owner_boundary i))
    have h:=mul_le_mul_of_nonneg_left far (by norm_num [q,upperRadiusQ] : 0≤(q:ℝ))
    have qi : (q:ℝ)*upperRadius=1:=by norm_num [q,upperRadiusQ,upperRadius]
    dsimp only [Mothers.DoubleEarPrice.radius,floorR];push_cast;linarith only [h,qi]
  have total:=component_at D (p.angle:ℝ) (Rat.cast_nonneg.mpr hp) root 11 (by omega) (Or.inl hb) two
    (mixed_span_seventeen D hb hm hU) (p.slope:ℝ) (p.plain:ℝ) ((p.paired:ℝ)+(p.cost:ℝ))
    (fun i=>by
      have paid:=affine_at_check true (base p) hp hs regular_checked (Classification.B17Profile.Switch.SeventeenProfile.physical D i hU).some
      simpa [base,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] using paid)
    (fun f j v link side=>by
      have G:=ear_geometry D hU f.property link
      have raw:=scaled_square G
      let e:=N D (N D j)
      change 4*_ = (rad j-rad e)^2+4*(rad j)*(rad e)*_ at raw
      rcases side with right|left
      · subst v
        have pay:=cut p ha hs.le hr lines_checked radial_checked G (floor j) (floor e) rfl raw
        have ord:=paired_ordinary D p ha hs hp marked_checked hU e e (Or.inl rfl)
        dsimp only [dueAt,Classification.OwnerTriangle.g,Classification.OwnerTriangle.p,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord,O,N,e] at pay ord ⊢
        linarith only [pay,ord]
      · have flip : 4*(normalizedChord D upperRadius (Q D) f.val)^2=(rad e-rad j)^2+
            4*(rad e)*(rad j)*(Real.sin ((Classification.OwnerTriangle.g D j+Classification.OwnerTriangle.g D (N D j))/2))^2:=by
          rw [raw]; ring
        have pay:=cut p ha hs.le hr lines_checked radial_checked G (floor e) (floor j) (mul_comm _ _) flip
        have ord:=paired_ordinary D p ha hs hp marked_checked hU v j (Or.inr left.symm)
        dsimp only [dueAt,Classification.OwnerTriangle.g,Classification.OwnerTriangle.p,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord,O,N,e] at pay ord ⊢
        linarith only [pay,ord])
  norm_num only [Nat.cast_ofNat] at total ⊢
  linarith only [total]

end
end DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen.RadialFlux
