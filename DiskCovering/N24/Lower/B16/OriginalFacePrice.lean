module

public import DiskCovering.N24.Lower.B14.M23Face
public import DiskCovering.N24.Lower.B14.M23Ear
public import DiskCovering.N24.Lower.B13.OriginalTriangle
public import DiskCovering.N24.Lower.B16.OriginalRadialProduct
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace DiskCovering.N24.Lower.B16.OriginalFacePrice
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq sqDist_eq sqDist_pos sqNorm sqNorm_nonneg vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
open B14.M23Edge B13.OriginalTriangle Minimality.B13OwnerArea Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

def acute (v h : ℝ) := v*(1+Real.sqrt (1-v^2))+h*Real.arcsin v
def obtuse (v h : ℝ) := v*(1-Real.sqrt (1-v^2))+h*(Real.pi-Real.arcsin v)
private def support (v h θ : ℝ) := v^2*(Real.sin θ/(1-Real.cos θ))+h*θ
private def slope (v h θ : ℝ) := h-v^2/(1-Real.cos θ)

private theorem denominator {θ : ℝ} (θp : θ∈Set.Ioo 0 Real.pi) : 0<1-Real.cos θ := by
  apply sub_pos.mpr
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) θp.2.le θp.1

private theorem deriv_support (v h : ℝ) {θ : ℝ} (ht : θ∈Set.Ioo 0 Real.pi) :
    HasDerivAt (support v h) (slope v h θ) θ := by
  have nn := (denominator ht).ne'
  have H:=(((Real.hasDerivAt_sin θ).div
    ((hasDerivAt_const θ (1:ℝ)).sub (Real.hasDerivAt_cos θ)) nn).const_mul (v^2)).add
    ((hasDerivAt_id θ).const_mul h)
  convert H using 1 <;> try rfl
  dsimp [slope]
  field_simp [nn]
  nlinarith only [congrArg (fun t : ℝ=>v^2*t) (Real.sin_sq_add_cos_sq θ)]

private theorem deriv_slope (v h : ℝ) {θ : ℝ} (ht : θ∈Set.Ioo 0 Real.pi) :
    HasDerivAt (slope v h) (v^2*Real.sin θ/(1-Real.cos θ)^2) θ := by
  have H:=(hasDerivAt_const θ h).sub ((hasDerivAt_const θ (v^2)).div
    ((hasDerivAt_const θ (1:ℝ)).sub (Real.hasDerivAt_cos θ)) (denominator ht).ne')
  convert H using 1 <;> first | rfl | (simp only [Pi.sub_apply]; ring)

private theorem convex (v h : ℝ) : ConvexOn ℝ (Set.Ioo 0 Real.pi) (support v h) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f':=slope v h)
    (f'':=fun θ=>v^2*Real.sin θ/(1-Real.cos θ)^2) (convex_Ioo 0 Real.pi)
    (fun θ ht=>(deriv_support v h ht).continuousAt.continuousWithinAt)
    (fun θ ht=>(deriv_support v h (interior_subset ht)).hasDerivWithinAt)
    (fun θ ht=>(deriv_slope v h (interior_subset ht)).hasDerivWithinAt)
  intro θ ht
  have x : θ∈Set.Ioo 0 Real.pi := interior_subset ht
  exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi x.1.le x.2.le)) (sq_nonneg _)

theorem both_branches {v A θ : ℝ} (h : ℝ) (v0 : 0<v) (hθ : θ∈Set.Ioo 0 Real.pi)
    (chord : v≤Real.sin θ) (area : A*(1-Real.cos θ)≤v^2*Real.sin θ) :
    A+h*θ≤max (acute v h) (obtuse v h) := by
  let a:=Real.arcsin v
  have a0 : 0<a := Real.arcsin_pos.mpr v0
  have ap : a≤Real.pi/2 := Real.arcsin_le_pi_div_two _
  have low : -1≤v := by linarith only [v0]
  have high : v≤1 := chord.trans (Real.sin_le_one θ)
  have sa : Real.sin a=v := Real.sin_arcsin low high
  have bound {x : ℝ} (hx : 0≤x) (hxp : x≤Real.pi/2) (comp : v≤Real.sin x) : a≤x := by
    simpa [a,Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi/2)≤x) hxp] using Real.arcsin_le_arcsin comp
  have sec : θ∈Set.Icc a (Real.pi-a) := by
    by_cases mid : θ≤Real.pi/2
    · exact ⟨bound hθ.1.le mid chord,by linarith only [ap,mid]⟩
    · have alt := bound (x:=Real.pi-θ) (by linarith only [hθ.2]) (by linarith only [mid])
          (by rwa [Real.sin_pi_sub])
      exact ⟨by linarith only [mid,ap],by linarith only [alt]⟩
  have ahi : a<Real.pi := by linarith only [ap,Real.pi_pos]
  have second : Real.pi-a∈Set.Ioo (0:ℝ) Real.pi := ⟨by linarith,by linarith⟩
  have H:=(convex v h).le_max_of_mem_Icc (show a∈Set.Ioo 0 Real.pi from ⟨a0,ahi⟩) second sec
  have cap : A+h*θ≤support v h θ := by
    unfold support
    have b := (le_div_iff₀ (denominator hθ)).mpr area
    exact add_le_add (by simpa only [mul_div_assoc] using b) le_rfl
  have sqsa:=Real.sin_sq_add_cos_sq a
  rw [sa] at sqsa
  have edge {x : ℝ} (pos : x∈Set.Ioo 0 Real.pi) (eq : Real.sin x=v) :
      support v h x=v*(1+Real.cos x)+h*x := by
    have den:=(denominator pos).ne'
    have sq:=Real.sin_sq_add_cos_sq x
    rw [eq] at sq
    unfold support
    rw [eq]
    field_simp [den]
    nlinarith only [congrArg (fun t : ℝ=>v*t) sq]
  rw [edge ⟨a0,ahi⟩ sa,edge second (by rw [Real.sin_pi_sub,sa]),Real.cos_pi_sub] at H
  simpa [acute,obtuse,a,Real.cos_arcsin,sub_eq_add_neg] using cap.trans H

theorem opposite_sq {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (f : D.Face) (j a b : Fin D.m) (hj : j∈f.val) (ha : a∈f.val) (hb : b∈f.val)
    (ja : j≠a) (jb : j≠b) (ab : a≠b) :
    (oppositeLength (⟨f,hj⟩ : IncidentFace D.center j))^2=sqDist (D.center a) (D.center b) := by
  let s : IncidentFace D.center j := ⟨f,hj⟩
  have eq:=face_eq s
  have otherEnd {k : Fin D.m} (hk : k∈f.val) (hn : k≠j) : k=other s 0 ∨ k=other s 1 := by
    change f.val={j,other s 0,other s 1} at eq
    rw [eq] at hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    exact hk.resolve_left hn
  rcases otherEnd ha ja.symm with d|d <;> rcases otherEnd hb jb.symm with e|e
  · exact (ab (d.trans e.symm)).elim
  · change (oppositeLength s)^2=_
    rw [oppositeLength,←d,←e,length_sq];dsimp [vsub,sqNorm,sqDist]
  · change (oppositeLength s)^2=_
    rw [oppositeLength,←d,←e,length_sq];dsimp [vsub,sqNorm,sqDist];ring
  · exact (ab (d.trans e.symm)).elim

/-- Upper price for a named triangle with actual opposite side a,b, valid for
every signed real angular weight. Both supplementary angle endpoints occur. -/
theorem actual {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hu : D.rho≤comparisonRadius)
    (f : D.Face) (j a b : Fin D.m) (hj : j∈f.val) (ha : a∈f.val) (hb : b∈f.val)
    (ja : j≠a) (jb : j≠b) (ab : a≠b) (h : ℝ) :
    let v:=Real.sqrt (sqDist (D.center a) (D.center b))/(2*comparisonRadius)
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/comparisonRadius^2+h*corner f j ≤ max (acute v h) (obtuse v h) := by
  let s : IncidentFace D.center j := ⟨f,hj⟩
  have equal:=opposite_sq D f j a b hj ha hb ja jb ab
  change (oppositeLength s)^2=_ at equal
  have root : Real.sqrt (sqDist (D.center a) (D.center b))=oppositeLength s := by
    rw [←equal]
    exact Real.sqrt_sq (show 0 ≤ oppositeLength s from length_nonneg _)
  have un : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have vn : 0<Real.sqrt (sqDist (D.center a) (D.center b))/(2*comparisonRadius) :=
    div_pos (Real.sqrt_pos.mpr (sqDist_pos (D.distinct.ne ab))) (by positivity)
  have E : Real.sqrt (sqDist (D.center a) (D.center b))/(2*comparisonRadius)=oppositeLength s*scale/2 := by
    rw [root,scale];ring
  obtain ⟨tp,tm,c,_,A⟩ := face_profile D s hu
  rw [E] at vn
  have H:=both_branches h vn ⟨tp,tm⟩ c A
  have cf : corner f j=faceAngle s := dite_eq_left hj
  dsimp only
  rw [E,cf]
  convert H using 1
  dsimp [scale]
  ring

section Owners
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def product (i j : Fin D.B) := length (p D i)*length (p D j)/comparisonRadius^2
def spread (i j : Fin D.B) := ((length (p D i)-length (p D j))/comparisonRadius)^2
def distance (i j : Fin D.B) := sqDist (p D i) (p D j)/comparisonRadius^2
def polar (i j : Fin D.B) := DiskCovering.Geometry.Basic.SignedAngle.value (p D i) (p D j)

private theorem spread_cap (hu : D.rho≤comparisonRadius) (i j : Fin D.B) : spread D i j≤4/5 := by
  let U:=comparisonRadius
  have u0 : 0<U := by norm_num [U,comparisonRadius,comparisonQ]
  have u1 : U<1/4 := by norm_num [U,comparisonRadius,comparisonQ]
  have rpos:=D.radius_nonneg
  have lower (k : Fin D.B) : 1-D.rho≤length (p D k) :=
    DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary k)
  have upper (k : Fin D.B) : length (p D k)≤1-D.rho^2/2 := by
    have sq := (sq_le_sq₀ rpos u0.le).mpr hu
    have unu : U^2<1/16 := by norm_num [U,comparisonRadius,comparisonQ]
    apply (sq_le_sq₀ (length_nonneg _) (by linarith only [sq,unu])).mp
    rw [length_sq]
    nlinarith only [D.radial_wall (D.boundary.owner k),sq_nonneg (D.rho^2)]
  have delta : D.rho-D.rho^2/2≤U-U^2/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hu,u1] : 0≤2-U-D.rho)]
  have H : |length (p D i)-length (p D j)|≤U*(1-U/2) := abs_le.mpr
    ⟨by linarith only [upper j,lower i,delta],by linarith only [upper i,lower j,delta]⟩
  have q : |(length (p D i)-length (p D j))/U|≤1-U/2 := by
    rw [abs_div,abs_of_pos u0]
    exact (div_le_iff₀ u0).mpr (by simpa [mul_comm] using H)
  change ((length (p D i)-length (p D j))/U)^2≤_
  have E:=(sq_le_sq₀ (abs_nonneg _) (by linarith only [u1] : 0≤1-U/2)).mpr q
  rw [sq_abs] at E
  exact E.trans (by norm_num [U,comparisonRadius,comparisonQ])

/-- Complete common-edge physical domain for each charged SOO face. All
four quantities use the same two original centers and one fixed scale U. -/
structure Domain (P V z δ γ : ℝ) : Prop where
  spread_bounds : V∈Set.Icc (0:ℝ) (4/5)
  chord_bounds : z∈Set.Icc (0:ℝ) 4
  chord : z=V+2*P*(1-Real.cos δ)
  radial : 0≤comparisonRadius^2-(Real.sin γ)^2
  product_bound : (DiskCovering.N24.Lower.B16.OriginalRadialProduct.root comparisonRadius γ/comparisonRadius)^2+9/4*V≤P

theorem domain (hR : R≤comparisonRadius) (i j : Fin D.B) (f : D.Face)
    (fi : D.boundary.owner i∈f.val) (fj : D.boundary.owner j∈f.val)
    {γ : ℝ} (ang : γ∈Set.Icc (0:ℝ) ((a D i+a D j)/2)) :
    Domain (product D i j) (spread D i j) (distance D i j) (polar D i j) γ := by
  have u : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have hu:=D.rho_lt.le.trans hR
  have dist:=edgeLength_le_of_common_disk D.radius_nonneg (D.witness_rods f fi) (D.witness_rods f fj)
  have len : length (vsub (p D i) (p D j))≤2*comparisonRadius := dist.trans (by linarith only [hu])
  have sq:=(sq_le_sq₀ (length_nonneg _) (by positivity : 0≤2*comparisonRadius)).mpr len
  rw [length_sq] at sq
  change sqDist (p D i) (p D j)≤_ at sq
  obtain ⟨rad,P⟩:=DiskCovering.N24.Lower.B16.OriginalRadialProduct.actual D hR i j ang
  refine ⟨⟨sq_nonneg _,spread_cap D hu i j⟩,⟨div_nonneg (sqNorm_nonneg (vsub _ _)) (sq_nonneg _),?_⟩,?_,rad,?_⟩
  · exact (div_le_iff₀ (sq_pos_of_pos u)).mpr (by nlinarith only [sq])
  · have dot := DiskCovering.Geometry.Basic.SignedAngle.gram_value (p D i) (p D j)
    have eq : sqDist (p D i) (p D j)=(length (p D i))^2+(length (p D j))^2-2*DiskCovering.Geometry.Basic.dot (p D i) (p D j) := by
      rw [length_sq,length_sq];dsimp [sqNorm,sqDist,DiskCovering.Geometry.Basic.dot];ring
    dsimp [distance,spread,product,polar]
    rw [eq,dot]
    field_simp [u.ne']
    ring
  · dsimp [product,spread]
    rw [div_pow,div_pow]
    convert div_le_div_of_nonneg_right P (sq_nonneg comparisonRadius) using 1
    ring

theorem positive_gap (hu : D.rho≤comparisonRadius) (i : Fin D.B) : 0≤gap D i := by
  obtain ⟨F⟩:=actual_frame D hu i
  have c:=F.cross_eq
  have w : 0<2*F.v*F.h := by have:=F.v_pos;have:=F.h_pos;positivity
  have E : cross (vsmul scale (p D i)) (vsmul scale (p D (D.boundary.next i)))=
      scale^2*cross (p D i) (p D (D.boundary.next i)) := by dsimp [cross,vsmul];ring
  change cross (vsmul scale (p D i)) (vsmul scale (p D (D.boundary.next i)))=_ at c
  rw [E] at c
  have pos := pos_of_mul_pos_right (show 0<scale^2*cross (p D i) (p D (D.boundary.next i)) by rw [c];exact w) (sq_nonneg scale)
  rw [gap,DiskCovering.Geometry.Basic.SignedAngle.value,ite_eq_left pos.le]
  exact (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1

theorem ordinary (hR : R≤comparisonRadius) (i : Fin D.B) (f : D.Face)
    (a₀ : D.boundary.owner i∈f.val) (a₁ : D.boundary.owner (D.boundary.next i)∈f.val) :
    let j:=D.boundary.next i
    Domain (product D i j) (spread D i j) (distance D i j) (gap D i) (gap D i/2) :=
  domain D hR _ _ f a₀ a₁ ⟨by linarith only [positive_gap D (D.rho_lt.le.trans hR) i],
    by linarith only [gap_bound D i]⟩

private theorem facing (hR : R≤comparisonRadius) (k : Fin D.B) (f : D.Face)
    (hk : D.boundary.owner k∈f.val) : 0<DiskCovering.Geometry.Basic.dot (D.witness f) (p D k) := by
  have fl:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary k)
  have b : D.rho<length (p D k) := by
    have uu : comparisonRadius<1/4 := by norm_num [comparisonRadius,comparisonQ]
    linarith only [fl,D.rho_lt.le.trans hR,uu]
  have rod:=D.witness_rods f hk
  change sqDist (D.witness f) (p D k)≤D.rho^2 at rod
  rw [sqDist_eq,←length_sq (p D k)] at rod
  nlinarith only [rod,(sq_lt_sq₀ D.radius_nonneg (length_nonneg _)).mpr b,sqNorm_nonneg (D.witness f)]

theorem ear_angle (hR : R≤comparisonRadius) (i : Fin D.B) (f : D.Face)
    (fi : D.boundary.owner i∈f.val) (fj : D.boundary.owner (D.boundary.next i)∈f.val)
    (fk : D.boundary.owner (D.boundary.next (D.boundary.next i))∈f.val) :
    gap D i+gap D (D.boundary.next i)=polar D i (D.boundary.next (D.boundary.next i)) :=
  DiskCovering.Geometry.Basic.SignedAngle.value_add_of_halfPlane (facing D hR _ f fi) (facing D hR _ f fj) (facing D hR _ f fk)

/-- In an actual three-owner ear, the two arcs add before imposing the
two-step footprint. The facing half-plane resolves the winding at the seam. -/
theorem ear (hR : R≤comparisonRadius) (i : Fin D.B) (f : D.Face)
    (a₀ : D.boundary.owner i∈f.val) (a₁ : D.boundary.owner (D.boundary.next i)∈f.val)
    (a₂ : D.boundary.owner (D.boundary.next (D.boundary.next i))∈f.val) :
    let j:=D.boundary.next i
    let k:=D.boundary.next j
    let δ:=gap D i+gap D j
    δ∈Set.Icc (0:ℝ) (2/3) ∧
      Domain (product D i k) (spread D i k) (distance D i k) δ (max 0 (δ/2-31/125)) := by
  let j:=D.boundary.next i
  let k:=D.boundary.next j
  let δ:=gap D i+gap D j
  have hu:=D.rho_lt.le.trans hR
  have angleId : δ=polar D i k := DiskCovering.Geometry.Basic.SignedAngle.value_add_of_halfPlane
    (facing D hR i f a₀) (facing D hR j f a₁) (facing D hR k f a₂)
  have low : 0≤δ := add_nonneg (positive_gap D hu _) (positive_gap D hu _)
  have up:=B14.M23Ear.two_step D hR i f a₀ a₁ a₂
  change δ≤211/1000*Real.pi at up
  refine ⟨⟨low,by linarith only [up,Real.pi_lt_d20]⟩,?_⟩
  have ga : max 0 (δ/2-31/125)∈Set.Icc (0:ℝ) ((a D i+a D k)/2) := by
    refine ⟨le_max_left _ _,max_le ?_ ?_⟩
    · linarith only [(angle_bounds D hR i).1,(angle_bounds D hR k).1]
    · have g₀:=gap_bound D i
      have g₁:=gap_bound D j
      change gap D i≤a D i+a D j at g₀
      change gap D j≤a D j+a D k at g₁
      dsimp [δ];linarith only [g₀,g₁,(angle_bounds D hR j).2]
  have H:=domain D hR i k f a₀ a₂ ga
  change Domain _ _ _ δ _
  simpa only [←angleId] using H

def halfChord (i j : Fin D.B) := Real.sqrt (sqDist (p D i) (p D j))/(2*comparisonRadius)

/-- A row evaluator can consume all the physical observables for an original
oriented edge and its opposite corner at once. The wedge and face area use U². -/
structure Reading (i j : Fin D.B) (f : D.Face) (q : Fin D.m) (δ γ : ℝ) : Prop where
  feasible : Domain (product D i j) (spread D i j) (distance D i j) δ γ
  halfChord_pos : 0<halfChord D i j
  halfChord_sq : (halfChord D i j)^2=distance D i j/4
  wedge : (cross (p D i) (p D j)/2)/comparisonRadius^2=product D i j*Real.sin δ/2
  charged : ∀ h : ℝ,
    product D i j*Real.sin δ/2-max (acute (halfChord D i j) h) (obtuse (halfChord D i j) h) ≤
    (cross (p D i) (p D j)/2-DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)/comparisonRadius^2-h*corner f q

theorem reading (hR : R≤comparisonRadius) (i j : Fin D.B) (f : D.Face) (q : Fin D.m)
    (fq : q∈f.val) (fi : D.boundary.owner i∈f.val) (fj : D.boundary.owner j∈f.val)
    (qi : q≠D.boundary.owner i) (qj : q≠D.boundary.owner j)
    (ij : D.boundary.owner i≠D.boundary.owner j) {δ γ : ℝ}
    (angle : δ=polar D i j)
    (dom : Domain (product D i j) (spread D i j) (distance D i j) δ γ) :
    Reading D i j f q δ γ := by
  have u : 0<comparisonRadius := by norm_num [comparisonRadius,comparisonQ]
  have sp : 0<sqDist (p D i) (p D j) := sqDist_pos (D.distinct.ne ij)
  have W : (cross (p D i) (p D j)/2)/comparisonRadius^2=product D i j*Real.sin δ/2 := by
    rw [angle,DiskCovering.Geometry.Basic.SignedAngle.cross_value]
    dsimp [product,polar]
    ring
  refine ⟨dom,div_pos (Real.sqrt_pos.mpr sp) (by positivity),?_,W,?_⟩
  · dsimp [halfChord,distance]
    rw [div_pow,Real.sq_sqrt sp.le]
    field_simp [u.ne']
    ring
  · intro h
    have H:=actual D (D.rho_lt.le.trans hR) f q _ _ fq fi fj qi qj ij h
    change DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area f/comparisonRadius^2+h*corner f q≤
      max (acute (halfChord D i j) h) (obtuse (halfChord D i j) h) at H
    rw [←W,sub_div]
    linarith only [H]

theorem ordinary_read (hR : R≤comparisonRadius) (i : Fin D.B) (f : D.Face) (q : Fin D.m)
    (fq : q∈f.val) (fi : D.boundary.owner i∈f.val)
    (fj : D.boundary.owner (D.boundary.next i)∈f.val)
    (qi : q≠D.boundary.owner i) (qj : q≠D.boundary.owner (D.boundary.next i))
    (ij : D.boundary.owner i≠D.boundary.owner (D.boundary.next i)) :
    Reading D i (D.boundary.next i) f q (gap D i) (gap D i/2) :=
  reading D hR _ _ f q fq fi fj qi qj ij rfl (ordinary D hR i f fi fj)

/-- A three-owner cap uses its original middle owner as the opposite site. -/
theorem ear_read (hR : R≤comparisonRadius) (i : Fin D.B) (f : D.Face)
    (fi : D.boundary.owner i∈f.val)
    (fj : D.boundary.owner (D.boundary.next i)∈f.val)
    (fk : D.boundary.owner (D.boundary.next (D.boundary.next i))∈f.val)
    (ji : D.boundary.owner (D.boundary.next i)≠D.boundary.owner i)
    (jk : D.boundary.owner (D.boundary.next i)≠D.boundary.owner (D.boundary.next (D.boundary.next i)))
    (ik : D.boundary.owner i≠D.boundary.owner (D.boundary.next (D.boundary.next i))) :
    let j:=D.boundary.next i
    let k:=D.boundary.next j
    let δ:=gap D i+gap D j
    δ∈Set.Icc (0:ℝ) (2/3) ∧
      Reading D i k f (D.boundary.owner j) δ (max 0 (δ/2-31/125)) := by
  obtain ⟨bound,dom⟩:=ear D hR i f fi fj fk
  refine ⟨bound,reading D hR _ _ f _ fj fi fk ji jk ik ?_ dom⟩
  exact DiskCovering.Geometry.Basic.SignedAngle.value_add_of_halfPlane (facing D hR _ f fi) (facing D hR _ f fj) (facing D hR _ f fk)

end Owners

end
end DiskCovering.N24.Lower.B16.OriginalFacePrice
