module

public import DiskCovering.N28.Lower.Minimality.FanCut16
meta import DiskCovering.N28.Lower.Minimality.FanCut16

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeFan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length vsub)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.TwoSideCapacity Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.OwnerJensen Energy.SupportCapacity.UnitCircleFootprint
open scoped BigOperators Classical

def M : ℚ := 343/100
def slope : ℚ := 1173/100
def u : ℚ := 43/100
def b : ℚ := (1-u^2)/(8*u)
def k : ℚ := (3/2)*(3*(17320508/10000000)/4)+2/u-341135/100000-284962/100000
def radial (d : ℚ) := M^2+(129/10)*(max 0 (d-911/1000))^2
def L (v : ℚ) :=
  let z := v/3-(v/3)^3/6
  3*z-4*z^3
def check (a v : ℚ) : Bool := decide (0≤L a ∧ 0≤L (a/2) ∧
  slope*v-861/100≤radial a*(L a+8*b*(L (a/2))^2)/2-2/u+k)
def test : Nat → ℚ → ℚ → Bool
  | 0,a,v => check a v
  | n+1,a,v => check a v || (test n a ((a+v)/2) && test n ((a+v)/2) v)
private theorem verified : test 13 0 (5/4)=true := by native_decide

noncomputable section
private theorem sine {y : ℝ} (h0 : 0≤y) (hy : y≤5/4) :
    let z := y/3-(y/3)^3/6
    3*z-4*z^3 ≤ Real.sin y := by
  let t := y/3
  let z := t-t^3/6
  have t0 : 0≤t := by dsimp [t]; positivity
  have t1 : t≤1/2 := by dsimp [t]; linarith
  have s0 := Real.sin_nonneg_of_nonneg_of_le_pi t0 (by linarith [Real.pi_gt_three])
  have s1 := Real.sin_le t0
  have low : z≤Real.sin t := Real.sin_ge_sub_cube t0
  have t2 := pow_le_pow_left₀ t0 t1 2
  have t3 := mul_le_mul_of_nonneg_right t2 t0
  have z0 : 0≤z := by dsimp [z]; nlinarith only [t3,t0]
  have m (v : ℝ) (hv : 0≤v) (hv' : v≤1/2) : v^2≤1/4 := by
    nlinarith only [pow_le_pow_left₀ hv hv' 2]
  have ss : Real.sin t≤1/2 := s1.trans t1
  have zz : z≤1/2 := low.trans ss
  have support : 0≤3-4*((Real.sin t)^2+Real.sin t*z+z^2) := by
    nlinarith only [m _ s0 ss,m _ z0 zz,mul_le_mul ss zz z0 (by norm_num : (0:ℝ)≤1/2)]
  have angle : y=3*t := by dsimp [t]; ring
  change 3*z-4*z^3≤Real.sin y
  rw [angle,Real.sin_three_mul]
  nlinarith only [mul_nonneg (sub_nonneg.mpr low) support]

theorem sine_at {a : ℚ} {v : ℝ} (a0 : (0:ℝ)≤a) (av : (a:ℝ)≤v) (vmax : v≤5/4) :
    (L a:ℝ) ≤ Real.sin v := by
  have h := sine a0 (av.trans vmax)
  have mon := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2)≤a)
    (by linarith [Real.pi_gt_three] : v≤Real.pi/2) av
  apply le_trans _ mon
  simpa [L] using h

private theorem leaf_sound {a v : ℚ} {d P : ℝ} (a0 : (0:ℝ)≤a)
    (ad : (a:ℝ)≤d) (dv : d≤(v:ℝ)) (dmax : d≤5/4)
    (hp : (M:ℝ)^2+129/10*(max 0 (d-911/1000))^2≤P) (h : check a v=true) :
    (slope:ℝ)*d-861/100 ≤ P*(Real.sin d+8*(b:ℝ)*Real.sin (d/2)^2)/2-2/(u:ℝ)+(k:ℝ) := by
  have hq := of_decide_eq_true h
  change 0≤L a ∧ 0≤L (a/2) ∧ slope*v-861/100≤radial a*(L a+8*b*(L (a/2))^2)/2-2/u+k at hq
  have lower : ((slope*v-861/100:ℚ):ℝ)≤((radial a*(L a+8*b*(L (a/2))^2)/2-2/u+k:ℚ):ℝ) := by
    exact_mod_cast hq.2.2
  have s := sine_at a0 ad dmax
  have hh := sine_at (a:=a/2) (v:=d/2) (by exact_mod_cast (show (0:ℚ)≤a/2 by exact div_nonneg (by exact_mod_cast a0) (by norm_num)))
    (by push_cast; linarith only [ad]) (by linarith only [dmax])
  have s0 : (0:ℝ)≤(L a:ℝ) := by exact_mod_cast hq.1
  have h0 : (0:ℝ)≤(L (a/2):ℝ) := by exact_mod_cast hq.2.1
  have bb : 0≤8*(b:ℝ) := by norm_num [b,u]
  have ang := add_le_add s (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hh 2) bb)
  have radH : (radial a:ℝ)≤P := by
    apply le_trans _ hp
    have castMax (r : ℚ) : ((max 0 r : ℚ):ℝ)=max 0 (r:ℝ) := by
      rcases le_total 0 r with h|h
      · simp only [max_eq_right h,max_eq_right (show (0:ℝ)≤r by exact_mod_cast h)]
      · simp only [max_eq_left h,Rat.cast_zero,max_eq_left (show (r:ℝ)≤0 by exact_mod_cast h)]
    simp only [radial,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,
      castMax,Rat.cast_sub,add_le_add_iff_left]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_left ..)
      (max_le_max_left _ (sub_le_sub_right ad _)) 2) (by norm_num)
  have r0 : (0:ℝ)≤(radial a:ℝ) := by dsimp [radial]; push_cast; positivity
  have area := mul_le_mul radH ang (by positivity) (r0.trans radH)
  push_cast at lower
  have sl := mul_le_mul_of_nonneg_left dv (by norm_num [slope] : 0≤(slope:ℝ))
  linarith only [area,lower,sl]

private theorem test_sound {a v : ℚ} {d P : ℝ} (n : Nat) (a0 : (0:ℝ)≤a)
    (ad : (a:ℝ)≤d) (dv : d≤(v:ℝ)) (dmax : d≤5/4)
    (hp : (M:ℝ)^2+129/10*(max 0 (d-911/1000))^2≤P) (ok : test n a v=true) :
    (slope:ℝ)*d-861/100 ≤ P*(Real.sin d+8*(b:ℝ)*Real.sin (d/2)^2)/2-2/(u:ℝ)+(k:ℝ) := by
  induction n generalizing a v with
  | zero => exact leaf_sound a0 ad dv dmax hp ok
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with h|both
    · exact leaf_sound a0 ad dv dmax hp h
    · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
      have mid := le_total d (((a+v)/2:ℚ):ℝ)
      rcases mid with m|m
      · exact ih a0 ad m l
      · have m0 : (0:ℝ)≤(((a+v)/2:ℚ):ℝ) := by push_cast; linarith only [a0,ad,dv]
        exact ih m0 m dv r

theorem price {d P : ℝ} (d0 : 0≤d) (d1 : d≤5/4)
    (hp : (M:ℝ)^2+129/10*(max 0 (d-911/1000))^2≤P) :
    (slope:ℝ)*d-861/100 ≤ P*(Real.sin d+8*(b:ℝ)*Real.sin (d/2)^2)/2-2/(u:ℝ)+(k:ℝ) :=
  test_sound 13 (by norm_num) (by simpa using d0) (by simpa using d1) d1 hp verified

section OwnerRadius
variable {n : Nat} {d : Fin n → Point} {C : BoundaryCycle d}

def beta (j : Fin C.count) := halfAngle upperRadius (d (C.owner j))
def R (j : Fin C.count) := upperRadius⁻¹*length (d (C.owner j))

theorem from_owner (hn : NormalizedCover d upperRadius) (j : Fin C.count) :
    0≤beta (C:=C) j ∧ beta (C:=C) j≤911/4000 ∧
      (M:ℝ)+(151/20)*(beta (C:=C) j)^2≤R (C:=C) j := by
  let x := beta (C:=C) j
  let r := R (C:=C) j
  let p := d (C.owner j)
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hs : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  obtain ⟨hp,range⟩ := owner_bounds C hn hu hs j
  have hd := domain C hn hu hs j
  have habs : x≤Real.arcsin upperRadius := by
    have h := hd.2
    change x/Real.pi≤Real.arcsin upperRadius/Real.pi at h
    exact (div_le_div_iff_of_pos_right Real.pi_pos).mp h
  have half : x≤911/4000 := by
    apply habs.trans
    apply (Real.arcsin_le_iff_le_sin (by norm_num [upperRadius,upperRadiusQ])
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩).mpr
    have h := Real.sin_ge_sub_cube (show (0 : ℝ) ≤ 911/4000 by norm_num)
    norm_num [upperRadius,upperRadiusQ] at h ⊢
    linarith only [h]
  have h0 : 0≤x := Real.arccos_nonneg _
  have circle := circle_identity hu.le (by linarith only [hs]) hp range
  have trig := Real.sin_sq_add_cos_sq x
  change (length p-Real.cos x)^2+Real.sin x^2=upperRadius^2 at circle
  let q := upperRadius⁻¹
  have qh : q=50000000000/11286249561 := by norm_num [q,upperRadius,upperRadiusQ]
  have q0 : 0≤q := by rw [qh]; positivity
  have rad0 := mul_le_mul_of_nonneg_left (Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary j)) q0
  have mu : q*upperRadius=1 := inv_mul_cancel₀ hu.ne'
  have rlo : q-1≤r := by change _≤q*length p; nlinarith only [mu,rad0]
  have rM : (M:ℝ)≤r := by dsimp [M]; rw [qh] at rlo; norm_num at rlo ⊢; linarith only [rlo]
  have unit : (q-r)^2+2*q*r*(1-Real.cos x)=1 := by
    change (q-q*length p)^2+2*q*(q*length p)*(1-Real.cos x)=1
    nlinarith only [congrArg (fun y : ℝ => q^2*y) circle,
      congrArg (fun y : ℝ => q^2*y) trig,congrArg (fun y : ℝ => y^2) mu]
  have s : (1247/2500)*x≤Real.sin (x/2) := by
    have h2 := pow_le_pow_left₀ h0 half 2
    have h3 := mul_le_mul_of_nonneg_right h2 h0
    nlinarith only [Real.sin_ge_sub_cube (show 0≤x/2 by positivity),h0,h3]
  have hcos : (497/1000)*x^2≤1-Real.cos x := by
    have h := Real.cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at h
    nlinarith only [h,Real.sin_sq_add_cos_sq (x/2),sq_nonneg x,
      pow_le_pow_left₀ (show 0≤1247/2500*x by positivity) s 2]
  have prod : (443/100)*(343/100)≤q*r :=
    mul_le_mul (by rw [qh]; norm_num) (by simpa [M] using rM) (by norm_num) q0
  have l := mul_le_mul prod hcos (by positivity) (mul_nonneg q0 (by norm_num [M] at rM; linarith only [rM]))
  refine ⟨h0,half,?_⟩
  change (M:ℝ)+151/20*x^2≤r
  dsimp [M]
  rw [qh] at unit l
  nlinarith only [sq_nonneg (r-(50000000000/11286249561-1)),unit,l,qh,sq_nonneg x]

end OwnerRadius
variable {d : Fin 27 → Point} {C : BoundaryCycle d}

theorem product {j : Fin C.count} (hn : NormalizedCover d upperRadius) :
    let a := C.next j
    let c := C.next a
    let e := C.next c
    let x := delta C j+delta C a+delta C c
    (M:ℝ)^2+129/10*(max 0 (x-911/1000))^2≤R j*R e := by
  let a := C.next j
  let c := C.next a
  let e := C.next c
  let x := delta C j+delta C a+delta C c
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hs : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have turn (i : Fin C.count) : delta C i≤beta i+beta (C.next i) := by
    have h := mul_le_mul_of_nonneg_left (edge_le_mean C hn hu hs i) Real.pi_pos.le
    have hβ (k : Fin C.count) : Real.pi*footprint upperRadius C k=beta k := pi_share _ _
    change 2*Real.pi*edgeTurn C i≤_
    rw [←hβ,←hβ]
    linarith only [h]
  have vj := from_owner hn j
  have va := from_owner hn a
  have vc := from_owner hn c
  have ve := from_owner hn e
  have sum : max 0 (x-911/1000)≤beta j+beta e := max_le (add_nonneg vj.1 ve.1) (by
    have j1 : delta C j≤beta j+beta a := turn j
    have j2 : delta C a≤beta a+beta c := turn a
    have j3 : delta C c≤beta c+beta e := turn c
    dsimp only [x]
    linarith only [j1,j2,j3,va.2.1,vc.2.1])
  have m0 : 0≤(M:ℝ) := by norm_num [M]
  have mul := mul_le_mul vj.2.2 ve.2.2 (by positivity) (by linarith only [vj.2.2,m0,sq_nonneg (beta j)])
  have sq := pow_le_pow_left₀ (le_max_left ..) sum 2
  change (M:ℝ)^2+129/10*(max 0 (x-911/1000))^2≤R j*R e
  norm_num [M] at mul ⊢
  nlinarith only [mul,sq,sq_nonneg (beta j-beta e),sq_nonneg (beta j*beta e),
    sq_nonneg (beta j),sq_nonneg (beta e)]

/-- Two sides from the cut vertex, in original scaled coordinates. -/
theorem cut_area (p q y : Point) :
    faceArea p q y+(b:ℝ)*sqDist p q≤(sqDist p y+sqDist q y)/(4*(u:ℝ)) := by
  let s := vsub p y
  let t := vsub q y
  have a := sq_nonneg (s.1+t.1+(43/100)*(s.2-t.2))
  have c := sq_nonneg (s.2+t.2-(43/100)*(s.1-t.1))
  dsimp only [s,t,vsub] at a c
  norm_num [b,u,faceArea,cross,sqDist]
  nlinarith only [a,c]

/-- Capacities for one paid cut edge or half of a shared one in a
genuine unit-circumradius triangle. -/
theorem cut_sides (hn : NormalizedCover d upperRadius) {f : VoronoiFace d} {i j : Fin 27}
    (hi : i∈f.val) (hj : j∈f.val) (hne : i≠j) :
    let z := sqDist (point (d i)) (point (d j))
    value f+z/(4*(u:ℝ))≤341135/100000 ∧ value f/2+z/(4*(u:ℝ))≤284962/100000 := by
  have work {g : VoronoiFace d} {a b : Fin 27} (he : (a,b)∈sides g) :
      let z := sqDist (point (d a)) (point (d b))
      value g+z/(4*(u:ℝ))≤341135/100000 ∧ value g/2+z/(4*(u:ℝ))≤284962/100000 := by
    obtain ⟨x,y,hz,h4,hx,hy,eq⟩ := side_data hn he
    let z := sqDist (point (d a)) (point (d b))
    change x^2≤z at hx
    change y^2≤4*z-z^2 at hy
    change 0≤z at hz
    change z≤4 at h4
    have tx (v : ℝ) : 2*v*x≤z+v^2 := by nlinarith only [hx,sq_nonneg (x-v)]
    have ty (p v : ℝ) : 2*v*y≤(4-2*p)*z+p^2+v^2 := by nlinarith only [hy,sq_nonneg (y-v),sq_nonneg (z-p)]
    change value g+z/(4*(u:ℝ))≤_ ∧ value g/2+z/(4*(u:ℝ))≤_
    rw [eq]
    norm_num [u]
    constructor
    · linarith only [hz,h4,tx (1971280/1000000),ty (3885946/1000000) (665738/1000000)]
    · linarith only [hz,h4,tx (1990823/1000000),ty (3963378/1000000) (380982/1000000)]
  obtain ⟨a,ha⟩ := DiskCovering.N28.Lower.Minimality.TwoSideCapacity.outgoing f hi
  obtain ⟨c,T⟩ := DiskCovering.N28.Lower.Minimality.TwoSideCapacity.corner_of_edge hn f ha
  rw [T.vertices] at hj
  have h := (Finset.mem_insert.mp hj).resolve_left hne.symm
  rcases Finset.mem_insert.mp h with h|h
  · subst j; exact work ha
  · have hj := Finset.mem_singleton.mp h
    subst j
    have H := work (g:=f) (show (c,i)∈sides f by rw [T.edges]; simp)
    simpa only [sqDist_swap (point (d c)) (point (d i))] using H

theorem ordinary (hn : NormalizedCover d upperRadius) (j : Fin C.count)
    {f : VoronoiFace d} (e : (C.owner j,C.owner (C.next j))∈sides f) :
    (slope:ℝ)*delta C j-1749/1000≤ownerCost C j+A-value f := by
  obtain ⟨x,y,hz,h4,hx,hy,eq⟩ := side_data hn e
  let z := ownerZ C j
  have row : (1173/100:ℝ)*delta C j≤19977/10000+ownerCost C j-89923/1000000*z := by
    simpa [DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.priceData,ownerCost,point,z,ownerZ] using DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.price 1 C hn j
  change x^2≤z at hx
  change y^2≤4*z-z^2 at hy
  change 0≤z at hz
  change z≤4 at h4
  have tx (v : ℝ) : 2*v*x≤z+v^2 := by nlinarith only [hx,sq_nonneg (x-v)]
  have ty (p v : ℝ) : 2*v*y≤(4-2*p)*z+p^2+v^2 := by nlinarith only [hy,sq_nonneg (y-v),sq_nonneg (z-p)]
  have sqrt3 : 17320508/10000000≤Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  dsimp [slope,A]
  nlinarith only [hz,h4,eq,row,sqrt3,tx (1587907/1000000),ty (252145/100000) (1930827/1000000)]

end
end DiskCovering.N28.Lower.Minimality.ThreeFan
