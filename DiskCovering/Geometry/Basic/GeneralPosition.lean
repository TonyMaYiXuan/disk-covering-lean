module

public import DiskCovering.Geometry.Basic.CoverStability
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! A finite family of straight lines and circles cannot fill any open box.
This elementary avoidance lemma is intended for the later, separate proof
that a slack-radius perturbation can avoid the concrete Voronoi degeneracy
conditions. -/

namespace DiskCovering.Geometry.Basic

/-- The circumcenter formula uses only the three supplied points. -/
noncomputable def circumcenter (a b c : Point) : Point :=
  let u := vsub b a
  let v := vsub c a
  let d := 2*cross u v
  (a.1+(sqNorm u*v.2-u.2*sqNorm v)/d,
   a.2+(u.1*sqNorm v-sqNorm u*v.1)/d)

inductive PerturbationCurve where
  | line (a b c : ℝ) (nonzeroNormal : a ≠ 0 ∨ b ≠ 0)
  | circle (center : Point) (radiusSq : ℝ)

namespace PerturbationCurve

def orientation (a b c : Point) : ℝ := cross (vsub b a) (vsub c a)

theorem orientation_cyclic (a b c : Point) :
    orientation a b c=orientation b c a := by
  dsimp [orientation,cross,vsub]
  ring

private theorem sqDist_diff (q a b : Point) :
    sqDist q a-sqDist q b =
      2*dot (vsub q a) (vsub b a)-sqNorm (vsub b a) := by
  dsimp [sqDist,sqNorm,dot,vsub]
  ring

theorem circum_equidistant (a b c : Point)
    (hd : cross (vsub b a) (vsub c a) ≠ 0) :
    sqDist (circumcenter a b c) a =
      sqDist (circumcenter a b c) b ∧
    sqDist (circumcenter a b c) a =
      sqDist (circumcenter a b c) c := by
  let u := vsub b a
  let v := vsub c a
  let d := 2*cross u v
  let x := sqNorm u*v.2-u.2*sqNorm v
  let y := u.1*sqNorm v-sqNorm u*v.1
  let q := circumcenter a b c
  have hd' : d ≠ 0 := by
    dsimp [d,u,v]
    exact mul_ne_zero (by norm_num) hd
  have hqv : vsub q a = (x/d,y/d) := by
    apply Prod.ext <;> dsimp [q,circumcenter,vsub,x,y,d,u,v] <;> ring
  have hu : dot (vsub q a) u = sqNorm u/2 := by
    rw [hqv]
    change (x/d)*u.1+(y/d)*u.2 = sqNorm u/2
    field_simp [hd']
    dsimp [x,y,d,cross,sqNorm]
    ring
  have hv : dot (vsub q a) v = sqNorm v/2 := by
    rw [hqv]
    change (x/d)*v.1+(y/d)*v.2 = sqNorm v/2
    field_simp [hd']
    dsimp [x,y,d,cross,sqNorm]
    ring
  constructor
  · have hh := sqDist_diff q a b
    rw [hu] at hh
    dsimp [u] at hh
    have heq : sqDist q a-sqDist q b=0 := by
      dsimp [sqNorm] at hh
      nlinarith [hh]
    exact sub_eq_zero.mp heq
  · have hh := sqDist_diff q a c
    rw [hv] at hh
    dsimp [v] at hh
    have heq : sqDist q a-sqDist q c=0 := by
      dsimp [sqNorm] at hh
      nlinarith [hh]
    exact sub_eq_zero.mp heq

theorem equidistant_center_unique
    {a b c q q' : Point}
    (harea : cross (vsub b a) (vsub c a) ≠ 0)
    (hq : sqDist q a=sqDist q b ∧ sqDist q a=sqDist q c)
    (hq' : sqDist q' a=sqDist q' b ∧ sqDist q' a=sqDist q' c) : q=q' := by
  have huq : dot (vsub q a) (vsub b a)=sqNorm (vsub b a)/2 := by
    have h := sqDist_diff q a b
    rw [hq.1] at h
    simp at h
    have hh : 2*dot (vsub q a) (vsub b a)=sqNorm (vsub b a) := by linarith
    nlinarith [hh]
  have uvq : dot (vsub q a) (vsub c a)=sqNorm (vsub c a)/2 := by
    have h := sqDist_diff q a c
    rw [hq.2] at h
    simp at h
    have hh : 2*dot (vsub q a) (vsub c a)=sqNorm (vsub c a) := by linarith
    nlinarith [hh]
  have huq' : dot (vsub q' a) (vsub b a)=sqNorm (vsub b a)/2 := by
    have h := sqDist_diff q' a b
    rw [hq'.1] at h
    simp at h
    have hh : 2*dot (vsub q' a) (vsub b a)=sqNorm (vsub b a) := by linarith
    nlinarith [hh]
  have uvq' : dot (vsub q' a) (vsub c a)=sqNorm (vsub c a)/2 := by
    have h := sqDist_diff q' a c
    rw [hq'.2] at h
    simp at h
    have hh : 2*dot (vsub q' a) (vsub c a)=sqNorm (vsub c a) := by linarith
    nlinarith [hh]
  let w := vsub q q'
  let u := vsub b a
  let v := vsub c a
  have hcrossNe : cross u v ≠ 0 := by simpa [u,v] using harea
  have hdotU : dot w u=0 := by
    dsimp [w,u,dot,vsub] at *
    nlinarith [huq,huq']
  have hdotV : dot w v=0 := by
    dsimp [w,v,dot,vsub] at *
    nlinarith [uvq,uvq']
  have hcrossX : w.1*cross u v=0 := by
    dsimp [cross,dot] at hdotU hdotV ⊢
    linear_combination v.2*hdotU-u.2*hdotV
  have hwx : w.1=0 := by
    rcases mul_eq_zero.mp hcrossX with hz | hz
    · exact hz
    · have hz' : cross u v=0 := by simpa [cross] using hz
      exact (hcrossNe hz').elim
  have hcrossY : w.2*cross u v=0 := by
    dsimp [cross,dot] at hdotU hdotV ⊢
    linear_combination u.1*hdotV-v.1*hdotU
  have hwy : w.2=0 := by
    rcases mul_eq_zero.mp hcrossY with hz | hz
    · exact hz
    · have hz' : cross u v=0 := by simpa [cross] using hz
      exact (hcrossNe hz').elim
  apply Prod.ext
  · have h := congrArg Prod.fst (show w=(0,0) from Prod.ext hwx hwy)
    dsimp [w,vsub] at h
    linarith
  · have h := congrArg Prod.snd (show w=(0,0) from Prod.ext hwx hwy)
    dsimp [w,vsub] at h
    linarith

def contains : PerturbationCurve → Point → Prop
  | .line a b c _, p => a*p.1+b*p.2+c=0
  | .circle center radiusSq, p =>
      (p.1-center.1)^2+(p.2-center.2)^2=radiusSq

noncomputable def verticalKey : PerturbationCurve → ℝ
  | .line a b c _ => if b=0 then -c/a else 0
  | .circle _ _ => 0

noncomputable def yCandidates (curve : PerturbationCurve) (x : ℝ) : Finset ℝ := by
  classical
  cases curve with
  | line a b c _ =>
      exact if hb : b=0 then ∅ else {-(a*x+c)/b}
  | circle center radiusSq =>
      let q := radiusSq-(x-center.1)^2
      exact if hq : q<0 then ∅ else
        {center.2-Real.sqrt q,center.2+Real.sqrt q}

theorem mem_yCandidates_of_contains
    (curve : PerturbationCurve) (x y : ℝ)
    (hx : x ≠ curve.verticalKey)
    (h : curve.contains (x,y)) :
    y ∈ curve.yCandidates x := by
  classical
  cases curve with
  | line a b c hnormal =>
      change a*x+b*y+c=0 at h
      by_cases hb : b=0
      · have ha : a ≠ 0 := by
          rcases hnormal with ha | hb'
          · exact ha
          · exact (hb' hb).elim
        have hkey : verticalKey (.line a b c hnormal) = -c/a := by
          simp [verticalKey,hb]
        have hxvalue : x=-c/a := by
          have hlin : a*x=-c := by rw [hb] at h; linarith
          calc
            x = (a*x)/a := by field_simp [ha]
            _ = (-c)/a := by rw [hlin]
            _ = -c/a := rfl
        have hxeq : x = verticalKey (.line a b c hnormal) :=
          hxvalue.trans hkey.symm
        exact (hx hxeq).elim
      · have hy : y = -(a*x+c)/b := by
          field_simp [hb]
          nlinarith
        change y ∈ (if h : b=0 then ∅ else ({-(a*x+c)/b} : Finset ℝ))
        rw [dite_eq_right hb]
        simp [hy]
  | circle center radiusSq =>
      change (x-center.1)^2+(y-center.2)^2=radiusSq at h
      let q := radiusSq-(x-center.1)^2
      have hsq : (y-center.2)^2=q := by
        dsimp [q]
        linarith
      by_cases hneg : q<0
      · have hnonneg : 0 ≤ (y-center.2)^2 := sq_nonneg _
        have : q < 0 := hneg
        nlinarith
      · have hq : 0≤q := le_of_not_gt hneg
        have hs : Real.sqrt q ^ 2=q := Real.sq_sqrt hq
        have hfactor :
            ((y-center.2)-Real.sqrt q)*((y-center.2)+Real.sqrt q)=0 := by
          nlinarith [hsq,hs]
        have hqnot : ¬ (radiusSq-(x-center.1)^2<0) := by
          simpa [q] using hneg
        change y ∈ (if hq : radiusSq-(x-center.1)^2<0 then ∅ else
          {center.2-Real.sqrt (radiusSq-(x-center.1)^2),
            center.2+Real.sqrt (radiusSq-(x-center.1)^2)})
        rw [dite_eq_right hqnot]
        change y ∈ ({center.2-Real.sqrt q,center.2+Real.sqrt q} : Finset ℝ)
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases mul_eq_zero.mp hfactor with hleft | hright
        · right
          nlinarith
        · left
          nlinarith

end PerturbationCurve

/-- There is a point in every open rectangle avoiding any prescribed finite
family of lines and circles. Choose a vertical coordinate outside the finite
set belonging to vertical lines; each remaining curve then contributes at
most two forbidden horizontal coordinates. -/
theorem exists_point_avoiding_finite_perturbation_curves
    (curves : Finset PerturbationCurve)
    {xlo xhi ylo yhi : ℝ} (hx : xlo<xhi) (hy : ylo<yhi) :
    ∃ p : Point,
      p.1∈Set.Ioo xlo xhi ∧ p.2∈Set.Ioo ylo yhi ∧
      ∀ curve, curve∈curves → ¬curve.contains p := by
  classical
  let badVerticalCoordinates : Finset ℝ := curves.image PerturbationCurve.verticalKey
  obtain ⟨x,hxmem,hxnot⟩ :=
    Set.Infinite.exists_notMem_finset (Set.Ioo_infinite hx) badVerticalCoordinates
  let badHorizontalCoordinates : Finset ℝ := curves.biUnion (fun curve => curve.yCandidates x)
  obtain ⟨y,hymem,hynot⟩ :=
    Set.Infinite.exists_notMem_finset (Set.Ioo_infinite hy) badHorizontalCoordinates
  refine ⟨(x,y),hxmem,hymem,?_⟩
  intro curve hcurve hcontains
  have hxcurve : x≠curve.verticalKey := by
    intro heq
    apply hxnot
    exact Finset.mem_image.mpr ⟨curve,hcurve,heq.symm⟩
  have hycandidate := curve.mem_yCandidates_of_contains x y hxcurve hcontains
  apply hynot
  exact Finset.mem_biUnion.mpr ⟨curve,hcurve,hycandidate⟩

private theorem length_vsmul_nonneg {p : Point} {a : ℝ} (ha : 0 ≤ a) :
    length (vsmul a p)=a*length p := by
  unfold length
  rw [sqNorm_scale,Real.sqrt_mul (sq_nonneg a) (sqNorm p),
    Real.sqrt_sq_eq_abs,abs_of_nonneg ha]

/-- Every point of the closed unit disk has an open rectangle inside that disk
and inside any prescribed positive movement budget. The rectangle is centered
at a slight contraction toward the origin. -/
theorem exists_open_box_inside_disk_and_movement
    (center : Point) (δ : ℝ) (hδ : 0 < δ)
    (hcenter : inUnitDisk center) :
    ∃ xlo xhi ylo yhi, xlo<xhi ∧ ylo<yhi ∧
      ∀ p, p.1∈Set.Ioo xlo xhi → p.2∈Set.Ioo ylo yhi →
        inUnitDisk p ∧ length (vsub center p)<δ := by
  let η := min (δ/4) (1/2 : ℝ)
  let α := 1-η
  let q := vsmul α center
  let ε := η/8
  have hη : 0<η := lt_min (by positivity) (by norm_num)
  have hηδ : η≤δ/4 := min_le_left _ _
  have hηHalf : η≤1/2 := min_le_right _ _
  have hαNonneg : 0≤α := by dsimp [α]; linarith
  have hcenterNorm : sqNorm center≤1 := (unitDisk_iff center).mp hcenter
  have hcenterLen : length center≤1 := by
    have hs := length_sq center
    have hn := length_nonneg center
    nlinarith
  have hqLen : length q=α*length center := by
    dsimp [q,α]
    exact length_vsmul_nonneg hαNonneg
  have hqBound : length q≤1-η := by
    rw [hqLen]
    have := mul_le_mul_of_nonneg_left hcenterLen hαNonneg
    dsimp [α]
    linarith
  have hmovementCenter : length (vsub center q)=η*length center := by
    have hvec : vsub center q=vsmul η center := by
      apply Prod.ext <;> dsimp [q,α,vsub,vsmul] <;> ring
    rw [hvec]
    exact length_vsmul_nonneg hη.le
  refine ⟨q.1-ε,q.1+ε,q.2-ε,q.2+ε,?_,?_,?_⟩
  · dsimp [ε]
    linarith
  · dsimp [ε]
    linarith
  · intro p hp₁ hp₂
    have hε : 0<ε := by dsimp [ε]; positivity
    have hp₁' : q.1-ε<p.1 ∧ p.1<q.1+ε := by simpa [ε] using hp₁
    have hp₂' : q.2-ε<p.2 ∧ p.2<q.2+ε := by simpa [ε] using hp₂
    have hxabs : |p.1-q.1|<ε := by
      rw [abs_lt]
      exact ⟨by linarith [hp₁'.1],by linarith [hp₁'.2]⟩
    have hyabs : |p.2-q.2|<ε := by
      rw [abs_lt]
      exact ⟨by linarith [hp₂'.1],by linarith [hp₂'.2]⟩
    have hxSq : (p.1-q.1)^2<ε^2 := by
      rw [sq_lt_sq,abs_of_nonneg hε.le]
      exact hxabs
    have hySq : (p.2-q.2)^2<ε^2 := by
      rw [sq_lt_sq,abs_of_nonneg hε.le]
      exact hyabs
    have hboxLen : length (vsub p q)<η/4 := by
      have hlenSq := length_sq (vsub p q)
      dsimp [sqNorm,vsub] at hlenSq
      have hupper : length (vsub p q)^2 < (η/4)^2 := by
        dsimp [ε] at hxSq hySq
        change length (p.1-q.1,p.2-q.2)^2 < (η/4)^2
        rw [hlenSq]
        have hsum : (p.1-q.1)^2+(p.2-q.2)^2 <
            (η/8)^2+(η/8)^2 := add_lt_add hxSq hySq
        nlinarith [hsum,hη]
      have hnonneg := length_nonneg (vsub p q)
      nlinarith
    have hmove : length (vsub center p)<δ := by
      have htriangle := length_vsub_triangle center q p
      have hswap := length_vsub_swap p q
      have hqToP : length (vsub q p)=length (vsub p q) := length_vsub_swap q p
      have hcenterMove : length (vsub center q)≤η := by
        rw [hmovementCenter]
        nlinarith [hcenterLen]
      have hηRatio : η+η/4<δ := by nlinarith [hηδ,hδ]
      calc
        length (vsub center p) ≤ length (vsub center q)+length (vsub q p) := htriangle
        _ = length (vsub center q)+length (vsub p q) := by rw [hqToP]
        _ < η+η/4 := add_lt_add_of_le_of_lt hcenterMove hboxLen
        _ < δ := hηRatio
    have hpLen : length p<1 := by
      have htriangle := length_vsub_triangle p q (0,0)
      have hqToZero : length (vsub q (0,0))=length q := by
        simp [length,vsub,sqNorm]
      have hpToZero : length (vsub p (0,0))=length p := by
        simp [length,vsub,sqNorm]
      rw [hpToZero,hqToZero] at htriangle
      have hswap := length_vsub_swap p q
      have hqToP : length (vsub p q)=length (vsub q p) := length_vsub_swap p q
      have hqDist : length (vsub p q)=length (vsub q p) := hqToP
      have hbound : length (vsub p q)<η/4 := by
        simpa [length_vsub_swap] using hboxLen
      have hineq : length p≤length (vsub p q)+length q := by
        simpa [hpToZero,hqToZero] using htriangle
      nlinarith [hineq,hqBound,hbound,hη]
    have hunit : inUnitDisk p := by
      apply (unitDisk_iff p).2
      have hs := length_sq p
      have hn := length_nonneg p
      nlinarith
    exact ⟨hunit,hmove⟩

/-- A finite line/circle family can be avoided while remaining inside the
unit disk and within an arbitrarily small move of any current center. -/
theorem exists_point_avoiding_curves_within_disk_movement
    (center : Point) (δ : ℝ) (hδ : 0<δ)
    (hcenter : inUnitDisk center) (curves : Finset PerturbationCurve) :
    ∃ p, inUnitDisk p ∧ length (vsub center p)<δ ∧
      ∀ curve, curve∈curves → ¬curve.contains p := by
  obtain ⟨xlo,xhi,ylo,yhi,hx,hy,hbox⟩ :=
    exists_open_box_inside_disk_and_movement center δ hδ hcenter
  obtain ⟨p,hxp,hyp,havoid⟩ :=
    exists_point_avoiding_finite_perturbation_curves curves hx hy
  obtain ⟨hp,hmove⟩ := hbox p hxp hyp
  exact ⟨p,hp,hmove,havoid⟩

/-- The line through two distinct points, in the curve language above. -/
noncomputable def pairLine {n : ℕ} (centers : Fin n → Point)
    (hinjective : Function.Injective centers) (i j : Fin n) :
    PerturbationCurve := by
  classical
  by_cases hij : i=j
  · exact .line 1 0 0 (Or.inl (by norm_num))
  · let a := centers i
    let d := vsub (centers j) (centers i)
    have hd : d ≠ (0,0) := by
      intro hz
      apply hij
      apply hinjective
      apply Prod.ext
      · have h := congrArg Prod.fst hz
        dsimp [d,vsub] at h
        linarith
      · have h := congrArg Prod.snd hz
        dsimp [d,vsub] at h
        linarith
    have hnormal : -d.2 ≠ 0 ∨ d.1 ≠ 0 := by
      by_cases hdy : d.2=0
      · right
        intro hdx
        apply hd
        apply Prod.ext <;> simp [hdy,hdx]
      · left
        intro hzero
        exact hdy (neg_eq_zero.mp hzero)
    exact .line (-d.2) d.1 (d.2*a.1-d.1*a.2) hnormal

theorem pairLine_contains_iff {n : ℕ} (centers : Fin n → Point)
    (hinjective : Function.Injective centers) {i j : Fin n} (hij : i≠j)
    (p : Point) :
    (pairLine centers hinjective i j).contains p ↔
      PerturbationCurve.orientation (centers i) (centers j) p=0 := by
  simp [pairLine,hij,PerturbationCurve.contains,
    PerturbationCurve.orientation,cross,vsub]
  ring_nf

noncomputable def circumCircle (a b c : Point)
    (_harea : PerturbationCurve.orientation a b c ≠ 0) :
    PerturbationCurve :=
  .circle (circumcenter a b c)
    (sqDist (circumcenter a b c) a)

noncomputable def tripleCircle {n : ℕ} (centers : Fin n → Point)
    (i j k : Fin n) : PerturbationCurve := by
  classical
  by_cases harea : PerturbationCurve.orientation
      (centers i) (centers j) (centers k) ≠ 0
  · exact circumCircle (centers i) (centers j) (centers k) harea
  · exact .circle (centers i) 0

def FourPointCocircular (a b c p : Point) : Prop :=
  ∃ q, sqDist q a=sqDist q b ∧ sqDist q a=sqDist q c ∧ sqDist q a=sqDist q p

def BoundaryCircumcenter (a b c : Point) : Prop :=
  ∃ q, sqNorm q = 1 ∧ sqDist q a = sqDist q b ∧ sqDist q a = sqDist q c

theorem BoundaryCircumcenter.rotate {a b c : Point}
    (h : BoundaryCircumcenter a b c) : BoundaryCircumcenter b c a := by
  rcases h with ⟨q, hq, hab, hac⟩
  exact ⟨q, hq, hab.symm.trans hac, hab.symm⟩

theorem FourPointCocircular.rotate {a b c d : Point}
    (h : FourPointCocircular a b c d) :
    FourPointCocircular b c d a := by
  rcases h with ⟨q, hab, hac, had⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · exact hab.symm.trans hac
  · exact hab.symm.trans had
  · exact hab.symm

private theorem sqDist_bisector_identity (q a b : Point) :
    sqDist q a = sqDist q b ↔
      2 * dot (vsub b a) q = sqNorm b - sqNorm a := by
  rw [sqDist_eq, sqDist_eq]
  dsimp [vsub, dot]
  constructor <;> intro h <;> nlinarith

private theorem sqNorm_difference_midpoint (a b : Point) :
    sqNorm b - sqNorm a =
      2 * dot (vsub b a) (blend (1/2 : ℝ) a b) := by
  dsimp [sqNorm, dot, vsub, blend]
  ring

private theorem vector_eq_dot_scale_of_parallel {q v : Point}
    (hq : sqNorm q = 1) (hcross : cross v q = 0) :
    vsmul (dot q v) q = v := by
  have hcross' : cross q v = 0 := by
    dsimp [cross] at hcross ⊢
    linarith
  have hxid :
      (dot q v) * q.1 - v.1 = (sqNorm q - 1) * v.1 + q.2 * cross q v := by
    dsimp [dot, cross, sqNorm]
    ring
  have hyid :
      (dot q v) * q.2 - v.2 = (sqNorm q - 1) * v.2 - q.1 * cross q v := by
    dsimp [dot, cross, sqNorm]
    ring
  rw [hq, hcross'] at hxid hyid
  apply Prod.ext
  · dsimp [vsmul]
    linarith
  · dsimp [vsmul]
    linarith

/-- A perpendicular bisector of two distinct points in the closed unit disk
cannot be tangent to the unit circle: it contains the strict interior
midpoint of the two centers. -/
theorem no_bisector_tangent_to_unit_boundary {a b q : Point}
    (ha : inUnitDisk a) (hb : inUnitDisk b) (hab : a ≠ b)
    (hq : sqNorm q = 1)
    (hparallel : cross (vsub b a) q = 0)
    (hequidistant : sqDist q a = sqDist q b) : False := by
  let mid := blend (1/2 : ℝ) a b
  let v := vsub b a
  let lam := dot q v
  have hdist : 0 < sqDist a b := sqDist_pos hab
  have hmid : sqNorm mid < 1 := by
    have ha' : sqNorm a ≤ 1 := (unitDisk_iff a).mp ha
    have hb' : sqNorm b ≤ 1 := (unitDisk_iff b).mp hb
    have hformula : sqNorm mid =
        (sqNorm a + sqNorm b) / 2 - sqDist a b / 4 := by
      change sqNorm (blend (1/2 : ℝ) a b) = _
      rw [blend_sqNorm]
      norm_num
      ring
    rw [hformula]
    nlinarith
  have hv : vsmul lam q = v := by
    dsimp [lam, v]
    exact vector_eq_dot_scale_of_parallel hq hparallel
  have hlam : lam ≠ 0 := by
    intro hz
    have hv0 : v = (0,0) := by
      rw [← hv, hz]
      simp [vsmul]
    have hv0' : vsub b a = (0,0) := by simpa [v] using hv0
    apply hab
    apply Prod.ext
    · have h := congrArg Prod.fst hv0'
      dsimp [vsub] at h
      linarith
    · have h := congrArg Prod.snd hv0'
      dsimp [vsub] at h
      linarith
  have hdot : dot v q = dot v mid := by
    have h := (sqDist_bisector_identity q a b).mp hequidistant
    rw [sqNorm_difference_midpoint] at h
    dsimp [v, mid] at h ⊢
    nlinarith
  have hdotQ : dot v q = lam := by
    calc
      dot v q = dot (vsmul lam q) q := by rw [hv]
      _ = lam := by
        dsimp [dot, vsmul]
        calc
          lam * q.1 * q.1 + lam * q.2 * q.2 =
              lam * (q.1^2 + q.2^2) := by ring
          _ = lam := by
            have hq' : q.1^2 + q.2^2 = 1 := by simpa [sqNorm] using hq
            rw [hq']
            ring
  have hdotMid : dot v mid = lam * dot q mid := by
    rw [← hv]
    dsimp [dot, vsmul]
    ring
  have hqmid : dot q mid = 1 := by
    have heq : lam * (1 - dot q mid) = 0 := by
      rw [hdotQ, hdotMid] at hdot
      nlinarith
    rcases mul_eq_zero.mp heq with hz | hz
    · exact (hlam hz).elim
    · linarith
  have hqLen : length q = 1 := by
    have hs := length_sq q
    have hn := length_nonneg q
    nlinarith
  have hmidLen : length mid < 1 := by
    have hs := length_sq mid
    have hn := length_nonneg mid
    nlinarith
  have hdotBound := dot_le_length_mul q mid
  rw [hqLen] at hdotBound
  linarith

noncomputable def bisectorMidpoint (a b : Point) : Point := blend (1/2 : ℝ) a b

def perpendicularDirection (a b : Point) : Point :=
  (-(vsub b a).2, (vsub b a).1)

noncomputable def boundaryBisectorParameter (a b q : Point) : ℝ :=
  dot (perpendicularDirection a b) (vsub q (bisectorMidpoint a b)) /
    sqNorm (perpendicularDirection a b)

noncomputable def boundaryBisectorPolynomial (a b : Point) : Polynomial ℝ :=
  Polynomial.C (sqNorm (perpendicularDirection a b)) * Polynomial.X^2 +
    Polynomial.C (2 * dot (perpendicularDirection a b) (bisectorMidpoint a b)) *
      Polynomial.X +
    Polynomial.C (sqNorm (bisectorMidpoint a b) - 1)

private theorem center_difference_ne_zero {a b : Point} (hab : a ≠ b) :
    vsub b a ≠ (0,0) := by
  intro h
  apply hab
  apply Prod.ext
  · have hx := congrArg Prod.fst h
    dsimp [vsub] at hx
    linarith
  · have hy := congrArg Prod.snd h
    dsimp [vsub] at hy
    linarith

private theorem bisector_perpendicular_direction_sqNorm (a b : Point) :
    sqNorm (perpendicularDirection a b) = sqNorm (vsub b a) := by
  dsimp [perpendicularDirection, sqNorm]
  ring

private theorem boundaryBisectorPoint_reconstruction {a b q : Point}
    (hab : a ≠ b) (hequidistant : sqDist q a = sqDist q b) :
    q = vadd (vsmul (boundaryBisectorParameter a b q)
      (perpendicularDirection a b)) (bisectorMidpoint a b) := by
  let v := vsub b a
  let n := perpendicularDirection a b
  let x := vsub q (bisectorMidpoint a b)
  have hvne : v ≠ (0,0) := by simpa [v] using center_difference_ne_zero hab
  have hvpos : 0 < sqNorm v := sqNorm_pos v hvne
  have hnpos : 0 < sqNorm n := by
    rw [show n = perpendicularDirection a b by rfl,
      bisector_perpendicular_direction_sqNorm]
    exact hvpos
  have hnv : dot n v = 0 := by
    dsimp [n, v, perpendicularDirection, vsub, dot]
    ring
  have hbis' : dot (vsub b a) q =
      dot (vsub b a) (bisectorMidpoint a b) := by
    have h := (sqDist_bisector_identity q a b).mp hequidistant
    rw [sqNorm_difference_midpoint] at h
    dsimp [bisectorMidpoint]
    nlinarith
  have hbis : dot v q = dot v (bisectorMidpoint a b) := by
    simpa [v] using hbis'
  have hxorth : dot v x = 0 := by
    dsimp [x, v, dot, vsub, bisectorMidpoint, blend] at hbis ⊢
    nlinarith
  have hdecomp := orthogonal_decomposition n v x hnv hnpos hvpos
  rw [hxorth] at hdecomp
  simp [vsmul, vadd] at hdecomp
  have hx : x = vsmul (boundaryBisectorParameter a b q) n := by
    simpa [x, n, boundaryBisectorParameter, bisectorMidpoint, vsmul] using hdecomp
  calc
    q = vadd (vsub q (bisectorMidpoint a b)) (bisectorMidpoint a b) := by
      apply Prod.ext <;> dsimp [vadd, vsub] <;> ring
    _ = vadd (vsmul (boundaryBisectorParameter a b q) n)
        (bisectorMidpoint a b) := by rw [← hx]
    _ = vadd (vsmul (boundaryBisectorParameter a b q)
        (perpendicularDirection a b)) (bisectorMidpoint a b) := by rfl

theorem boundaryBisectorParameter_isRoot {a b q : Point}
    (hab : a ≠ b) (hq : sqNorm q = 1)
    (hequidistant : sqDist q a = sqDist q b) :
    (boundaryBisectorPolynomial a b).IsRoot (boundaryBisectorParameter a b q) := by
  let t := boundaryBisectorParameter a b q
  have hrep := boundaryBisectorPoint_reconstruction hab hequidistant
  have hEval : (boundaryBisectorPolynomial a b).eval t =
      sqNorm (vadd (vsmul t (perpendicularDirection a b))
        (bisectorMidpoint a b)) - 1 := by
    simp [boundaryBisectorPolynomial]
    dsimp [sqNorm, vadd, vsmul, dot]
    ring
  change (boundaryBisectorPolynomial a b).eval t = 0
  rw [hEval, ← hrep]
  linarith

private theorem boundaryBisectorPolynomial_ne_zero {a b : Point} (hab : a ≠ b) :
    boundaryBisectorPolynomial a b ≠ 0 := by
  have hvne := center_difference_ne_zero hab
  have hvpos : 0 < sqNorm (vsub b a) := sqNorm_pos (vsub b a) hvne
  have hnpos : 0 < sqNorm (perpendicularDirection a b) := by
    rw [bisector_perpendicular_direction_sqNorm]
    exact hvpos
  have hcoeff' : (boundaryBisectorPolynomial a b).coeff 2 =
      sqNorm (perpendicularDirection a b) := by
    simp [boundaryBisectorPolynomial, Polynomial.coeff_one]
  intro hzero
  have hcoeff : (boundaryBisectorPolynomial a b).coeff 2 = 0 := by
    have h := congrArg (fun p : Polynomial ℝ => p.coeff 2) hzero
    simpa using h
  rw [hcoeff'] at hcoeff
  linarith

theorem boundaryBisectorSolutions_finite {a b : Point} (hab : a ≠ b) :
    {q : Point | sqNorm q = 1 ∧ sqDist q a = sqDist q b}.Finite := by
  let solutions : Set Point := {q | sqNorm q = 1 ∧ sqDist q a = sqDist q b}
  let roots : Set ℝ := {t | (boundaryBisectorPolynomial a b).IsRoot t}
  have hroots : roots.Finite :=
    Polynomial.finite_setOfPred_isRoot (boundaryBisectorPolynomial_ne_zero hab)
  have hmaps : Set.MapsTo (boundaryBisectorParameter a b) solutions roots := by
    intro q hq
    exact boundaryBisectorParameter_isRoot hab hq.1 hq.2
  have hinj : Set.InjOn (boundaryBisectorParameter a b) solutions := by
    intro q hq q' hq' heq
    rw [boundaryBisectorPoint_reconstruction hab hq.2,
      boundaryBisectorPoint_reconstruction hab hq'.2, heq]
  exact hroots.of_injOn hmaps hinj

noncomputable def boundaryBisectorAvoidanceCurves (a b : Point)
    (hab : a ≠ b) : Finset PerturbationCurve := by
  classical
  exact (boundaryBisectorSolutions_finite hab).toFinset.image
    (fun q => PerturbationCurve.circle q (sqDist q a))

theorem boundaryCircumcircle_contains_point {a p q : Point}
    (hequidistant : sqDist q a = sqDist q p) :
    (PerturbationCurve.circle q (sqDist q a)).contains p := by
  have hcoord : (p.1-q.1)^2+(p.2-q.2)^2=sqDist q p := by
    dsimp [sqDist]
    ring
  simp only [PerturbationCurve.contains]
  rw [hcoord, hequidistant.symm]

theorem boundaryBisectorCircle_mem {a b q : Point} (hab : a ≠ b)
    (hq : sqNorm q = 1) (hequidistant : sqDist q a = sqDist q b) :
    PerturbationCurve.circle q (sqDist q a) ∈
      boundaryBisectorAvoidanceCurves a b hab := by
  classical
  unfold boundaryBisectorAvoidanceCurves
  apply Finset.mem_image.mpr
  refine ⟨q, ?_, rfl⟩
  exact (boundaryBisectorSolutions_finite hab).mem_toFinset.mpr
    ⟨hq, hequidistant⟩

/-- Any four points on one circle with a noncollinear first triple have the
fourth point on the explicitly computed circumcircle of that triple. -/
theorem fourPointCocircular_mem_circumCircle
    {a b c p q : Point}
    (harea : PerturbationCurve.orientation a b c ≠ 0)
    (hq : sqDist q a=sqDist q b ∧ sqDist q a=sqDist q c ∧ sqDist q a=sqDist q p) :
    (circumCircle a b c harea).contains p := by
  have hcirc := PerturbationCurve.circum_equidistant a b c
    (by simpa [PerturbationCurve.orientation] using harea)
  have heq : q=circumcenter a b c :=
    PerturbationCurve.equidistant_center_unique
      (by simpa [PerturbationCurve.orientation] using harea)
      ⟨hq.1,hq.2.1⟩ hcirc
  have hdist := hq.2.2
  rw [heq] at hdist
  simp only [PerturbationCurve.contains,circumCircle]
  have hsymm :
      (p.1-(circumcenter a b c).1)^2+
        (p.2-(circumcenter a b c).2)^2 =
      sqDist (circumcenter a b c) p := by
    dsimp [sqDist]
    ring
  rw [hsymm]
  exact hdist.symm

/-- A finite set of distinct centers can be enlarged by a point in any open
box while avoiding collisions and collinearity with every existing pair. This
is the first concrete use of the finite line/circle avoidance lemma in the
general-position reduction. -/
theorem exists_point_avoiding_existing_centers_and_collinearities
    {n : ℕ} (centers : Fin n → Point)
    (hinjective : Function.Injective centers)
    {xlo xhi ylo yhi : ℝ} (hx : xlo<xhi) (hy : ylo<yhi) :
    ∃ p : Point,
      p.1∈Set.Ioo xlo xhi ∧ p.2∈Set.Ioo ylo yhi ∧
      (∀ i, p≠centers i) ∧
      (∀ i j, i≠j →
        PerturbationCurve.orientation (centers i) (centers j) p ≠ 0) := by
  classical
  let collisions : Finset PerturbationCurve :=
    Finset.univ.image (fun i : Fin n => PerturbationCurve.circle (centers i) 0)
  let pairLines : Finset PerturbationCurve :=
    Finset.univ.image (fun ij : Fin n × Fin n =>
      pairLine centers hinjective ij.1 ij.2)
  let forbidden := collisions ∪ pairLines
  obtain ⟨p,hxp,hyp,havoid⟩ :=
    exists_point_avoiding_finite_perturbation_curves forbidden hx hy
  refine ⟨p,hxp,hyp,?_,?_⟩
  · intro i heq
    have hmem : PerturbationCurve.circle (centers i) 0 ∈ forbidden := by
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hcurve : (PerturbationCurve.circle (centers i) 0).contains p := by
      change (p.1-(centers i).1)^2+(p.2-(centers i).2)^2=0
      have hfst : p.1=(centers i).1 := congrArg Prod.fst heq
      have hsnd : p.2=(centers i).2 := congrArg Prod.snd heq
      rw [hfst,hsnd]
      simp
    exact (havoid _ hmem hcurve).elim
  · intro i j hij hzero
    have hmem : pairLine centers hinjective i j ∈ forbidden := by
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    have hcurve := (pairLine_contains_iff centers hinjective hij p).2 hzero
    exact (havoid _ hmem hcurve).elim

/-- A new point can also avoid every circumcircle determined by three
noncollinear existing centers. Together with the previous extension theorem,
this constructs a finite configuration with no collisions, no collinear
triples, and no four cocircular points inside any prescribed open box. -/
theorem exists_point_avoiding_existing_degeneracies
    {n : ℕ} (centers : Fin n → Point)
    (hinjective : Function.Injective centers)
    (hnoThree : ∀ i j k, i≠j → j≠k → i≠k →
      PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {xlo xhi ylo yhi : ℝ} (hx : xlo<xhi) (hy : ylo<yhi) :
    ∃ p : Point,
      p.1∈Set.Ioo xlo xhi ∧ p.2∈Set.Ioo ylo yhi ∧
      (∀ i, p≠centers i) ∧
      (∀ i j, i≠j → PerturbationCurve.orientation (centers i) (centers j) p ≠ 0) ∧
      (∀ i j k, i≠j → j≠k → i≠k →
        ¬ FourPointCocircular (centers i) (centers j) (centers k) p) ∧
      (∀ i j k, i≠j → j≠k → i≠k →
        ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) ∧
      (∀ i j, i≠j → ¬ BoundaryCircumcenter (centers i) (centers j) p) := by
  classical
  let collisions : Finset PerturbationCurve :=
    Finset.univ.image (fun i : Fin n => PerturbationCurve.circle (centers i) 0)
  let pairLines : Finset PerturbationCurve :=
    Finset.univ.image (fun ij : Fin n × Fin n =>
      pairLine centers hinjective ij.1 ij.2)
  let tripleCircles : Finset PerturbationCurve :=
    Finset.univ.image (fun ijk : Fin n × Fin n × Fin n =>
      tripleCircle centers ijk.1 ijk.2.1 ijk.2.2)
  let boundaryCircles : Finset PerturbationCurve :=
    Finset.univ.biUnion (fun ij : Fin n × Fin n =>
      if hab : centers ij.1 ≠ centers ij.2 then
        boundaryBisectorAvoidanceCurves (centers ij.1) (centers ij.2) hab
      else ∅)
  let forbidden := ((collisions ∪ pairLines) ∪ tripleCircles) ∪ boundaryCircles
  obtain ⟨p,hxp,hyp,havoid⟩ :=
    exists_point_avoiding_finite_perturbation_curves forbidden hx hy
  refine ⟨p,hxp,hyp,?_,?_,?_,?_,?_⟩
  · intro i heq
    have hmem : PerturbationCurve.circle (centers i) 0 ∈ forbidden := by
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hcurve : (PerturbationCurve.circle (centers i) 0).contains p := by
      change (p.1-(centers i).1)^2+(p.2-(centers i).2)^2=0
      have hfst : p.1=(centers i).1 := congrArg Prod.fst heq
      have hsnd : p.2=(centers i).2 := congrArg Prod.snd heq
      rw [hfst,hsnd]
      simp
    exact (havoid _ hmem hcurve).elim
  · intro i j hij hzero
    have hmem : pairLine centers hinjective i j ∈ forbidden := by
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
    have hcurve := (pairLine_contains_iff centers hinjective hij p).2 hzero
    exact (havoid _ hmem hcurve).elim
  · intro i j k hij hjk hik hcircle
    have harea := hnoThree i j k hij hjk hik
    have hmem : tripleCircle centers i j k ∈ forbidden := by
      apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_image.mpr ⟨(i,j,k),Finset.mem_univ _,rfl⟩
    rcases hcircle with ⟨q,hqa,hqb,hqp⟩
    have hcurve := fourPointCocircular_mem_circumCircle harea ⟨hqa,hqb,hqp⟩
    have htripleEq : tripleCircle centers i j k =
        circumCircle (centers i) (centers j) (centers k) harea := by
      simp [tripleCircle,harea]
    have hmemCircle : circumCircle (centers i) (centers j) (centers k) harea ∈ forbidden := by
      rw [← htripleEq]
      exact hmem
    exact (havoid _ hmemCircle hcurve).elim
  · exact hnoBoundary
  · intro i j hij hboundary
    rcases hboundary with ⟨q, hq, hqi, hqp⟩
    let curve := PerturbationCurve.circle q (sqDist q (centers i))
    have hcurve : curve.contains p := by
      dsimp [curve]
      exact boundaryCircumcircle_contains_point hqp
    have hcentersNe : centers i ≠ centers j := by
      intro heq
      apply hij
      exact hinjective heq
    have hpair : curve ∈
        boundaryBisectorAvoidanceCurves (centers i) (centers j) hcentersNe := by
      dsimp [curve]
      exact boundaryBisectorCircle_mem hcentersNe hq hqi
    have hfamily : curve ∈ boundaryCircles := by
      dsimp [boundaryCircles]
      apply Finset.mem_biUnion.mpr
      refine ⟨(i,j), Finset.mem_univ _, ?_⟩
      simpa [hcentersNe] using hpair
    have hmem : curve ∈ forbidden := Finset.mem_union.mpr (Or.inr hfamily)
    exact (havoid curve hmem (by simpa [curve] using hcurve)).elim

/-- Combine the general-position extension with a rectangle that stays inside
the unit disk and movement budget. This is a one-center selection step for a
future sequential perturbation proof. -/
theorem exists_general_position_extension_within_disk
    {n : ℕ} (centers : Fin n → Point)
    (hinjective : Function.Injective centers)
    (hnoThree : ∀ i j k, i≠j → j≠k → i≠k →
      PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (center : Point) (δ : ℝ) (hδ : 0<δ) (hcenter : inUnitDisk center) :
    ∃ p : Point, inUnitDisk p ∧ length (vsub center p)<δ ∧
      (∀ i, p≠centers i) ∧
      (∀ i j, i≠j → PerturbationCurve.orientation (centers i) (centers j) p ≠ 0) ∧
      (∀ i j k, i≠j → j≠k → i≠k →
        ¬ FourPointCocircular (centers i) (centers j) (centers k) p) ∧
      (∀ i j k, i≠j → j≠k → i≠k →
        ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) ∧
      (∀ i j, i≠j → ¬ BoundaryCircumcenter (centers i) (centers j) p) := by
  obtain ⟨xlo,xhi,ylo,yhi,hx,hy,hbox⟩ :=
    exists_open_box_inside_disk_and_movement center δ hδ hcenter
  obtain ⟨p,hxp,hyp,hposition⟩ :=
    exists_point_avoiding_existing_degeneracies centers hinjective hnoThree
      hnoBoundary hx hy
  obtain ⟨hp,hmove⟩ := hbox p hxp hyp
  exact ⟨p,hp,hmove,hposition.1,hposition.2.1,hposition.2.2.1,
    hposition.2.2.2.1,hposition.2.2.2.2⟩

/-! A finite family of centers can be moved, one at a time, into general
position inside the unit disk.  Each move is bounded independently by the
same positive slack.  This is the finite, iterated form of the one-center
avoidance lemma above. -/

theorem exists_finite_general_position_perturbation :
    ∀ {n : ℕ} (centers : Fin n → Point),
      (∀ i, inUnitDisk (centers i)) →
      ∀ (δ : ℝ), 0 < δ →
      ∃ refined : Fin n → Point,
        (∀ i, inUnitDisk (refined i)) ∧
        (∀ i, length (vsub (centers i) (refined i)) < δ) ∧
        Function.Injective refined ∧
        (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
          PerturbationCurve.orientation (refined i) (refined j) (refined k) ≠ 0) ∧
        (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
          ¬ FourPointCocircular (refined i) (refined j) (refined k) (refined l)) ∧
        (∀ i j k, i ≠ j → j ≠ k → i ≠ k →
          ¬ BoundaryCircumcenter (refined i) (refined j) (refined k)) := by
  intro n
  induction n with
  | zero =>
      intro centers hcenters δ hδ
      refine ⟨Fin.elim0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i j hij
        exact Fin.elim0 i
      · intro i j k hij hjk hik
        exact Fin.elim0 i
      · intro i j k l hij hik hil hjk hjl hkl
        exact Fin.elim0 i
      · intro i j k hij hjk hik
        exact Fin.elim0 i
  | succ n ih =>
      intro centers hcenters δ hδ
      let tail : Fin n → Point := fun i => centers i.succ
      have htailDisk : ∀ i, inUnitDisk (tail i) := by
        intro i
        exact hcenters i.succ
      obtain ⟨tail', htailDisk', htailMove, htailInj, htailNoThree,
        htailNoFour, htailNoBoundary⟩ := ih tail htailDisk δ hδ
      obtain ⟨p, hpDisk, hpMove, hpDistinct, hpNoThree, hpNoFour,
        hpNoBoundaryOld, hpNoBoundaryNew⟩ :=
        exists_general_position_extension_within_disk tail' htailInj
          htailNoThree htailNoBoundary (centers 0) δ hδ (hcenters 0)
      let refined : Fin (n + 1) → Point := Fin.cons p tail'
      refine ⟨refined, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa [refined] using hpDisk
        · 
          simpa [refined] using htailDisk' i
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa [refined, tail] using hpMove
        · 
          simpa [refined, tail] using htailMove i
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j =>
                exact False.elim (hpDistinct j (by simpa [refined] using hij))
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                exact False.elim (hpDistinct i (by simpa [refined] using hij.symm))
            | succ j =>
                have htail : tail' i = tail' j := by simpa [refined] using hij
                exact congrArg Fin.succ (htailInj htail)
      · intro i j k hij hjk hik
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j =>
                cases k using Fin.cases with
                | zero => exact (hik rfl).elim
                | succ k =>
                    have hjk' : j ≠ k := by simpa using hjk
                    rw [PerturbationCurve.orientation_cyclic]
                    simpa [refined] using hpNoThree j k hjk'
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                cases k using Fin.cases with
                | zero => exact (hjk rfl).elim
                | succ k =>
                    have hik' : i ≠ k := by simpa using hik
                    rw [PerturbationCurve.orientation_cyclic,
                      PerturbationCurve.orientation_cyclic]
                    simpa [refined] using hpNoThree k i (Ne.symm hik')
            | succ j =>
                cases k using Fin.cases with
                | zero =>
                    have hij' : i ≠ j := by simpa using hij
                    simpa [refined] using hpNoThree i j hij'
                | succ k =>
                    have hij' : i ≠ j := by simpa using hij
                    have hjk' : j ≠ k := by simpa using hjk
                    have hik' : i ≠ k := by simpa using hik
                    exact htailNoThree i j k hij' hjk' hik'
      · intro i j k l hij hik hil hjk hjl hkl hbad
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j =>
                cases k using Fin.cases with
                | zero => exact (hik rfl).elim
                | succ k =>
                    cases l using Fin.cases with
                    | zero => exact (hil rfl).elim
                    | succ l =>
                        have hjk' : j ≠ k := by simpa using hjk
                        have hjl' : j ≠ l := by simpa using hjl
                        have hkl' : k ≠ l := by simpa using hkl
                        have hrot := FourPointCocircular.rotate hbad
                        exact hpNoFour j k l hjk' hkl' hjl' (by
                          simpa [refined] using hrot)
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                cases k using Fin.cases with
                | zero => exact (hjk rfl).elim
                | succ k =>
                    cases l using Fin.cases with
                    | zero => exact (hjl rfl).elim
                    | succ l =>
                        have hkl' : k ≠ l := by simpa using hkl
                        have hki : k ≠ i := by simpa using hik.symm
                        have hli : l ≠ i := by simpa using hil.symm
                        have hrot := (FourPointCocircular.rotate hbad).rotate
                        exact hpNoFour k l i hkl' hli hki (by
                          simpa [refined] using hrot)
            | succ j =>
                cases k using Fin.cases with
                | zero =>
                    cases l using Fin.cases with
                    | zero => exact (hkl rfl).elim
                    | succ l =>
                        have hij' : i ≠ j := by simpa using hij
                        have hil' : i ≠ l := by simpa using hil
                        have hjl' : j ≠ l := by simpa using hjl
                        have hrot := ((FourPointCocircular.rotate hbad).rotate).rotate
                        exact hpNoFour l i j hil'.symm hij' hjl'.symm (by
                          simpa [refined] using hrot)
                | succ k =>
                    cases l using Fin.cases with
                    | zero =>
                        have hij' : i ≠ j := by simpa using hij
                        have hjk' : j ≠ k := by simpa using hjk
                        have hik' : i ≠ k := by simpa using hik
                        exact hpNoFour i j k hij' hjk' hik' (by
                          simpa [refined] using hbad)
                    | succ l =>
                        have hij' : i ≠ j := by simpa using hij
                        have hik' : i ≠ k := by simpa using hik
                        have hil' : i ≠ l := by simpa using hil
                        have hjk' : j ≠ k := by simpa using hjk
                        have hjl' : j ≠ l := by simpa using hjl
                        have hkl' : k ≠ l := by simpa using hkl
                        exact htailNoFour i j k l hij' hik' hil' hjk' hjl' hkl' (by
                          simpa [refined] using hbad)
      · intro i j k hij hjk hik hboundary
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => exact (hij rfl).elim
            | succ j =>
                cases k using Fin.cases with
                | zero => exact (hik rfl).elim
                | succ k =>
                    have hjk' : j ≠ k := by simpa using hjk
                    exact hpNoBoundaryNew j k hjk'
                      (BoundaryCircumcenter.rotate hboundary)
        | succ i =>
            cases j using Fin.cases with
            | zero =>
                cases k using Fin.cases with
                | zero => exact (hjk rfl).elim
                | succ k =>
                    have hki : k ≠ i := by simpa using hik.symm
                    exact hpNoBoundaryNew k i hki
                      ((BoundaryCircumcenter.rotate hboundary).rotate)
            | succ j =>
                cases k using Fin.cases with
                | zero =>
                    have hij' : i ≠ j := by simpa using hij
                    exact hpNoBoundaryNew i j hij' hboundary
                | succ k =>
                    have hij' : i ≠ j := by simpa using hij
                    have hjk' : j ≠ k := by simpa using hjk
                    have hik' : i ≠ k := by simpa using hik
                    exact htailNoBoundary i j k hij' hjk' hik' (by
                      simpa [refined] using hboundary)

end DiskCovering.Geometry.Basic
