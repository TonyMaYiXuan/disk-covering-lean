module

public import DiskCovering.Geometry.UnitDiskVoronoi.Faces
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! Shared Voronoi-cell segments, their endpoint alternatives, and pair-face incidence. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve blend blend_distance_difference blend_linear blend_sqNorm cross dot no_bisector_tangent_to_unit_boundary orthogonal_decomposition sqDist_eq sqDist_pos sqNorm sqNorm_nonneg sqNorm_pos unitDisk_iff vadd vsmul vsub)

noncomputable section

private theorem equidistant_dot_identity {a b p : Point}
    (h : sqDist p a = sqDist p b) :
    2 * dot (vsub b a) p = sqNorm b - sqNorm a := by
  rw [sqDist_eq, sqDist_eq] at h
  dsimp [sqNorm, dot, vsub] at h ⊢
  nlinarith

/-- A direction normal to the perpendicular bisector of `a` and `b`. -/
def pairNormal (a b : Point) : Point :=
  (-(b.2-a.2), b.1-a.1)

private theorem pairNormal_orthogonal (a b : Point) :
    dot (pairNormal a b) (vsub b a) = 0 := by
  dsimp [pairNormal, dot, vsub]
  ring

private theorem pairNormal_norm (a b : Point) :
    sqNorm (pairNormal a b) = sqNorm (vsub b a) := by
  dsimp [pairNormal, sqNorm, vsub]
  ring

private theorem sqDist_point_blend (p a b : Point) (t : ℝ) :
    sqDist p (blend t a b) =
      t * sqDist p a + (1-t) * sqDist p b - t*(1-t)*sqDist a b := by
  dsimp [sqDist,blend]
  ring

/-- Properly crossing empty-circle pairs would force their four sites onto
one circle. Thus under the no-four-cocircular condition, actual Voronoi
adjacencies have a noncrossing straight-site realization. -/
theorem no_crossing_pair_voronoi_adjacencies
    {m : ℕ} (centers : Fin m → Point)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {i j k l : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {p q : Point} {a b : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hkq : VoronoiCell centers k q) (hlq : VoronoiCell centers l q)
    (hcross : blend a (centers i) (centers j) =
      blend b (centers k) (centers l)) : False := by
  have hpi : sqDist p (centers i) = sqDist p (centers j) :=
    le_antisymm (hip.2 j) (hjp.2 i)
  have hqk : sqDist q (centers k) = sqDist q (centers l) :=
    le_antisymm (hkq.2 l) (hlq.2 k)
  have hpk : sqDist p (centers i) ≤ sqDist p (centers k) := hip.2 k
  have hpl : sqDist p (centers i) ≤ sqDist p (centers l) := hip.2 l
  have hqi : sqDist q (centers k) ≤ sqDist q (centers i) := hkq.2 i
  have hqj : sqDist q (centers k) ≤ sqDist q (centers j) := hkq.2 j
  let A := a*(1-a)*sqDist (centers i) (centers j)
  let B := b*(1-b)*sqDist (centers k) (centers l)
  have hpij : sqDist p (blend a (centers i) (centers j)) =
      sqDist p (centers i) - A := by
    rw [sqDist_point_blend, hpi]
    dsimp [A]
    ring
  have hpkl : sqDist p (blend b (centers k) (centers l)) =
      b*sqDist p (centers k)+(1-b)*sqDist p (centers l)-B := by
    rw [sqDist_point_blend]
  have hqkl : sqDist q (blend b (centers k) (centers l)) =
      sqDist q (centers k) - B := by
    rw [sqDist_point_blend, hqk]
    dsimp [B]
    ring
  have hqij : sqDist q (blend a (centers i) (centers j)) =
      a*sqDist q (centers i)+(1-a)*sqDist q (centers j)-A := by
    rw [sqDist_point_blend]
  have hb0 : 0 ≤ b := le_of_lt hb
  have hb1' : 0 ≤ 1-b := sub_nonneg.mpr hb1.le
  have ha0 : 0 ≤ a := le_of_lt ha
  have ha1' : 0 ≤ 1-a := sub_nonneg.mpr ha1.le
  have hpWeighted : sqDist p (centers i) ≤
      b*sqDist p (centers k)+(1-b)*sqDist p (centers l) := by
    have h1 := mul_le_mul_of_nonneg_left hpk hb0
    have h2 := mul_le_mul_of_nonneg_left hpl hb1'
    nlinarith
  have hqWeighted : sqDist q (centers k) ≤
      a*sqDist q (centers i)+(1-a)*sqDist q (centers j) := by
    have h1 := mul_le_mul_of_nonneg_left hqi ha0
    have h2 := mul_le_mul_of_nonneg_left hqj ha1'
    nlinarith
  have hpSame : sqDist p (centers i)-A =
      b*sqDist p (centers k)+(1-b)*sqDist p (centers l)-B := by
    calc
      sqDist p (centers i)-A = sqDist p (blend a (centers i) (centers j)) := hpij.symm
      _ = sqDist p (blend b (centers k) (centers l)) := by rw [hcross]
      _ = b*sqDist p (centers k)+(1-b)*sqDist p (centers l)-B := hpkl
  have hqSame : sqDist q (centers k)-B =
      a*sqDist q (centers i)+(1-a)*sqDist q (centers j)-A := by
    calc
      sqDist q (centers k)-B = sqDist q (blend b (centers k) (centers l)) := hqkl.symm
      _ = sqDist q (blend a (centers i) (centers j)) := by rw [hcross.symm]
      _ = a*sqDist q (centers i)+(1-a)*sqDist q (centers j)-A := hqij
  have hAB : A = B := by
    apply le_antisymm
    · dsimp [A,B] at *
      nlinarith [hpSame,hpWeighted]
    · dsimp [A,B] at *
      nlinarith [hqSame,hqWeighted]
  have hpWeightedEq : b*sqDist p (centers k)+(1-b)*sqDist p (centers l) =
      sqDist p (centers i) := by
    rw [hAB] at hpSame
    linarith
  have hpkEq : sqDist p (centers i) = sqDist p (centers k) := by
    by_contra hne
    have hlt : sqDist p (centers i) < sqDist p (centers k) :=
      lt_of_le_of_ne hpk hne
    have h1 := mul_lt_mul_of_pos_left hlt hb
    have h2 := mul_le_mul_of_nonneg_left hpl hb1'
    nlinarith [hpWeightedEq]
  have hplEq : sqDist p (centers i) = sqDist p (centers l) := by
    by_contra hne
    have hlt : sqDist p (centers i) < sqDist p (centers l) :=
      lt_of_le_of_ne hpl hne
    have h1 := mul_le_mul_of_nonneg_left hpk (le_of_lt hb)
    have h2 := mul_lt_mul_of_pos_left hlt (sub_pos.mpr hb1)
    nlinarith [hpWeightedEq]
  apply hnoFour i j k l hij hik hil hjk hjl hkl
  exact ⟨p,hpi,hpkEq,hplEq⟩

private def pairBisectorPath (a b p : Point) (t : ℝ) : Point :=
  vadd (vsmul t (pairNormal a b)) p

private theorem pairBisectorPath_continuous (a b p : Point) :
    Continuous (pairBisectorPath a b p) := by
  fun_prop [pairBisectorPath, vadd, vsmul, pairNormal]

private def pairStrictInteriorDomain {m : ℕ} (centers : Fin m → Point)
    (i j : Fin m) : Set Point :=
  {p | sqNorm p < 1 ∧ ∀ k, k = i ∨ k = j ∨
    sqDist p (centers i) < sqDist p (centers k)}

private def pairStrictNearestDomain {m : ℕ} (centers : Fin m → Point)
    (i j : Fin m) : Set Point :=
  {p | ∀ k, k = i ∨ k = j ∨ sqDist p (centers i) < sqDist p (centers k)}

private theorem pairStrictNearestDomain_isOpen {m : ℕ}
    (centers : Fin m → Point) (i j : Fin m) :
    IsOpen (pairStrictNearestDomain centers i j) := by
  have hdist (k : Fin m) : Continuous (fun p : Point => sqDist p (centers k)) := by
    fun_prop [sqDist]
  have howner (k : Fin m) :
      IsOpen {p : Point | k=i ∨ k=j ∨
        sqDist p (centers i)<sqDist p (centers k)} := by
    by_cases hki : k=i
    · simp [hki]
    · by_cases hkj : k=j
      · simp [hkj]
      · simpa [hki,hkj] using isOpen_lt (hdist i) (hdist k)
  have hrepr : pairStrictNearestDomain centers i j =
      ⋂ k : Fin m, {p : Point | k=i ∨ k=j ∨
        sqDist p (centers i)<sqDist p (centers k)} := by
    ext p
    simp [pairStrictNearestDomain]
  rw [hrepr]
  exact isOpen_iInter_of_finite howner

private theorem pairStrictInteriorDomain_isOpen {m : ℕ}
    (centers : Fin m → Point) (i j : Fin m) :
    IsOpen (pairStrictInteriorDomain centers i j) := by
  have hnorm : Continuous (fun p : Point => sqNorm p) := by fun_prop [sqNorm]
  have hdist (k : Fin m) : Continuous (fun p : Point => sqDist p (centers k)) := by
    fun_prop [sqDist]
  have hdisk : IsOpen {p : Point | sqNorm p < 1} :=
    isOpen_lt hnorm continuous_const
  have howner (k : Fin m) :
      IsOpen {p : Point | k = i ∨ k = j ∨
        sqDist p (centers i) < sqDist p (centers k)} := by
    by_cases hki : k = i
    · simp [hki]
    · by_cases hkj : k = j
      · simp [hkj]
      · simpa [hki, hkj] using isOpen_lt (hdist i) (hdist k)
  have howners : IsOpen (⋂ k : Fin m,
      {p : Point | k = i ∨ k = j ∨
        sqDist p (centers i) < sqDist p (centers k)}) :=
    isOpen_iInter_of_finite howner
  have hrepr : pairStrictInteriorDomain centers i j =
      {p : Point | sqNorm p < 1} ∩
        ⋂ k : Fin m, {p : Point | k = i ∨ k = j ∨
          sqDist p (centers i) < sqDist p (centers k)} := by
    ext p
    simp [pairStrictInteriorDomain]
  rw [hrepr]
  exact hdisk.inter howners

private theorem pairBisectorPath_equidistant {a b p : Point}
    (hp : sqDist p a = sqDist p b) (t : ℝ) :
    sqDist (pairBisectorPath a b p t) a =
      sqDist (pairBisectorPath a b p t) b := by
  have hformula :
      sqDist (pairBisectorPath a b p t) a -
          sqDist (pairBisectorPath a b p t) b =
        sqDist p a - sqDist p b +
          2*t*dot (pairNormal a b) (vsub b a) := by
    dsimp [pairBisectorPath, pairNormal, vadd, vsmul,
      sqDist, dot, vsub]
    ring
  rw [hp, pairNormal_orthogonal] at hformula
  have hzero : sqDist (pairBisectorPath a b p t) a -
      sqDist (pairBisectorPath a b p t) b = 0 := by simpa using hformula
  exact sub_eq_zero.mp hzero

private theorem pairBisectorPath_sqNorm {a b p : Point} (t : ℝ) :
    sqNorm (pairBisectorPath a b p t) =
      sqNorm p + 2*t*dot p (pairNormal a b) +
        t^2*sqNorm (pairNormal a b) := by
  dsimp [pairBisectorPath,vadd,vsmul,sqNorm,dot,pairNormal]
  ring

/-- A boundary tie of exactly two Voronoi cells always extends a short way
along their shared bisector into the disk. Transversality and strict distance
margins exclude a point-only shared cell at the outer boundary. -/
theorem boundary_pair_tie_has_interior_shared_point {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpunit : sqNorm p=1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k=i ∨ k=j) :
    ∃ q, sqNorm q<1 ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
      ∀ k, VoronoiCell centers k q → k=i ∨ k=j := by
  have hdistEq : sqDist p (centers i)=sqDist p (centers j) :=
    le_antisymm (hip.2 j) (hjp.2 i)
  let n := pairNormal (centers i) (centers j)
  let d := dot p n
  have hcrossDot : cross (vsub (centers j) (centers i)) p = d := by
    dsimp [d,n,pairNormal,cross,vsub,dot]
    ring
  have hdot : d≠0 := by
    intro hz
    exact no_bisector_tangent_to_unit_boundary (hcenters i) (hcenters j)
      (hinj.ne hij) hpunit (by rw [hcrossDot,hz]) hdistEq
  let path := pairBisectorPath (centers i) (centers j) p
  have hpath : Continuous path := pairBisectorPath_continuous _ _ _
  have hstrictP : p ∈ pairStrictNearestDomain centers i j := by
    intro k
    by_cases hki : k=i
    · exact Or.inl hki
    · by_cases hkj : k=j
      · exact Or.inr (Or.inl hkj)
      · have hknot : ¬ VoronoiCell centers k p := by
          intro hk
          rcases howners k hk with h | h
          · exact hki h
          · exact hkj h
        have hle : sqDist p (centers i)≤sqDist p (centers k) := hip.2 k
        have hlt : sqDist p (centers i)<sqDist p (centers k) := by
          by_contra hn
          have hge : sqDist p (centers k)≤sqDist p (centers i):=le_of_not_gt hn
          have heq : sqDist p (centers i)=sqDist p (centers k):=le_antisymm hle hge
          apply hknot
          refine ⟨(unitDisk_iff p).2 hpunit.le,?_⟩
          intro l
          calc
            sqDist p (centers k)=sqDist p (centers i) := heq.symm
            _≤sqDist p (centers l) := hip.2 l
        exact Or.inr (Or.inr hlt)
  have hpreopen : IsOpen (path ⁻¹' pairStrictNearestDomain centers i j) :=
    (pairStrictNearestDomain_isOpen centers i j).preimage hpath
  have hpathzero : path 0=p := by simp [path,pairBisectorPath,vadd,vsmul]
  have hzero : (0:ℝ) ∈ path ⁻¹' pairStrictNearestDomain centers i j := by
    simpa [hpathzero] using hstrictP
  obtain ⟨ε,hε,hball⟩ := (Metric.isOpen_iff.mp hpreopen) 0 hzero
  let δ := min (ε/2) (|d|/(sqNorm n+1))
  have hden : 0<sqNorm n+1 := by nlinarith [sqNorm_nonneg n]
  have hδ : 0<δ := by
    dsimp [δ]
    exact lt_min (by linarith) (div_pos (abs_pos.mpr hdot) hden)
  have hδε : δ<ε := by
    dsimp [δ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδsmall : δ*sqNorm n≤|d| := by
    have hmin : δ≤|d|/(sqNorm n+1) := by
      dsimp [δ]
      exact min_le_right _ _
    have hratio : sqNorm n/(sqNorm n+1)≤1 := by
      apply (div_le_iff₀ hden).2
      nlinarith [sqNorm_nonneg n]
    calc
      δ*sqNorm n≤(|d|/(sqNorm n+1))*sqNorm n :=
        mul_le_mul_of_nonneg_right hmin (sqNorm_nonneg n)
      _ = |d| * (sqNorm n/(sqNorm n+1)) := by ring
      _ ≤ |d| * 1 := mul_le_mul_of_nonneg_left hratio (abs_nonneg d)
      _ = |d| := by ring
  let t := if 0<d then -δ else δ
  have htd : t*d=-δ*|d| := by
    by_cases hdpos : 0<d
    · simp [t,hdpos,abs_of_pos hdpos]
    · have hdneg : d<0 := by
        rcases lt_trichotomy d 0 with hd | hd | hd
        · exact hd
        · exact (hdot hd).elim
        · exact (hdpos hd).elim
      simp [t,hdpos,abs_of_neg hdneg]
  have ht2 : t^2=δ^2 := by by_cases hdpos : 0<d <;> simp [t,hdpos]
  have hdecrease : 2*t*d+t^2*sqNorm n<0 := by
    have hmul : 2*t*d=2*(t*d) := by ring
    rw [hmul,htd,ht2]
    have hsmall := mul_le_mul_of_nonneg_left hδsmall hδ.le
    have hpositive : 0<δ*|d| := mul_pos hδ (abs_pos.mpr hdot)
    nlinarith
  let q := path t
  have hqInside : sqNorm q<1 := by
    change sqNorm (pairBisectorPath (centers i) (centers j) p t)<1
    rw [pairBisectorPath_sqNorm, hpunit]
    have hdotEq : dot p (pairNormal (centers i) (centers j))=d := by
      dsimp [d,n,pairNormal,dot,vsub]
    rw [hdotEq]
    exact (by linarith [hdecrease] :
      1+2*t*d+t^2*sqNorm n<1)
  have htball : t∈Metric.ball (0:ℝ) ε := by
    have htabs : |t|=δ := by
      by_cases hdpos : 0<d
      · simp [t,hdpos,abs_of_pos hδ]
      · simp [t,hdpos,abs_of_nonneg hδ.le]
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,htabs]
    exact hδε
  have hqStrict : q∈pairStrictNearestDomain centers i j := by
    dsimp [q,path]
    exact hball htball
  have hpair : sqDist q (centers i)=sqDist q (centers j) := by
    dsimp [q,path]
    exact pairBisectorPath_equidistant hdistEq t
  have hqUnit : inUnitDisk q := (unitDisk_iff q).2 hqInside.le
  have hqi : VoronoiCell centers i q := by
    refine ⟨hqUnit,?_⟩
    intro k
    rcases hqStrict k with hki | hkj | hlt
    · subst k
      exact le_rfl
    · subst k
      exact le_of_eq hpair
    · exact le_of_lt hlt
  have hqj : VoronoiCell centers j q := by
    refine ⟨hqUnit,?_⟩
    intro k
    rcases hqStrict k with hki | hkj | hlt
    · subst k
      exact le_of_eq hpair.symm
    · subst k
      exact le_rfl
    · exact le_of_lt (by simpa [hpair.symm] using hlt)
  have hqOwners : ∀ k, VoronoiCell centers k q → k=i ∨ k=j := by
    intro k hk
    by_cases hki : k=i
    · exact Or.inl hki
    by_cases hkj : k=j
    · exact Or.inr hkj
    have hlt : sqDist q (centers i)<sqDist q (centers k) := by
      rcases hqStrict k with h | h | h
      · exact (hki h).elim
      · exact (hkj h).elim
      · exact h
    exact False.elim (not_lt_of_ge (hk.2 i) hlt)
  exact ⟨q,hqInside,hqi,hqj,hqOwners⟩

def sharedPairCellSet {m : ℕ} (centers : Fin m → Point)
    (i j : Fin m) : Set Point :=
  {p | VoronoiCell centers i p ∧ VoronoiCell centers j p}

private theorem continuous_sqDist (c : Point) :
    Continuous (fun p : Point => sqDist p c) := by
  fun_prop [sqDist]

private theorem voronoiCell_set_closed {m : ℕ}
    (centers : Fin m → Point) (i : Fin m) :
    IsClosed {p : Point | VoronoiCell centers i p} := by
  have hdisk : IsClosed {p : Point | inUnitDisk p} :=
    isClosed_le (continuous_sqDist (0,0)) continuous_const
  have hcompare (k : Fin m) :
      IsClosed {p : Point | sqDist p (centers i) ≤ sqDist p (centers k)} :=
    isClosed_le (continuous_sqDist (centers i)) (continuous_sqDist (centers k))
  have hrepr : {p : Point | VoronoiCell centers i p} =
      {p : Point | inUnitDisk p} ∩
        ⋂ k : Fin m, {p : Point | sqDist p (centers i) ≤ sqDist p (centers k)} := by
    ext p
    simp [VoronoiCell]
  rw [hrepr]
  exact hdisk.inter (isClosed_iInter hcompare)

private theorem sharedPairCellSet_isClosed {m : ℕ}
    (centers : Fin m → Point) (i j : Fin m) :
    IsClosed (sharedPairCellSet centers i j) := by
  exact (voronoiCell_set_closed centers i).inter (voronoiCell_set_closed centers j)

theorem sharedPairCellSet_isCompact {m : ℕ}
    (centers : Fin m → Point) (i j : Fin m) :
    IsCompact (sharedPairCellSet centers i j) := by
  have hbox : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hsubset : sharedPairCellSet centers i j ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 := by
    intro p hp
    change p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1
    have hnorm : sqNorm p ≤ 1 := (unitDisk_iff p).mp hp.1.1
    have hx : p.1^2 ≤ 1 := by
      dsimp [sqNorm] at hnorm
      nlinarith [sq_nonneg p.2]
    have hy : p.2^2 ≤ 1 := by
      dsimp [sqNorm] at hnorm
      nlinarith [sq_nonneg p.1]
    exact ⟨⟨by nlinarith,by nlinarith⟩,⟨by nlinarith,by nlinarith⟩⟩
  exact hbox.of_isClosed_subset (sharedPairCellSet_isClosed centers i j) hsubset

/-- The common Voronoi cell of a fixed site pair is compact, so its
perpendicular-bisector projection has both a minimum and a maximum. -/
theorem shared_pair_cell_projection_extrema
    {m : ℕ} (centers : Fin m → Point) {i j : Fin m}
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ pmin pmax, VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
        dot (pairNormal (centers i) (centers j)) pmin ≤
          dot (pairNormal (centers i) (centers j)) q ∧
        dot (pairNormal (centers i) (centers j)) q ≤
          dot (pairNormal (centers i) (centers j)) pmax := by
  let s := sharedPairCellSet centers i j
  have hsne : s.Nonempty := by
    obtain ⟨p,hip,hjp⟩ := hne
    exact ⟨p,hip,hjp⟩
  have hscompact : IsCompact s := sharedPairCellSet_isCompact centers i j
  have hproj : Continuous (fun p : Point =>
      dot (pairNormal (centers i) (centers j)) p) := by
    fun_prop [dot]
  obtain ⟨pmin,hpmin,hmin⟩ := hscompact.exists_isMinOn hsne hproj.continuousOn
  obtain ⟨pmax,hpmax,hmax⟩ := hscompact.exists_isMaxOn hsne hproj.continuousOn
  have hpmin' : VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin := by
    simpa [s,sharedPairCellSet] using hpmin
  have hpmax' : VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax := by
    simpa [s,sharedPairCellSet] using hpmax
  have hmin' := isMinOn_iff.mp hmin
  have hmax' := isMaxOn_iff.mp hmax
  refine ⟨pmin,pmax,hpmin'.1,hpmin'.2,hpmax'.1,hpmax'.2,?_⟩
  intro q hqi hqj
  have hq : q ∈ s := ⟨hqi,hqj⟩
  exact ⟨hmin' q hq,hmax' q hq⟩

/-- A two-owner point strictly inside the covering disk can be moved a small
positive distance along the pair bisector while preserving both owners and
the strict nearest-site margins. -/
theorem shared_pair_two_owner_interior_point_extends_with_projection
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpInterior : sqNorm p < 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k = i ∨ k = j) :
    ∃ q, q ≠ p ∧
      dot (pairNormal (centers i) (centers j)) p <
        dot (pairNormal (centers i) (centers j)) q ∧
      VoronoiCell centers i q ∧ VoronoiCell centers j q := by
  have hstrictDomain : p ∈ pairStrictInteriorDomain centers i j := by
    refine ⟨hpInterior, ?_⟩
    intro k
    by_cases hki : k = i
    · exact Or.inl hki
    by_cases hkj : k = j
    · exact Or.inr (Or.inl hkj)
    have hknot : ¬ VoronoiCell centers k p := by
      intro hk
      rcases howners k hk with h | h
      · exact hki h
      · exact hkj h
    have hle : sqDist p (centers i) ≤ sqDist p (centers k) := hip.2 k
    have hlt : sqDist p (centers i) < sqDist p (centers k) := by
      by_contra hnot
      have hge : sqDist p (centers k) ≤ sqDist p (centers i) := le_of_not_gt hnot
      have heq : sqDist p (centers i) = sqDist p (centers k) := le_antisymm hle hge
      apply hknot
      refine ⟨hip.1, ?_⟩
      intro l
      calc
        sqDist p (centers k) = sqDist p (centers i) := heq.symm
        _ ≤ sqDist p (centers l) := hip.2 l
    exact Or.inr (Or.inr hlt)
  let path := pairBisectorPath (centers i) (centers j) p
  have hpath : Continuous path := pairBisectorPath_continuous _ _ _
  have hpreopen : IsOpen (path ⁻¹' pairStrictInteriorDomain centers i j) :=
    (pairStrictInteriorDomain_isOpen centers i j).preimage hpath
  have hzero : (0 : ℝ) ∈ path ⁻¹' pairStrictInteriorDomain centers i j := by
    have hpathzero : path 0 = p := by simp [path, pairBisectorPath, vadd, vsmul]
    simpa [hpathzero] using hstrictDomain
  obtain ⟨ε,hε,hball⟩ := (Metric.isOpen_iff.mp hpreopen) 0 hzero
  let t := ε/2
  have ht : 0 < t := by dsimp [t]; linarith
  have htball : dist t 0 < ε := by
    dsimp [t]
    rw [Real.dist_eq]
    rw [abs_of_nonneg (by positivity)]
    linarith
  have htmem : t ∈ Metric.ball (0 : ℝ) ε := by
    change dist t 0 < ε
    exact htball
  have hpathStrict := hball htmem
  let q := path t
  have hqStrict : q ∈ pairStrictInteriorDomain centers i j := hpathStrict
  have hpEq : sqDist p (centers i) = sqDist p (centers j) :=
    le_antisymm (hip.2 j) (hjp.2 i)
  have hqEq : sqDist q (centers i) = sqDist q (centers j) := by
    simpa [q,path] using pairBisectorPath_equidistant hpEq t
  have hqDisk : inUnitDisk q := (unitDisk_iff q).2 hqStrict.1.le
  have hqi : VoronoiCell centers i q := by
    refine ⟨hqDisk,?_⟩
    intro k
    by_cases hki : k = i
    · simp [hki]
    by_cases hkj : k = j
    · rw [hkj]
      exact le_of_eq hqEq
    rcases hqStrict.2 k with hki' | hkj' | hlt
    · exact (hki hki').elim
    · exact (hkj hkj').elim
    · exact le_of_lt hlt
  have hqj : VoronoiCell centers j q := by
    refine ⟨hqDisk,?_⟩
    intro k
    by_cases hkj : k = j
    · simp [hkj]
    by_cases hki : k = i
    · rw [hki]
      exact le_of_eq hqEq.symm
    rcases hqStrict.2 k with hki' | hkj' | hlt
    · exact (hki hki').elim
    · exact (hkj hkj').elim
    · calc
        sqDist q (centers j) = sqDist q (centers i) := hqEq.symm
        _ ≤ sqDist q (centers k) := le_of_lt hlt
  have hcenterNe : centers i ≠ centers j := by
    intro heq
    exact hij (hcenters heq)
  have hvne : vsub (centers j) (centers i) ≠ (0,0) := by
    intro hv
    apply hcenterNe
    apply Prod.ext
    · have h := congrArg Prod.fst hv
      dsimp [vsub] at h
      linarith
    · have h := congrArg Prod.snd hv
      dsimp [vsub] at h
      linarith
  have hnpos : 0 < sqNorm (pairNormal (centers i) (centers j)) := by
    rw [pairNormal_norm]
    exact sqNorm_pos _ hvne
  have hprojection :
      dot (pairNormal (centers i) (centers j)) p <
        dot (pairNormal (centers i) (centers j)) q := by
    have hformula :
        dot (pairNormal (centers i) (centers j)) q =
          dot (pairNormal (centers i) (centers j)) p +
            t * sqNorm (pairNormal (centers i) (centers j)) := by
      dsimp [q,path,pairBisectorPath,vadd,vsmul,dot,sqNorm]
      ring
    rw [hformula]
    exact lt_add_of_pos_right _ (mul_pos ht hnpos)
  have hqp : q ≠ p := by
    intro heq
    have hfirst : t * (pairNormal (centers i) (centers j)).1 = 0 := by
      have h := congrArg Prod.fst heq
      dsimp [q,path,pairBisectorPath,vadd,vsmul] at h
      linarith
    have hsecond : t * (pairNormal (centers i) (centers j)).2 = 0 := by
      have h := congrArg Prod.snd heq
      dsimp [q,path,pairBisectorPath,vadd,vsmul] at h
      linarith
    have htne : t ≠ 0 := ne_of_gt ht
    have hn1 : (pairNormal (centers i) (centers j)).1 = 0 :=
      (mul_eq_zero.mp hfirst).resolve_left htne
    have hn2 : (pairNormal (centers i) (centers j)).2 = 0 :=
      (mul_eq_zero.mp hsecond).resolve_left htne
    have hzeroNorm : sqNorm (pairNormal (centers i) (centers j)) = 0 := by
      simp [sqNorm,hn1,hn2]
    linarith
  exact ⟨q,hqp,hprojection,hqi,hqj⟩

theorem shared_pair_two_owner_interior_point_extends
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpInterior : sqNorm p < 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k = i ∨ k = j) :
    ∃ q, q ≠ p ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q := by
  obtain ⟨q,hqp,_,hqi,hqj⟩ := shared_pair_two_owner_interior_point_extends_with_projection
    centers hcenters hij hpInterior hip hjp howners
  exact ⟨q,hqp,hqi,hqj⟩

private theorem pair_tied_points_same_v_projection
    {m : ℕ} {centers : Fin m → Point} {i j : Fin m} {p q : Point}
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q) :
    dot (vsub (centers j) (centers i)) p =
      dot (vsub (centers j) (centers i)) q := by
  have hp : sqDist p (centers i) = sqDist p (centers j) :=
    le_antisymm (hip.2 j) (hjp.2 i)
  have hq : sqDist q (centers i) = sqDist q (centers j) :=
    le_antisymm (hiq.2 j) (hjq.2 i)
  have hp' := equidistant_dot_identity hp
  have hq' := equidistant_dot_identity hq
  dsimp [dot, vsub] at hp' hq' ⊢
  nlinarith

/-- On the perpendicular bisector of two distinct centers, the coordinate
along its normal is injective. -/
theorem pair_tie_normal_projection_injective
    {m : ℕ} {centers : Fin m → Point} {i j : Fin m}
    (hij : i ≠ j) (hcenters : Function.Injective centers)
    {p q : Point}
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    (hprojection : dot (pairNormal (centers i) (centers j)) p =
      dot (pairNormal (centers i) (centers j)) q) :
    p = q := by
  let v := vsub (centers j) (centers i)
  let n := pairNormal (centers i) (centers j)
  have hvne : v ≠ (0,0) := by
    intro hv
    apply hij
    apply hcenters
    apply Prod.ext
    · have h := congrArg Prod.fst hv
      dsimp [v, vsub] at h
      linarith
    · have h := congrArg Prod.snd hv
      dsimp [v, vsub] at h
      linarith
  have hvpos : 0 < sqNorm v := sqNorm_pos v hvne
  have hnpos : 0 < sqNorm n := by
    change 0 < sqNorm (pairNormal (centers i) (centers j))
    rw [pairNormal_norm]
    simpa [v] using hvpos
  have hnv : dot n v = 0 := by
    rw [show n = pairNormal (centers i) (centers j) by rfl,
      show v = vsub (centers j) (centers i) by rfl]
    exact pairNormal_orthogonal _ _
  have hvproj : dot v p = dot v q := by
    exact pair_tied_points_same_v_projection hip hjp hiq hjq
  let x := vsub q p
  have hxv : dot v x = 0 := by
    dsimp [x, v, dot, vsub] at *
    nlinarith
  have hxn : dot n x = 0 := by
    dsimp [x, n, dot, vsub, pairNormal] at *
    nlinarith
  have hdecomp := orthogonal_decomposition n v x hnv hnpos hvpos
  rw [hxn, hxv] at hdecomp
  have hxzero : x = (0,0) := by
    simpa [vsmul, vadd] using hdecomp
  apply Prod.ext
  · have h := congrArg Prod.fst hxzero
    dsimp [x, vsub] at h
    linarith
  · have h := congrArg Prod.snd hxzero
    dsimp [x, vsub] at h
    linarith

/-- If a point on the same pair bisector has the interpolated normal
coordinate, it is exactly the corresponding convex blend. -/
theorem pair_tie_is_blend_of_normal_projection
    {m : ℕ} {centers : Fin m → Point} {i j : Fin m} {p q r : Point}
    (hij : i ≠ j) (hcenters : Function.Injective centers)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    (hir : VoronoiCell centers i r) (hjr : VoronoiCell centers j r)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hprojection : dot (pairNormal (centers i) (centers j)) r =
      a * dot (pairNormal (centers i) (centers j)) p +
        (1-a) * dot (pairNormal (centers i) (centers j)) q) :
    r = blend a p q := by
  have hpq := pair_voronoi_blend p q hij hip hjp hiq hjq ha ha1
  have hblendProjection :
      dot (pairNormal (centers i) (centers j)) (blend a p q) =
        dot (pairNormal (centers i) (centers j)) r := by
    rw [blend_linear]
    linarith
  exact (pair_tie_normal_projection_injective hij hcenters
    hpq.1 hpq.2.1 hir hjr hblendProjection).symm

/-- A third site tied at a strict interior point of a shared Voronoi edge is
tied at both endpoints. The distance difference from either endpoint is an
affine function along the edge, nonpositive at both ends and zero inside. -/
private theorem pair_tie_at_interior_blend_propagates
    {m : ℕ} {centers : Fin m → Point} {i k : Fin m} {p q r : Point}
    (hip : VoronoiCell centers i p) (hiq : VoronoiCell centers i q)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hmid : r = blend a p q) (hkr : VoronoiCell centers k r) :
    VoronoiCell centers k p ∧ VoronoiCell centers k q := by
  have hiMid : VoronoiCell centers i r := by
    rw [hmid]
    exact cell_blend ha.le ha1.le hip hiq
  have hmidEq : sqDist r (centers i) = sqDist r (centers k) :=
    le_antisymm (hiMid.2 k) (hkr.2 i)
  have hdp : sqDist p (centers i) - sqDist p (centers k) ≤ 0 := by
    linarith [hip.2 k]
  have hdq : sqDist q (centers i) - sqDist q (centers k) ≤ 0 := by
    linarith [hiq.2 k]
  have hlinear := blend_distance_difference a p q (centers i) (centers k)
  rw [hmid] at hmidEq
  have hsum : a * (sqDist p (centers i) - sqDist p (centers k)) +
      (1-a) * (sqDist q (centers i) - sqDist q (centers k)) = 0 := by
    linarith [hmidEq, hlinear]
  have hdpTerm : a * (sqDist p (centers i) - sqDist p (centers k)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha.le hdp
  have hdqTerm : (1-a) * (sqDist q (centers i) - sqDist q (centers k)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hdq
  have hpeq : sqDist p (centers i) = sqDist p (centers k) := by
    by_contra hne
    have hneg : sqDist p (centers i) - sqDist p (centers k) < 0 :=
      lt_of_le_of_ne hdp (sub_ne_zero.mpr hne)
    have hnegTerm : a * (sqDist p (centers i) - sqDist p (centers k)) < 0 :=
      mul_neg_of_pos_of_neg ha hneg
    linarith [hnegTerm, hdqTerm, hsum]
  have hqeq : sqDist q (centers i) = sqDist q (centers k) := by
    by_contra hne
    have hneg : sqDist q (centers i) - sqDist q (centers k) < 0 :=
      lt_of_le_of_ne hdq (sub_ne_zero.mpr hne)
    have hnegTerm : (1-a) * (sqDist q (centers i) - sqDist q (centers k)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hneg
    linarith [hdpTerm, hnegTerm, hsum]
  refine ⟨⟨hip.1, ?_⟩, ⟨hiq.1, ?_⟩⟩
  · intro l
    calc
      sqDist p (centers k) = sqDist p (centers i) := hpeq.symm
      _ ≤ sqDist p (centers l) := hip.2 l
  · intro l
    calc
      sqDist q (centers k) = sqDist q (centers i) := hqeq.symm
      _ ≤ sqDist q (centers l) := hiq.2 l

theorem strict_between_real_convex {lo mid hi : ℝ}
    (hlo : lo < mid) (hhi : mid < hi) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ mid = a*lo+(1-a)*hi := by
  let a := (hi-mid)/(hi-lo)
  have hden : 0 < hi-lo := by linarith
  have hnum : 0 < hi-mid := by linarith
  have ha : 0 < a := by
    dsimp [a]
    exact div_pos hnum hden
  have ha1 : a < 1 := by
    dsimp [a]
    exact (div_lt_one hden).2 (by linarith)
  refine ⟨a, ha, ha1, ?_⟩
  dsimp [a]
  field_simp [ne_of_gt hden]
  ring

private theorem between_real_convex {left middle right : ℝ}
    (hbetween : (left < middle ∧ middle < right) ∨
      (right < middle ∧ middle < left)) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ middle = a*left+(1-a)*right := by
  rcases hbetween with ⟨hleft, hright⟩ | ⟨hright, hleft⟩
  · exact strict_between_real_convex hleft hright
  · obtain ⟨a, ha, ha1, hmid⟩ := strict_between_real_convex hright hleft
    refine ⟨1-a, by linarith, by linarith, ?_⟩
    rw [hmid]
    ring

private theorem pairNormal_swap (a b : Point) :
    pairNormal b a = -pairNormal a b := by
  apply Prod.ext <;> dsimp [pairNormal,vsub] <;> ring

/-- Every strictly interior two-owner point lies in the relative interior of
a nontrivial segment of the shared Voronoi edge. The two directions use the
same pair bisector, and the finite strict-nearest margins provide both ends. -/
theorem shared_pair_two_owner_interior_point_is_segment_interior
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpInterior : sqNorm p < 1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k = i ∨ k = j) :
    ∃ qMinus qPlus a,
      qMinus ≠ p ∧ qPlus ≠ p ∧ qMinus ≠ qPlus ∧
      dot (pairNormal (centers i) (centers j)) qMinus <
        dot (pairNormal (centers i) (centers j)) p ∧
      dot (pairNormal (centers i) (centers j)) p <
        dot (pairNormal (centers i) (centers j)) qPlus ∧
      VoronoiCell centers i qMinus ∧ VoronoiCell centers j qMinus ∧
      VoronoiCell centers i qPlus ∧ VoronoiCell centers j qPlus ∧
      0 < a ∧ a < 1 ∧ p = blend a qMinus qPlus := by
  obtain ⟨qPlus,hplusNot,hprojPlus,hplusI,hplusJ⟩ :=
    shared_pair_two_owner_interior_point_extends_with_projection
      centers hcenters hij hpInterior hip hjp howners
  have hownersSwap : ∀ k, VoronoiCell centers k p → k = j ∨ k = i := by
    intro k hk
    rcases howners k hk with hki | hkj
    · exact Or.inr hki
    · exact Or.inl hkj
  obtain ⟨qMinus,hminusNot,hprojMinus,hminusJ,hminusI⟩ :=
    shared_pair_two_owner_interior_point_extends_with_projection
      centers hcenters (Ne.symm hij) hpInterior hjp hip hownersSwap
  let n := pairNormal (centers i) (centers j)
  have hswap : pairNormal (centers j) (centers i) = -n := by
    simpa [n] using pairNormal_swap (centers i) (centers j)
  have hneg : dot (-n) p < dot (-n) qMinus := by
    simpa [hswap] using hprojMinus
  have hprojMinus' : dot n qMinus < dot n p := by
    dsimp [dot] at hneg ⊢
    nlinarith
  obtain ⟨a,ha,ha1,hprojection⟩ := between_real_convex
    (left:=dot n qMinus) (middle:=dot n p) (right:=dot n qPlus)
    (Or.inl ⟨hprojMinus', by simpa [n] using hprojPlus⟩)
  have hblend := pair_tie_is_blend_of_normal_projection hij hcenters
    hminusI hminusJ hplusI hplusJ hip hjp ha.le ha1.le (by simpa [n] using hprojection)
  have hneq : qMinus ≠ qPlus := by
    intro heq
    have hpEq : p = qPlus := by
      rw [heq] at hblend
      have hblendEq : blend a qPlus qPlus = qPlus := by
        apply Prod.ext <;> dsimp [blend] <;> ring
      rw [hblendEq] at hblend
      exact hblend
    exact hplusNot hpEq.symm
  exact ⟨qMinus,qPlus,a,hminusNot,hplusNot,hneq,hprojMinus',hprojPlus,
    hminusI,hminusJ,hplusI,hplusJ,ha,ha1,hblend⟩

/-- Every exactly two-owner boundary tie lies on a nontrivial shared Voronoi
edge: it extends to a strict two-owner point in the disk, and that point is
interior to a shared-cell segment. -/
theorem boundary_pair_tie_lies_on_nontrivial_shared_edge {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpunit : sqNorm p=1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k=i ∨ k=j) :
    ∃ q, sqNorm q<1 ∧ VoronoiCell centers i q ∧ VoronoiCell centers j q ∧
      ∃ qMinus qPlus a,
        qMinus≠q ∧ qPlus≠q ∧ qMinus≠qPlus ∧
        dot (pairNormal (centers i) (centers j)) qMinus <
          dot (pairNormal (centers i) (centers j)) q ∧
        dot (pairNormal (centers i) (centers j)) q <
          dot (pairNormal (centers i) (centers j)) qPlus ∧
        VoronoiCell centers i qMinus ∧ VoronoiCell centers j qMinus ∧
        VoronoiCell centers i qPlus ∧ VoronoiCell centers j qPlus ∧
        0<a ∧ a<1 ∧ q=blend a qMinus qPlus := by
  obtain ⟨q,hqInside,hqi,hqj,hqOwners⟩ :=
    boundary_pair_tie_has_interior_shared_point centers hinj hcenters
      hij hpunit hip hjp howners
  obtain ⟨qMinus,qPlus,a,hminus,hplus,hneq,hprojMinus,hprojPlus,
      hminusI,hminusJ,hplusI,hplusJ,ha,ha1,hblend⟩ :=
    shared_pair_two_owner_interior_point_is_segment_interior
      centers hinj hij hqInside hqi hqj hqOwners
  exact ⟨q,hqInside,hqi,hqj,qMinus,qPlus,a,hminus,hplus,hneq,
    hprojMinus,hprojPlus,hminusI,hminusJ,hplusI,hplusJ,ha,ha1,hblend⟩

/-- At a minimum of the normal projection on the common Voronoi cell, an
interior point must have a third owner. Otherwise the strict-margin argument
extends the shared cell to a point with a smaller projection. -/
theorem shared_pair_min_projection_has_boundary_or_third_owner
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hmin : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
      dot (pairNormal (centers i) (centers j)) p ≤
        dot (pairNormal (centers i) (centers j)) q) :
    sqNorm p = 1 ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell centers k p := by
  by_cases hboundary : sqNorm p = 1
  · exact Or.inl hboundary
  · right
    by_contra hnoThird
    have howners : ∀ k, VoronoiCell centers k p → k = i ∨ k = j := by
      intro k hk
      by_cases hki : k = i
      · exact Or.inl hki
      by_cases hkj : k = j
      · exact Or.inr hkj
      exact False.elim (hnoThird ⟨k,hki,hkj,hk⟩)
    have hpNormle : sqNorm p ≤ 1 := (unitDisk_iff p).mp hip.1
    have hpInterior : sqNorm p < 1 := lt_of_le_of_ne hpNormle hboundary
    obtain ⟨qMinus,qPlus,a,_,_,_,hprojMinus,_,hminusI,hminusJ,_,_,_,_,_⟩ :=
      shared_pair_two_owner_interior_point_is_segment_interior
        centers hcenters hij hpInterior hip hjp howners
    have hminMinus := hmin qMinus hminusI hminusJ
    exact (not_le_of_gt hprojMinus) hminMinus

/-- The corresponding maximum-projection endpoint has the same alternative. -/
theorem shared_pair_max_projection_has_boundary_or_third_owner
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hmax : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
      dot (pairNormal (centers i) (centers j)) q ≤
        dot (pairNormal (centers i) (centers j)) p) :
    sqNorm p = 1 ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell centers k p := by
  have hminSwap : ∀ q, VoronoiCell centers j q → VoronoiCell centers i q →
      dot (pairNormal (centers j) (centers i)) p ≤
        dot (pairNormal (centers j) (centers i)) q := by
    intro q hqj hqi
    have h := hmax q hqi hqj
    rw [pairNormal_swap]
    dsimp [dot] at h ⊢
    linarith
  have hresult := shared_pair_min_projection_has_boundary_or_third_owner
    centers hcenters (Ne.symm hij) hjp hip hminSwap
  rcases hresult with hboundary | ⟨k,hkj,hki,hk⟩
  · exact Or.inl hboundary
  · exact Or.inr ⟨k,hki,hkj,hk⟩

/-- Every nonempty common pair cell has extremal projection points. If either
extremum is strictly inside the unit disk, it is a three-site tie rather than
a two-site endpoint. -/
theorem shared_pair_cell_extrema_are_boundary_or_triple
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      (sqNorm pmin = 1 ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell centers k pmin) ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (sqNorm pmax = 1 ∨ ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell centers k pmax) := by
  obtain ⟨pmin,pmax,himin,hjmin,himax,hjmax,hext⟩ :=
    shared_pair_cell_projection_extrema centers hne
  have hmin : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
      dot (pairNormal (centers i) (centers j)) pmin ≤
        dot (pairNormal (centers i) (centers j)) q := by
    intro q hqi hqj
    exact (hext q hqi hqj).1
  have hmax : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
      dot (pairNormal (centers i) (centers j)) q ≤
        dot (pairNormal (centers i) (centers j)) pmax := by
    intro q hqi hqj
    exact (hext q hqi hqj).2
  exact ⟨pmin,pmax,himin,hjmin,
    shared_pair_min_projection_has_boundary_or_third_owner
      centers hcenters hij himin hjmin hmin,
    himax,hjmax,
    shared_pair_max_projection_has_boundary_or_third_owner
      centers hcenters hij himax hjmax hmax⟩

/-- Each extremal endpoint of a nonempty shared pair cell is either on the
outer circle or is one of the actual extracted triple-tie face witnesses. -/
theorem shared_pair_cell_extrema_are_boundary_or_face
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      (sqNorm pmin = 1 ∨ ∃ f : VoronoiFace centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmin) ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (sqNorm pmax = 1 ∨ ∃ f : VoronoiFace centers,
        i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmax) := by
  obtain ⟨pmin,pmax,himin,hjmin,hminResult,himax,hjmax,hmaxResult⟩ :=
    shared_pair_cell_extrema_are_boundary_or_triple centers hcenters hij hne
  have hminFace : sqNorm pmin = 1 ∨ ∃ f : VoronoiFace centers,
      i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmin := by
    rcases hminResult with hboundary | ⟨k,hki,hkj,hk⟩
    · exact Or.inl hboundary
    · obtain ⟨f,hval,hwitness⟩ := triple_voronoi_tie_mem_faces centers hnoThree
        hij (Ne.symm hkj) (Ne.symm hki) himin hjmin hk
      right
      refine ⟨f,?_,?_,hwitness⟩
      · rw [hval]
        simp
      · rw [hval]
        simp
  have hmaxFace : sqNorm pmax = 1 ∨ ∃ f : VoronoiFace centers,
      i ∈ f.val ∧ j ∈ f.val ∧ f.witness = pmax := by
    rcases hmaxResult with hboundary | ⟨k,hki,hkj,hk⟩
    · exact Or.inl hboundary
    · obtain ⟨f,hval,hwitness⟩ := triple_voronoi_tie_mem_faces centers hnoThree
        hij (Ne.symm hkj) (Ne.symm hki) himax hjmax hk
      right
      refine ⟨f,?_,?_,hwitness⟩
      · rw [hval]
        simp
      · rw [hval]
        simp
  exact ⟨pmin,pmax,himin,hjmin,hminFace,himax,hjmax,hmaxFace⟩

/-- The complete intersection of two Voronoi cells is exactly the line
segment between its two projection extrema. Convexity gives every blend;
injectivity of the pair-bisector projection gives the converse. -/
theorem shared_pair_cell_is_segment
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      ∀ q, (VoronoiCell centers i q ∧ VoronoiCell centers j q) ↔
        ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ q = blend a pmin pmax := by
  obtain ⟨pmin,pmax,hminI,hminJ,hmaxI,hmaxJ,hbounds⟩ :=
    shared_pair_cell_projection_extrema centers hne
  let n := pairNormal (centers i) (centers j)
  let lo := dot n pmin
  let hi := dot n pmax
  have hle : lo ≤ hi := by
    have h := (hbounds pmax hmaxI hmaxJ).1
    simpa [lo,hi,n] using h
  refine ⟨pmin,pmax,hminI,hminJ,hmaxI,hmaxJ,?_⟩
  intro q
  constructor
  · rintro ⟨hqi,hqj⟩
    have hrange := hbounds q hqi hqj
    have hlow : lo ≤ dot n q := by simpa [lo] using hrange.1
    have hhigh : dot n q ≤ hi := by simpa [hi] using hrange.2
    by_cases hqlo : dot n q = lo
    · have hqp := pair_tie_normal_projection_injective hij hcenters
        hqi hqj hminI hminJ (by simpa [lo] using hqlo)
      refine ⟨1,by norm_num,by norm_num,?_⟩
      rw [hqp]
      simp [blend]
    · by_cases hqhi : dot n q = hi
      · have hqp := pair_tie_normal_projection_injective hij hcenters
          hqi hqj hmaxI hmaxJ (by simpa [hi] using hqhi)
        refine ⟨0,by norm_num,by norm_num,?_⟩
        rw [hqp]
        simp [blend]
      · have hlow' : lo < dot n q := lt_of_le_of_ne hlow (Ne.symm hqlo)
        have hhigh' : dot n q < hi := lt_of_le_of_ne hhigh hqhi
        obtain ⟨a,ha,ha1,hvalue⟩ := between_real_convex
          (left:=lo) (middle:=dot n q) (right:=hi)
          (Or.inl ⟨hlow',hhigh'⟩)
        have hqblend := pair_tie_is_blend_of_normal_projection hij hcenters
          hminI hminJ hmaxI hmaxJ hqi hqj ha.le ha1.le (by simpa [lo,hi] using hvalue)
        exact ⟨a,ha.le,ha1.le,hqblend⟩
  · rintro ⟨a,ha,ha1,rfl⟩
    have hblend := pair_voronoi_blend pmin pmax hij
      hminI hminJ hmaxI hmaxJ ha ha1
    exact ⟨hblend.1,hblend.2.1⟩

/-- If exactly two cells own a point on the unit circle, it is an endpoint of
their compact shared Voronoi segment. The shared edge enters the disk, while
strict convexity forbids a boundary point in its relative interior. -/
theorem boundary_pair_tie_is_shared_segment_endpoint
    {m : ℕ} (centers : Fin m → Point)
    (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    {i j : Fin m} (hij : i ≠ j) {p : Point}
    (hpunit : sqNorm p=1)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (howners : ∀ k, VoronoiCell centers k p → k=i ∨ k=j) :
    ∃ pmin pmax,
      VoronoiCell centers i pmin ∧ VoronoiCell centers j pmin ∧
      VoronoiCell centers i pmax ∧ VoronoiCell centers j pmax ∧
      (p=pmin ∨ p=pmax) := by
  obtain ⟨q,hqInside,hqi,hqj,_⟩ :=
    boundary_pair_tie_has_interior_shared_point centers hinj hcenters
      hij hpunit hip hjp howners
  obtain ⟨pmin,pmax,hminI,hminJ,hmaxI,hmaxJ,hsegment⟩ :=
    shared_pair_cell_is_segment centers hinj hij ⟨q,hqi,hqj⟩
  refine ⟨pmin,pmax,hminI,hminJ,hmaxI,hmaxJ,?_⟩
  have hpRepresentation := (hsegment p).1 ⟨hip,hjp⟩
  obtain ⟨a,ha0,ha1,hpeq⟩ := hpRepresentation
  by_cases haZero : a=0
  · right
    simpa [haZero,blend] using hpeq
  by_cases haOne : a=1
  · left
    simpa [haOne,blend] using hpeq
  have haPos : 0<a := lt_of_le_of_ne ha0 (Ne.symm haZero)
  have haLtOne : a<1 := lt_of_le_of_ne ha1 haOne
  have hdistPos : 0<sqDist pmin pmax := by
    have hne : pmin≠pmax := by
      intro heq
      have hqRep := (hsegment q).1 ⟨hqi,hqj⟩
      rcases hqRep with ⟨b,hb0,hb1,hqblend⟩
      rw [heq] at hqblend
      have hcollapse : blend b pmax pmax=pmax := by
        apply Prod.ext <;> dsimp [blend] <;> ring
      rw [hcollapse] at hqblend
      have hqp : q=p := by
        have hpRep : p=blend a pmin pmax := hpeq
        rw [heq] at hpRep
        have hcollapse' : blend a pmax pmax=pmax := by
          apply Prod.ext <;> dsimp [blend] <;> ring
        rw [hcollapse'] at hpRep
        exact hqblend.trans hpRep.symm
      rw [hqp] at hqInside
      rw [hpunit] at hqInside
      linarith
    exact sqDist_pos hne
  have hproduct : 0<a*(1-a) := mul_pos haPos (by linarith)
  have hstrict : sqNorm (blend a pmin pmax)<1 := by
    rw [blend_sqNorm]
    have hminDisk := (unitDisk_iff pmin).mp hminI.1
    have hmaxDisk := (unitDisk_iff pmax).mp hmaxI.1
    have hpenalty : 0<a*(1-a)*sqDist pmin pmax := mul_pos hproduct hdistPos
    nlinarith
  rw [hpeq] at hpunit
  exact False.elim (not_lt_of_ge (le_of_eq hpunit.symm) hstrict)

private theorem three_reals_middle_convex {x y z : ℝ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      (x = a*y+(1-a)*z ∨ y = a*x+(1-a)*z ∨ z = a*x+(1-a)*y) := by
  rcases lt_trichotomy x y with hxylt | hxyEq | hyxlt
  · rcases lt_trichotomy y z with hyzlt | hyzEq | hzylt
    · obtain ⟨a, ha, ha1, hmid⟩ := between_real_convex
        (left:=x) (middle:=y) (right:=z) (Or.inl ⟨hxylt,hyzlt⟩)
      exact ⟨a,ha,ha1,Or.inr (Or.inl hmid)⟩
    · exact (hyz hyzEq).elim
    · rcases lt_trichotomy x z with hxzlt | hxzEq | hzxl
      · obtain ⟨a,ha,ha1,hmid⟩ := between_real_convex
          (left:=x) (middle:=z) (right:=y) (Or.inl ⟨hxzlt,hzylt⟩)
        exact ⟨a,ha,ha1,Or.inr (Or.inr hmid)⟩
      · exact (hxz hxzEq).elim
      · obtain ⟨a,ha,ha1,hmid⟩ := between_real_convex
          (left:=y) (middle:=x) (right:=z) (Or.inr ⟨hzxl,hxylt⟩)
        exact ⟨a,ha,ha1,Or.inl hmid⟩
  · exact (hxy hxyEq).elim
  · rcases lt_trichotomy x z with hxzlt | hxzEq | hzxl
    · obtain ⟨a,ha,ha1,hmid⟩ := between_real_convex
        (left:=y) (middle:=x) (right:=z) (Or.inl ⟨hyxlt,hxzlt⟩)
      exact ⟨a,ha,ha1,Or.inl hmid⟩
    · exact (hxz hxzEq).elim
    · rcases lt_trichotomy y z with hyzlt | hyzEq | hzylt
      · obtain ⟨a,ha,ha1,hmid⟩ := between_real_convex
          (left:=x) (middle:=z) (right:=y) (Or.inr ⟨hyzlt,hzxl⟩)
        exact ⟨a,ha,ha1,Or.inr (Or.inr hmid)⟩
      · exact (hyz hyzEq).elim
      · obtain ⟨a,ha,ha1,hmid⟩ := between_real_convex
          (left:=x) (middle:=y) (right:=z) (Or.inr ⟨hzylt,hyxlt⟩)
        exact ⟨a,ha,ha1,Or.inr (Or.inl hmid)⟩

theorem face_exists_third_label
    {m : ℕ} {centers : Fin m → Point} (f : VoronoiFace centers)
    (i j : Fin m) :
    ∃ k, k ∈ f.val ∧ k ≠ i ∧ k ≠ j := by
  classical
  by_contra hn
  have hsub : f.val ⊆ {i,j} := by
    intro k hk
    have hmem : k = i ∨ k = j := by
      by_contra hnot
      apply hn
      refine ⟨k,hk,?_,?_⟩
      · intro hki
        exact hnot (Or.inl hki)
      · intro hkj
        exact hnot (Or.inr hkj)
    simpa using hmem
  have hle := Finset.card_le_card hsub
  have hpair : ({i,j} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
  have hcard := f.card
  omega

private theorem no_four_distinct_voronoi_owners
    {m : ℕ} {centers : Fin m → Point} {p : Point}
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    {i j k l : Fin m} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) (hl : VoronoiCell centers l p) : False := by
  apply hnoFour i j k l hij hik hil hjk hjl hkl
  refine ⟨p, ?_, ?_, ?_⟩
  · exact le_antisymm (hi.2 j) (hj.2 i)
  · exact le_antisymm (hi.2 k) (hk.2 i)
  · exact le_antisymm (hi.2 l) (hl.2 i)

private theorem same_three_voronoi_owners_unique
    {m : ℕ} {centers : Fin m → Point} {p q : Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j k : Fin m} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hkp : VoronoiCell centers k p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    (hkq : VoronoiCell centers k q) : p = q := by
  have harea := hnoThree i j k hij hjk hik
  have hpij := le_antisymm (hip.2 j) (hjp.2 i)
  have hpik := le_antisymm (hip.2 k) (hkp.2 i)
  have hqij := le_antisymm (hiq.2 j) (hjq.2 i)
  have hqik := le_antisymm (hiq.2 k) (hkq.2 i)
  exact Basic.PerturbationCurve.equidistant_center_unique
    harea
    ⟨hpij,hpik⟩ ⟨hqij,hqik⟩

/-- The strict interior of a nontrivial shared Voronoi edge has exactly its
two endpoint sites as owners. A third owner there would persist to both edge
endpoints, giving two circumcenters for the same noncollinear triple. -/
theorem pair_shared_edge_strict_interior_has_exactly_two_owners
    {m : ℕ} (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {i j : Fin m} (hij : i ≠ j) {p q : Point} (hpq : p ≠ q)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    VoronoiCell centers i (blend a p q) ∧
      VoronoiCell centers j (blend a p q) ∧
      ∀ k, VoronoiCell centers k (blend a p q) → k = i ∨ k = j := by
  have hpair := pair_voronoi_blend p q hij hip hjp hiq hjq ha.le ha1.le
  refine ⟨hpair.1,hpair.2.1,?_⟩
  intro k hk
  by_cases hki : k = i
  · exact Or.inl hki
  by_cases hkj : k = j
  · exact Or.inr hkj
  have hik : i ≠ k := fun h => hki h.symm
  have hjk : j ≠ k := fun h => hkj h.symm
  have hkp := pair_tie_at_interior_blend_propagates hip hiq ha ha1 rfl hk
  have hsame := same_three_voronoi_owners_unique hnoThree hij hjk hik
    hip hjp hkp.1 hiq hjq hkp.2
  exact (hpq hsame).elim

/-- Three distinct extracted faces cannot all contain the same pair of sites.
Their circumcenters lie on the pair bisector. The middle one is a strict
blend of the other two; a third owner there would then persist to both
endpoints, contradicting either four-way general position or uniqueness of a
noncollinear circumcenter. -/
theorem no_three_pair_voronoi_faces
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j)
    (f g h : VoronoiFace centers)
    (hif : i ∈ f.val) (hjf : j ∈ f.val)
    (hig : i ∈ g.val) (hjg : j ∈ g.val)
    (hih : i ∈ h.val) (hjh : j ∈ h.val)
    (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) : False := by
  have hfI := f.witness_mem hnoThree i hif
  have hfJ := f.witness_mem hnoThree j hjf
  have hgI := g.witness_mem hnoThree i hig
  have hgJ := g.witness_mem hnoThree j hjg
  have hhI := h.witness_mem hnoThree i hih
  have hhJ := h.witness_mem hnoThree j hjh
  have hwinj := VoronoiFace.witness_injective hnoThree hnoFour hnoBoundary
  have hfgp : f.witness ≠ g.witness := fun heq => hfg (hwinj heq)
  have hfHp : f.witness ≠ h.witness := fun heq => hfh (hwinj heq)
  have hghp : g.witness ≠ h.witness := fun heq => hgh (hwinj heq)
  let tf := dot (pairNormal (centers i) (centers j)) f.witness
  let tg := dot (pairNormal (centers i) (centers j)) g.witness
  let th := dot (pairNormal (centers i) (centers j)) h.witness
  have hftg : tf ≠ tg := by
    intro heq
    apply hfgp
    exact pair_tie_normal_projection_injective hij hcenters
      hfI hfJ hgI hgJ (by simpa [tf,tg] using heq)
  have hfth : tf ≠ th := by
    intro heq
    apply hfHp
    exact pair_tie_normal_projection_injective hij hcenters
      hfI hfJ hhI hhJ (by simpa [tf,th] using heq)
  have hgth : tg ≠ th := by
    intro heq
    apply hghp
    exact pair_tie_normal_projection_injective hij hcenters
      hgI hgJ hhI hhJ (by simpa [tg,th] using heq)
  obtain ⟨a,ha,ha1,hmid⟩ := three_reals_middle_convex hftg hfth hgth
  rcases hmid with hfm | hgm | hhm
  · have hblend := pair_tie_is_blend_of_normal_projection hij hcenters
      hgI hgJ hhI hhJ hfI hfJ ha.le ha1.le (by simpa [tf,tg,th] using hfm)
    obtain ⟨kf,hkf,hkfi,hkfj⟩ := face_exists_third_label f i j
    obtain ⟨kg,hkg,hkgi,hkgj⟩ := face_exists_third_label g i j
    have hkfMid := f.witness_mem hnoThree kf hkf
    have hkfAtG := (pair_tie_at_interior_blend_propagates hgI hhI
      ha ha1 hblend hkfMid).1
    by_cases hkgkf : kg = kf
    · subst kf
      have hpEq := same_three_voronoi_owners_unique hnoThree hij
        (Ne.symm hkgj) (Ne.symm hkgi) hgI hgJ
        (g.witness_mem hnoThree kg hkg) hfI hfJ hkfMid
      exact hfgp hpEq.symm
    · exact no_four_distinct_voronoi_owners hnoFour hij (Ne.symm hkgi)
        (Ne.symm hkfi) (Ne.symm hkgj) (Ne.symm hkfj) hkgkf
        hgI hgJ (g.witness_mem hnoThree kg hkg) hkfAtG
  · have hblend := pair_tie_is_blend_of_normal_projection hij hcenters
      hfI hfJ hhI hhJ hgI hgJ ha.le ha1.le (by simpa [tf,tg,th] using hgm)
    obtain ⟨kf,hkf,hkfi,hkfj⟩ := face_exists_third_label f i j
    obtain ⟨kg,hkg,hkgi,hkgj⟩ := face_exists_third_label g i j
    have hkgMid := g.witness_mem hnoThree kg hkg
    have hkgAtF := (pair_tie_at_interior_blend_propagates hfI hhI
      ha ha1 hblend hkgMid).1
    by_cases hkfkg : kf = kg
    · subst kg
      have hpEq := same_three_voronoi_owners_unique hnoThree hij
        (Ne.symm hkfj) (Ne.symm hkfi) hfI hfJ
        (f.witness_mem hnoThree kf hkf) hgI hgJ hkgMid
      exact hfgp hpEq
    · exact no_four_distinct_voronoi_owners hnoFour hij (Ne.symm hkfi)
        (Ne.symm hkgi) (Ne.symm hkfj) (Ne.symm hkgj) hkfkg
        hfI hfJ (f.witness_mem hnoThree kf hkf) hkgAtF
  · have hblend := pair_tie_is_blend_of_normal_projection hij hcenters
      hfI hfJ hgI hgJ hhI hhJ ha.le ha1.le (by simpa [tf,tg,th] using hhm)
    obtain ⟨kf,hkf,hkfi,hkfj⟩ := face_exists_third_label f i j
    obtain ⟨kh,hkh,hkhi,hkhj⟩ := face_exists_third_label h i j
    have hkhMid := h.witness_mem hnoThree kh hkh
    have hkhAtF := (pair_tie_at_interior_blend_propagates hfI hgI
      ha ha1 hblend hkhMid).1
    by_cases hkfkh : kf = kh
    · subst kh
      have hpEq := same_three_voronoi_owners_unique hnoThree hij
        (Ne.symm hkfj) (Ne.symm hkfi) hfI hfJ
        (f.witness_mem hnoThree kf hkf) hhI hhJ hkhMid
      exact hfHp hpEq
    · exact no_four_distinct_voronoi_owners hnoFour hij (Ne.symm hkfi)
        (Ne.symm hkhi) (Ne.symm hkfj) (Ne.symm hkhj) hkfkh
        hfI hfJ (f.witness_mem hnoThree kf hkf) hkhAtF

/-- The finite set of extracted triangular faces incident to a fixed
unordered pair of center labels. -/
noncomputable def voronoiPairFaces {m : ℕ} (centers : Fin m → Point)
    (i j : Fin m) : Finset (Finset (Fin m)) :=
  (voronoiFaces centers).filter (fun s => i ∈ s ∧ j ∈ s)

/-- Every Voronoi edge has at most two distinct incident triangular faces.
This is the finite incidence bound needed for the later planar dual count. -/
theorem voronoiPairFaces_card_le_two
    {m : ℕ} (centers : Fin m → Point)
    (hcenters : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) :
    (voronoiPairFaces centers i j).card ≤ 2 := by
  classical
  by_contra hcard
  have hthree : 2 < (voronoiPairFaces centers i j).card :=
    Nat.lt_of_not_ge hcard
  obtain ⟨s,hs,t,ht,u,hu,hst,hsu,htu⟩ :=
    (Finset.two_lt_card).mp hthree
  have hs' := Finset.mem_filter.mp hs
  have ht' := Finset.mem_filter.mp ht
  have hu' := Finset.mem_filter.mp hu
  let f : VoronoiFace centers := ⟨s,hs'.1⟩
  let g : VoronoiFace centers := ⟨t,ht'.1⟩
  let h : VoronoiFace centers := ⟨u,hu'.1⟩
  have hfg : f ≠ g := by
    intro heq
    apply hst
    exact congrArg Subtype.val heq
  have hfh : f ≠ h := by
    intro heq
    apply hsu
    exact congrArg Subtype.val heq
  have hgh : g ≠ h := by
    intro heq
    apply htu
    exact congrArg Subtype.val heq
  exact no_three_pair_voronoi_faces centers hcenters hnoThree hnoFour
    hnoBoundary hij f g h hs'.2.1 hs'.2.2 ht'.2.1 ht'.2.2 hu'.2.1 hu'.2.2
    hfg hfh hgh

end
end DiskCovering.Geometry.UnitDiskVoronoi
