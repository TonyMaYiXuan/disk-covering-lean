module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral
public import DiskCovering.Geometry.Basic.GeneralPosition
public import DiskCovering.Geometry.Rod.MeshCertificate
public import Mathlib.Topology.Connected.Basic

@[expose] public section

/-!
Elementary topology of the union of the original positive triangles.
An interior point of a paired edge has a neighbourhood covered by its two
incident triangles.  Consequently every frontier point which is not an
original site lies on an uncancelled directed edge.  This statement does
not assume a Jordan theorem or a previously identified polygon interior.
-/

namespace DiskCovering.Geometry.Basic.PlaneTriangleTopology
open DiskCovering.Geometry.Rod (orient orient_cyclic orient_first orient_reverse orient_second triangle_of_halfplanes)

open scoped BigOperators
noncomputable section

def triangle (a b c : Point) : Set Point := {p | InTriangle a b c p}

def strictTriangle (a b c : Point) : Set Point :=
  {p | 0 < orient a b p ∧ 0 < orient b c p ∧ 0 < orient c a p}

theorem orient_blend (a b p q : Point) (t : ℝ) :
    orient a b (blend t p q) = t * orient a b p + (1-t) * orient a b q := by
  unfold orient cross vsub blend
  ring

theorem strictTriangle_isOpen (a b c : Point) : IsOpen (strictTriangle a b c) := by
  change IsOpen ({p : Point | 0 < orient a b p} ∩
    ({p : Point | 0 < orient b c p} ∩ {p : Point | 0 < orient c a p}))
  exact (isOpen_lt continuous_const (by fun_prop [orient,cross,vsub])).inter
    ((isOpen_lt continuous_const (by fun_prop [orient,cross,vsub])).inter
      (isOpen_lt continuous_const (by fun_prop [orient,cross,vsub])))

theorem triangle_isClosed {a b c : Point} (harea : 0 < orient a b c) :
    IsClosed (triangle a b c) := by
  have he : triangle a b c =
      {p | 0 ≤ orient a b p} ∩ ({p | 0 ≤ orient b c p} ∩ {p | 0 ≤ orient c a p}) := by
    ext p
    exact ⟨fun h => (Rod.InTriangle.halfplanes (hp := h)) harea,
      fun h => triangle_of_halfplanes harea h.1 h.2.1 h.2.2⟩
  rw [he]
  exact (isClosed_le continuous_const (by fun_prop [orient,cross,vsub])).inter
    ((isClosed_le continuous_const (by fun_prop [orient,cross,vsub])).inter
      (isClosed_le continuous_const (by fun_prop [orient,cross,vsub])))

theorem strict_mem_interior {a b c p : Point} {K : Set Point}
    (harea : 0 < orient a b c) (hsub : triangle a b c ⊆ K)
    (hp : p ∈ strictTriangle a b c) : p ∈ interior K := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset ((strictTriangle_isOpen a b c).mem_nhds hp)
  intro q hq
  exact hsub (triangle_of_halfplanes harea hq.1.le hq.2.1.le hq.2.2.le)

theorem triangle_on_edge {a b c p : Point}
    (harea : 0 < orient a b c) (hp : InTriangle a b c p)
    (hz : orient a b p = 0) (hpa : p ≠ a) (hpb : p ≠ b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = blend t a b := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  simp [Fin.sum_univ_succ] at hs hx hy
  have he : orient a b p = w 2 * orient a b c := by
    dsimp [orient,cross,vsub]
    linear_combination -(b.1-a.1)*hy+(b.2-a.2)*hx-
      ((b.2-a.2)*a.1-(b.1-a.1)*a.2)*hs
  have hw2 : w 2 = 0 := by nlinarith [hw 2]
  have hsum : w 0 + w 1 = 1 := by simpa [hw2] using hs
  have hw1 : w 1 = 1-w 0 := by linarith
  have hpblend : p = blend (w 0) a b := by
    apply Prod.ext <;> dsimp [blend]
    · simpa [hw2,hw1] using hx.symm
    · simpa [hw2,hw1] using hy.symm
  have h0 : 0 < w 0 := by
    by_contra hn
    have hz0 : w 0 = 0 := le_antisymm (le_of_not_gt hn) (hw 0)
    apply hpb
    simpa [hz0,blend] using hpblend
  have h1 : w 0 < 1 := by
    have hw0 : w 0 ≤ 1 := by linarith [hw 1]
    by_contra hn
    have hz1 : w 0 = 1 := le_antisymm hw0 (le_of_not_gt hn)
    apply hpa
    simpa [hz1,blend] using hpblend
  exact ⟨w 0,h0,h1,hpblend⟩

/-- Both sides of a paired edge are present.  Four strict outer halfplanes
give an explicit open neighbourhood of each non-endpoint of that edge. -/
theorem paired_edge_mem_interior {a b c d p : Point} {K : Set Point} {t : ℝ}
    (habc : 0 < orient a b c) (hbad : 0 < orient b a d)
    (hfirst : triangle a b c ⊆ K) (hsecond : triangle b a d ⊆ K)
    (ht : 0 < t) (ht1 : t < 1) (hp : p = blend t a b) : p ∈ interior K := by
  let W : Set Point := {q | 0 < orient b c q ∧ 0 < orient c a q ∧
    0 < orient a d q ∧ 0 < orient d b q}
  have hWopen : IsOpen W := by
    change IsOpen ({q : Point | 0 < orient b c q} ∩
      ({q : Point | 0 < orient c a q} ∩
        ({q : Point | 0 < orient a d q} ∩ {q : Point | 0 < orient d b q})))
    exact (isOpen_lt continuous_const (by fun_prop [orient,cross,vsub])).inter
      ((isOpen_lt continuous_const (by fun_prop [orient,cross,vsub])).inter
        ((isOpen_lt continuous_const (by fun_prop [orient,cross,vsub])).inter
          (isOpen_lt continuous_const (by fun_prop [orient,cross,vsub]))))
  have hWmem : p ∈ W := by
    rw [hp]
    have hbc : orient b c a = orient a b c := (orient_cyclic a b c).symm
    have hca : orient c a b = orient a b c :=
      (orient_cyclic b c a).symm.trans (orient_cyclic a b c).symm
    have had : orient a d b = orient b a d := (orient_cyclic b a d).symm
    have hdb : orient d b a = orient b a d :=
      (orient_cyclic a d b).symm.trans (orient_cyclic b a d).symm
    dsimp [W]
    simp only [orient_blend,orient_first,orient_second,hbc,hca,had,hdb,
      mul_zero,zero_add,add_zero]
    exact ⟨mul_pos ht habc,mul_pos (sub_pos.mpr ht1) habc,
      mul_pos (sub_pos.mpr ht1) hbad,mul_pos ht hbad⟩
  have hWsub : W ⊆ K := by
    intro q hq
    by_cases hab : 0 ≤ orient a b q
    · exact hfirst (triangle_of_halfplanes habc hab hq.1.le hq.2.1.le)
    · exact hsecond (triangle_of_halfplanes hbad
        (by rw [orient_reverse]; linarith) hq.2.2.1.le hq.2.2.2.le)
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hWopen.mem_nhds hWmem) hWsub)

theorem triangle_subset_unitDisk {a b c : Point}
    (ha : inUnitDisk a) (hb : inUnitDisk b) (hc : inUnitDisk c) :
    triangle a b c ⊆ {p | inUnitDisk p} := by
  intro p hp
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have h := disk_contains_barycentric w ![a,b,c] p (0,0) 1 hw hs hx hy
    (fun i => by
      fin_cases i
      · simpa [inUnitDisk] using ha
      · simpa [inUnitDisk] using hb
      · simpa [inUnitDisk] using hc)
  simpa [inUnitDisk] using h

theorem triangle_isCompact {a b c : Point} (harea : 0 < orient a b c)
    (ha : inUnitDisk a) (hb : inUnitDisk b) (hc : inUnitDisk c) :
    IsCompact (triangle a b c) := by
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)).of_isClosed_subset
      (triangle_isClosed harea)
  intro p hp
  have hn := (unitDisk_iff p).mp (triangle_subset_unitDisk ha hb hc hp)
  change p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 1
  dsimp [sqNorm] at hn
  exact ⟨⟨by nlinarith [sq_nonneg p.2,sq_nonneg (p.1+1)],
      by nlinarith [sq_nonneg p.2,sq_nonneg (p.1-1)]⟩,
    ⟨by nlinarith [sq_nonneg p.1,sq_nonneg (p.2+1)],
      by nlinarith [sq_nonneg p.1,sq_nonneg (p.2-1)]⟩⟩

/-- Every open neighbourhood of a point of a nondegenerate closed triangle
meets its strict interior.  This includes vertices and paired edges. -/
theorem strictTriangle_meets_open {a b c p : Point} {V : Set Point}
    (harea : 0 < orient a b c) (hV : IsOpen V) (hpV : p ∈ V)
    (hp : InTriangle a b c p) :
    (strictTriangle a b c ∩ V).Nonempty := by
  let z : Point := ((a.1+b.1+c.1)/3,(a.2+b.2+c.2)/3)
  have hz : z ∈ strictTriangle a b c := by
    have h1 : orient a b z = orient a b c / 3 := by
      dsimp [z,orient,cross,vsub]; ring
    have h2 : orient b c z = orient a b c / 3 := by
      dsimp [z,orient,cross,vsub]; ring
    have h3 : orient c a z = orient a b c / 3 := by
      dsimp [z,orient,cross,vsub]; ring
    dsimp [strictTriangle]
    rw [h1,h2,h3]
    exact ⟨div_pos harea (by norm_num),
      div_pos harea (by norm_num),div_pos harea (by norm_num)⟩
  have hpre : IsOpen ((fun t : ℝ => blend t z p) ⁻¹' V) :=
    hV.preimage (by fun_prop [blend])
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => blend t z p) ⁻¹' V := by
    simpa [blend] using hpV
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let t := min (ε/2) (1/2 : ℝ)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have htε : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htV : blend t z p ∈ V := hball (by
    change dist t 0 < ε
    simpa [Real.dist_eq,abs_of_pos ht] using htε)
  have hplanes := (Rod.InTriangle.halfplanes (hp := hp)) harea
  refine ⟨blend t z p,?_,htV⟩
  dsimp [strictTriangle] at hz ⊢
  simp only [orient_blend]
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos ht hz.1)
      (mul_nonneg (sub_pos.mpr ht1).le hplanes.1),
    add_pos_of_pos_of_nonneg (mul_pos ht hz.2.1)
      (mul_nonneg (sub_pos.mpr ht1).le hplanes.2.1),
    add_pos_of_pos_of_nonneg (mul_pos ht hz.2.2)
      (mul_nonneg (sub_pos.mpr ht1).le hplanes.2.2)⟩

theorem strictTriangle_meets_open_at_vertex {a b c : Point} {V : Set Point}
    (harea : 0 < orient a b c) (hV : IsOpen V) (ha : a ∈ V) :
    (strictTriangle a b c ∩ V).Nonempty := by
  apply strictTriangle_meets_open harea hV ha
  exact triangle_of_halfplanes harea (by simp)
    (by rw [← orient_cyclic]; exact harea.le) (by simp)

end
end DiskCovering.Geometry.Basic.PlaneTriangleTopology

namespace DiskCovering.Geometry.Basic.VoronoiFaceFrontier
open DiskCovering.Geometry.Rod (orient orient_cyclic)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.PlaneTriangleTopology UnitDiskVoronoi.VoronoiFaceOrientation FiniteComplex.FiniteBoundaryIntegral Radial.RadialNormalization
open scoped BigOperators
noncomputable section

def VoronoiFace.closedTriangle {m : ℕ} {centers : Fin m → Point} (f : VoronoiFace centers) : Set Point :=
  triangle (centers ((positiveTriangle f).a)) (centers (positiveTriangle f).b) (centers (positiveTriangle f).c)

theorem VoronoiFace.triangle_at_positive_edge {m : ℕ} {centers : Fin m → Point}
    {r : ℝ} (h : NormalizedCover centers r)
    (f : VoronoiFace centers) (e : Fin m × Fin m) (he : e ∈ directedEdges (positiveTriangle f)) :
    ∃ k : Fin m, 0 < orient (centers e.1) (centers e.2) (centers k) ∧
      triangle (centers e.1) (centers e.2) (centers k) = VoronoiFace.closedTriangle f := by
  have harea : 0 < orient (centers ((positiveTriangle f).a)) (centers (positiveTriangle f).b)
      (centers (positiveTriangle f).c) := positiveTriangle_positive h f
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨(positiveTriangle f).c,harea,rfl⟩
  · refine ⟨(positiveTriangle f).a,?_,?_⟩
    · rw [← orient_cyclic]
      exact harea
    · ext p
      exact Rod.MeshCertificate.triangle_cycle.symm
  · refine ⟨(positiveTriangle f).b,?_,?_⟩
    · rw [orient_cyclic]
      exact harea
    · ext p
      exact (Rod.MeshCertificate.triangle_cycle.trans Rod.MeshCertificate.triangle_cycle).symm

def triangleUnion {m : ℕ} {centers : Fin m → Point}
    (faces : Finset (VoronoiFace centers)) : Set Point := {p | ∃ f ∈ faces, p ∈ VoronoiFace.closedTriangle f}

theorem triangleUnion_isCompact {m : ℕ} {centers : Fin m → Point}
    {r : ℝ} (h : NormalizedCover centers r)
    (hunit : ∀ i, inUnitDisk (centers i)) (faces : Finset (VoronoiFace centers)) :
    IsCompact (triangleUnion faces) := by
  classical
  induction faces using Finset.induction_on with
  | empty => simp [triangleUnion]
  | @insert f faces hf ih =>
    have he : triangleUnion (insert f faces) = VoronoiFace.closedTriangle f ∪ triangleUnion faces := by
      ext p
      simp [triangleUnion]
    rw [he]
    exact (triangle_isCompact (positiveTriangle_positive h f)
      (hunit _) (hunit _) (hunit _)).union ih

/-- A non-site frontier point of the actual finite triangle union is on an
uncancelled edge, with its original oriented endpoints and strict parameter. -/
theorem triangleUnion_frontier_edge {m : ℕ} {centers : Fin m → Point}
    {r : ℝ} (h : NormalizedCover centers r)
    (hunit : ∀ i, inUnitDisk (centers i)) (faces : Finset (VoronoiFace centers))
    {p : Point} (hp : p ∈ frontier (triangleUnion faces))
    (hn : ∀ i, p ≠ centers i) :
    ∃ e ∈ boundaryEdges faces (fun f => directedEdges (positiveTriangle f)), ∃ t : ℝ,
      0 < t ∧ t < 1 ∧ p = blend t (centers e.1) (centers e.2) := by
  classical
  have hpK : p ∈ triangleUnion faces := by
    have hclosure := hp.1
    rwa [(triangleUnion_isCompact h hunit faces).isClosed.closure_eq] at hclosure
  obtain ⟨f,hf,hpf⟩ := hpK
  have hsubf : VoronoiFace.closedTriangle f ⊆ triangleUnion faces := fun _ h => ⟨f,hf,h⟩
  let a := (positiveTriangle f).a
  let b := (positiveTriangle f).b
  let c := (positiveTriangle f).c
  have harea : 0 < orient (centers a) (centers b) (centers c) :=
    positiveTriangle_positive h f
  have hplanes := (Rod.InTriangle.halfplanes (hp := hpf)) harea
  have hezero : ∃ e ∈ directedEdges (positiveTriangle f), orient (centers e.1) (centers e.2) p = 0 := by
    by_cases hab : orient (centers a) (centers b) p = 0
    · exact ⟨(a,b),by simp [directedEdges,a,b],hab⟩
    by_cases hbc : orient (centers b) (centers c) p = 0
    · exact ⟨(b,c),by simp [directedEdges,b,c],hbc⟩
    by_cases hca : orient (centers c) (centers a) p = 0
    · exact ⟨(c,a),by simp [directedEdges,c,a],hca⟩
    exfalso
    exact hp.2 (strict_mem_interior harea hsubf
      ⟨lt_of_le_of_ne hplanes.1 (Ne.symm hab),
        lt_of_le_of_ne hplanes.2.1 (Ne.symm hbc),
        lt_of_le_of_ne hplanes.2.2 (Ne.symm hca)⟩)
  obtain ⟨e,hef,hzero⟩ := hezero
  obtain ⟨k,hk,hkeq⟩ := VoronoiFace.triangle_at_positive_edge h f e hef
  have hptri : InTriangle (centers e.1) (centers e.2) (centers k) p := by
    change p ∈ triangle (centers e.1) (centers e.2) (centers k)
    rwa [hkeq]
  obtain ⟨t,ht,ht1,hpt⟩ := triangle_on_edge hk hptri hzero (hn _) (hn _)
  have heall : e ∈ allEdges faces (fun f => directedEdges (positiveTriangle f)) := Finset.mem_biUnion.mpr ⟨f,hf,hef⟩
  have hreverse : e.swap ∉ allEdges faces (fun f => directedEdges (positiveTriangle f)) := by
    intro hrev
    obtain ⟨g,hg,hge⟩ := Finset.mem_biUnion.mp hrev
    obtain ⟨l,hl,hleq⟩ := VoronoiFace.triangle_at_positive_edge h g e.swap hge
    have hfirst : triangle (centers e.1) (centers e.2) (centers k) ⊆ triangleUnion faces :=
      by simpa only [hkeq] using hsubf
    simp only [Prod.fst_swap, Prod.snd_swap] at hl hleq
    have hsecond : triangle (centers e.2) (centers e.1) (centers l) ⊆ triangleUnion faces := by
      rw [hleq]
      exact fun _ h => ⟨g,hg,h⟩
    exact hp.2 (paired_edge_mem_interior hk hl hfirst hsecond ht ht1 hpt)
  exact ⟨e,Finset.mem_filter.mpr ⟨heall,hreverse⟩,t,ht,ht1,hpt⟩

end
end DiskCovering.Geometry.Basic.VoronoiFaceFrontier
