module

public import DiskCovering.Geometry.Rod.MeshCertificate
public import Mathlib.Topology.Order.Monotone

@[expose] public section

/-! Radial boundary coverage for three small carriers. The proof obtains the
last point on each ray using the real line.
The shared diagonal of two triangles is removed by explicit strict
halfplanes, so the quadrilateral is not required to be convex. -/
namespace DiskCovering.Geometry.Radial.SmallCarrierRadial
open DiskCovering.Geometry.Rod (orient orient_cyclic orient_first orient_reverse orient_second triangle_of_halfplanes)
open DiskCovering.Geometry.Basic (InTriangle blend cross dot length length_le_of_sq_le sqNorm vsmul)
open scoped BigOperators
open Set
noncomputable section

def OnSegment (a b p : Point) : Prop :=
  ∃ s ∈ Icc (0 : ℝ) 1, p=blend s a b

theorem OnSegment.symm {a b p : Point} (h : OnSegment a b p) : OnSegment b a p := by
  obtain ⟨s,hs,hp⟩ := h
  refine ⟨1-s,⟨by linarith [hs.2],by linarith [hs.1]⟩,?_⟩
  rw [hp]
  apply Prod.ext <;> dsimp [blend] <;> ring

def TriangleBoundary (a b c p : Point) : Prop :=
  OnSegment a b p ∨ OnSegment b c p ∨ OnSegment c a p

def TwoTriangleBoundary (a b c d p : Point) : Prop :=
  OnSegment a c p ∨ OnSegment c b p ∨ OnSegment b d p ∨ OnSegment d a p

def RadialCover (edges : List (Point × Point)) : Prop :=
  ∀ e : Point, sqNorm e=1 → ∃ t : ℝ, 0<t ∧
    ∃ edge ∈ edges, OnSegment edge.1 edge.2 (vsmul t e)

private theorem continuous_ray_orient (a b e : Point) :
    Continuous (fun t : ℝ => orient a b (vsmul t e)) := by
  dsimp [orient,cross,DiskCovering.Geometry.Basic.vsub,vsmul]
  fun_prop

private theorem closed_triangle_ray {a b c : Point}
    (harea : 0<orient a b c) (e : Point) :
    IsClosed {t : ℝ | InTriangle a b c (vsmul t e)} := by
  have heq : {t : ℝ | InTriangle a b c (vsmul t e)} =
      {t : ℝ | 0≤orient a b (vsmul t e)} ∩
        ({t : ℝ | 0≤orient b c (vsmul t e)} ∩
         {t : ℝ | 0≤orient c a (vsmul t e)}) := by
    ext t
    constructor
    · exact fun hp => (Rod.InTriangle.halfplanes (hp := hp)) harea
    · exact fun hp => triangle_of_halfplanes harea hp.1 hp.2.1 hp.2.2
  rw [heq]
  exact (isClosed_le continuous_const (continuous_ray_orient a b e)).inter
    ((isClosed_le continuous_const (continuous_ray_orient b c e)).inter
      (isClosed_le continuous_const (continuous_ray_orient c a e)))

private theorem open_positive_ray (a b e : Point) :
    IsOpen {t : ℝ | 0<orient a b (vsmul t e)} :=
  isOpen_lt continuous_const (continuous_ray_orient a b e)

private theorem exists_right_of_open {P : ℝ → Prop} {t : ℝ}
    (hopen : IsOpen {s | P s}) (ht : P t) : ∃ s, t<s ∧ P s := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hopen t ht
  refine ⟨t+ε/2,by linarith, hball ?_⟩
  change dist (t+ε/2) t < ε
  rw [Real.dist_eq,abs_of_pos (by linarith : 0<t+ε/2-t)]
  linarith

private theorem triangle_dot_le {a b c p e : Point} {M : ℝ}
    (hp : InTriangle a b c p)
    (ha : dot e a≤M) (hb : dot e b≤M) (hc : dot e c≤M) : dot e p≤M := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have he : dot e p = ∑ i : Fin 3, w i*dot e (![a,b,c] i) := by
    dsimp [dot]
    rw [← hx,← hy,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  calc
    _ ≤ ∑ i : Fin 3, w i*M := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      fin_cases i <;> first | exact ha | exact hb | exact hc
    _ = M := by rw [← Finset.sum_mul,hs,one_mul]

private theorem dot_ray (e : Point) (he : sqNorm e=1) (t : ℝ) :
    dot e (vsmul t e)=t := by
  calc
    _ = t*sqNorm e := by dsimp [dot,vsmul,sqNorm]; ring
    _ = t := by rw [he,mul_one]

theorem segment_of_triangle_edge {a b c p : Point}
    (harea : 0<orient a b c) (hp : InTriangle a b c p)
    (hedge : orient a b p=0) : OnSegment a b p := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  simp [Fin.sum_univ_succ] at hs hx hy
  have ho : orient a b p = w 2*orient a b c := by
    have h : orient a b p = w 0*orient a b a+w 1*orient a b b+w 2*orient a b c := by
      dsimp [orient,cross,DiskCovering.Geometry.Basic.vsub]
      linear_combination -(b.1-a.1)*hy+(b.2-a.2)*hx-
        ((b.2-a.2)*a.1-(b.1-a.1)*a.2)*hs
    simpa only [orient_first,orient_second,mul_zero,zero_add] using h
  have hw2 : w 2=0 := (mul_eq_zero.mp (ho.symm.trans hedge)).resolve_right harea.ne'
  have hsum : w 0+w 1=1 := by simpa only [hw2,add_zero] using hs
  rw [hw2,zero_mul,add_zero] at hx hy
  refine ⟨w 0,⟨hw 0,by linarith [hw 1]⟩,?_⟩
  apply Prod.ext
  · dsimp [blend]
    linear_combination -hx+b.1*hsum
  · dsimp [blend]
    linear_combination -hy+b.2*hsum

private theorem triangle_last_boundary {a b c e : Point} {t : ℝ}
    (harea : 0<orient a b c) (hp : InTriangle a b c (vsmul t e))
    (hlast : ∀ s, t<s → ¬ InTriangle a b c (vsmul s e)) :
    TriangleBoundary a b c (vsmul t e) := by
  have hh := (Rod.InTriangle.halfplanes (hp := hp)) harea
  by_cases hab : orient a b (vsmul t e)=0
  · exact Or.inl (segment_of_triangle_edge harea hp hab)
  by_cases hbc : orient b c (vsmul t e)=0
  · have ha : 0<orient b c a := by rw [← orient_cyclic]; exact harea
    exact Or.inr (Or.inl (segment_of_triangle_edge ha
      (Rod.MeshCertificate.triangle_cycle.mp hp) hbc))
  by_cases hca : orient c a (vsmul t e)=0
  · have ha : 0<orient c a b := by rw [orient_cyclic]; exact harea
    exact Or.inr (Or.inr (segment_of_triangle_edge ha
      (Rod.MeshCertificate.triangle_cycle.mp (Rod.MeshCertificate.triangle_cycle.mp hp)) hca))
  have hstrict : 0<orient a b (vsmul t e) ∧ 0<orient b c (vsmul t e) ∧
      0<orient c a (vsmul t e) := by
    exact ⟨lt_of_le_of_ne hh.1 (Ne.symm hab),
      lt_of_le_of_ne hh.2.1 (Ne.symm hbc),lt_of_le_of_ne hh.2.2 (Ne.symm hca)⟩
  obtain ⟨s,hs,hp'⟩ := exists_right_of_open
    ((open_positive_ray a b e).inter
      ((open_positive_ray b c e).inter (open_positive_ray c a e))) hstrict
  exact (hlast s hs (triangle_of_halfplanes harea hp'.1.le hp'.2.1.le hp'.2.2.le)).elim

/-- Any positive point of a ray in a triangle has a last point on an outer
edge. The ray need not start in the strict interior of the triangle. -/
theorem triangle_radial {a b c e : Point} {δ : ℝ}
    (harea : 0<orient a b c) (he : sqNorm e=1) (hδ : 0<δ)
    (hseed : InTriangle a b c (vsmul δ e)) :
    ∃ t : ℝ, δ≤t ∧ TriangleBoundary a b c (vsmul t e) := by
  let S : Set ℝ := {t | 0≤t ∧ InTriangle a b c (vsmul t e)}
  let M : ℝ := max (dot e a) (max (dot e b) (dot e c))
  have hb : BddAbove S := by
    refine ⟨M,?_⟩
    intro t ht
    have h : dot e (vsmul t e) ≤ M := triangle_dot_le ht.2 (le_max_left _ _)
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [dot_ray e he t] at h
    exact h
  have hclosed : IsClosed S := isClosed_Ici.inter (closed_triangle_ray harea e)
  have hseedS : δ∈S := ⟨hδ.le,hseed⟩
  have hg := hclosed.isGreatest_csSup ⟨δ,hseedS⟩ hb
  refine ⟨sSup S,hg.2 hseedS,?_⟩
  apply triangle_last_boundary harea hg.1.2
  intro s hs hp
  have hle := hg.2 (show s∈S from ⟨(hδ.trans_le (hg.2 hseedS)).le.trans hs.le,hp⟩)
  exact (not_lt_of_ge hle) hs

private theorem two_triangles_last_on_first {a b c d e : Point} {t : ℝ}
    (hleft : 0<orient a b c) (hright : 0<orient b a d)
    (hp : InTriangle a b c (vsmul t e))
    (hlast : ∀ s, t<s → ¬
      (InTriangle a b c (vsmul s e) ∨ InTriangle b a d (vsmul s e))) :
    OnSegment b c (vsmul t e) ∨ OnSegment c a (vsmul t e) := by
  have hh := (Rod.InTriangle.halfplanes (hp := hp)) hleft
  by_cases hbc : orient b c (vsmul t e)=0
  · have ha : 0<orient b c a := by rw [← orient_cyclic]; exact hleft
    exact Or.inl (segment_of_triangle_edge ha (Rod.MeshCertificate.triangle_cycle.mp hp) hbc)
  by_cases hca : orient c a (vsmul t e)=0
  · have ha : 0<orient c a b := by rw [orient_cyclic]; exact hleft
    exact Or.inr (segment_of_triangle_edge ha
      (Rod.MeshCertificate.triangle_cycle.mp (Rod.MeshCertificate.triangle_cycle.mp hp)) hca)
  have hbc' : 0<orient b c (vsmul t e) := lt_of_le_of_ne hh.2.1 (Ne.symm hbc)
  have hca' : 0<orient c a (vsmul t e) := lt_of_le_of_ne hh.2.2 (Ne.symm hca)
  by_cases hab : orient a b (vsmul t e)=0
  · obtain ⟨u,hu,hpblend⟩ := segment_of_triangle_edge hleft hp hab
    have hu0 : 0<u := by
      by_contra! hn
      have hz : u=0 := le_antisymm hn hu.1
      have hpB : vsmul t e=b := by simpa [hz,blend] using hpblend
      rw [hpB,orient_first] at hbc'
      exact (lt_irrefl _) hbc'
    have hu1 : u<1 := by
      by_contra! hn
      have hz : u=1 := le_antisymm hu.2 hn
      have hpA : vsmul t e=a := by simpa [hz,blend] using hpblend
      rw [hpA,orient_second] at hca'
      exact (lt_irrefl _) hca'
    have had : 0<orient a d (vsmul t e) := by
      rw [hpblend]
      have hh : orient a d (blend u a b)=(1-u)*orient b a d := by
        dsimp [orient,cross,DiskCovering.Geometry.Basic.vsub,blend]
        ring
      rw [hh]
      exact mul_pos (sub_pos.mpr hu1) hright
    have hdb : 0<orient d b (vsmul t e) := by
      rw [hpblend]
      have hh : orient d b (blend u a b)=u*orient b a d := by
        dsimp [orient,cross,DiskCovering.Geometry.Basic.vsub,blend]
        ring
      rw [hh]
      exact mul_pos hu0 hright
    obtain ⟨s,hs,hplanes⟩ := exists_right_of_open
      ((open_positive_ray b c e).inter ((open_positive_ray c a e).inter
        ((open_positive_ray a d e).inter (open_positive_ray d b e))))
      ⟨hbc',hca',had,hdb⟩
    exfalso
    apply hlast s hs
    by_cases habs : 0≤orient a b (vsmul s e)
    · exact Or.inl (triangle_of_halfplanes hleft habs hplanes.1.le hplanes.2.1.le)
    · exact Or.inr (triangle_of_halfplanes hright
        (by rw [orient_reverse]; linarith) hplanes.2.2.1.le hplanes.2.2.2.le)
  · have hab' : 0<orient a b (vsmul t e) := lt_of_le_of_ne hh.1 (Ne.symm hab)
    obtain ⟨s,hs,hplanes⟩ := exists_right_of_open
      ((open_positive_ray a b e).inter
        ((open_positive_ray b c e).inter (open_positive_ray c a e))) ⟨hab',hbc',hca'⟩
    exact (hlast s hs (Or.inl
      (triangle_of_halfplanes hleft hplanes.1.le hplanes.2.1.le hplanes.2.2.le))).elim

/-- The two third vertices lie on opposite sides of their common edge.
No condition on the other two diagonal orientations is imposed. -/
theorem two_triangles_radial {a b c d e : Point} {δ : ℝ}
    (hleft : 0<orient a b c) (hright : 0<orient b a d)
    (he : sqNorm e=1) (hδ : 0<δ)
    (hseed : InTriangle a b c (vsmul δ e) ∨ InTriangle b a d (vsmul δ e)) :
    ∃ t : ℝ, δ≤t ∧ TwoTriangleBoundary a b c d (vsmul t e) := by
  let S : Set ℝ := {t | 0≤t ∧
    (InTriangle a b c (vsmul t e) ∨ InTriangle b a d (vsmul t e))}
  let M : ℝ := max (max (dot e a) (dot e b)) (max (dot e c) (dot e d))
  have ha : dot e a≤M := (le_max_left _ _).trans (le_max_left _ _)
  have hb : dot e b≤M := (le_max_right _ _).trans (le_max_left _ _)
  have hc : dot e c≤M := (le_max_left _ _).trans (le_max_right _ _)
  have hd : dot e d≤M := (le_max_right _ _).trans (le_max_right _ _)
  have hbounded : BddAbove S := by
    refine ⟨M,?_⟩
    intro s hs
    have hdot : dot e (vsmul s e)≤M := by
      rcases hs.2 with hp | hp
      · exact triangle_dot_le hp ha hb hc
      · exact triangle_dot_le hp hb ha hd
    simpa only [dot_ray e he] using hdot
  have hclosed : IsClosed S := isClosed_Ici.inter
    ((closed_triangle_ray hleft e).union (closed_triangle_ray hright e))
  have hseedS : δ∈S := ⟨hδ.le,hseed⟩
  have hg := hclosed.isGreatest_csSup ⟨δ,hseedS⟩ hbounded
  have hlast (s : ℝ) (hs : sSup S<s) : ¬
      (InTriangle a b c (vsmul s e) ∨ InTriangle b a d (vsmul s e)) := by
    intro hp
    have hle := hg.2 (show s∈S from ⟨(hδ.trans_le (hg.2 hseedS)).le.trans hs.le,hp⟩)
    exact (not_lt_of_ge hle) hs
  refine ⟨sSup S,hg.2 hseedS,?_⟩
  rcases hg.1.2 with hp | hp
  · rcases two_triangles_last_on_first hleft hright hp hlast with hbc | hca
    · exact Or.inr (Or.inl hbc.symm)
    · exact Or.inl hca.symm
  · have hlast' (s : ℝ) (hs : sSup S<s) : ¬
        (InTriangle b a d (vsmul s e) ∨ InTriangle a b c (vsmul s e)) := by
      simpa only [or_comm] using hlast s hs
    rcases two_triangles_last_on_first hright hleft hp hlast' with had | hdb
    · exact Or.inr (Or.inr (Or.inr had.symm))
    · exact Or.inr (Or.inr (Or.inl hdb.symm))

private theorem ray_in_small_disk (e : Point) (he : sqNorm e=1)
    {δ : ℝ} (hδ : 0≤δ) : length (vsmul δ e)≤δ := by
  apply length_le_of_sq_le hδ
  have hsq : sqNorm (vsmul δ e)=δ^2*sqNorm e := by dsimp [sqNorm,vsmul]; ring
  rw [hsq,he,mul_one]

theorem triangle_radial_of_disk {a b c : Point} {δ : ℝ}
    (harea : 0<orient a b c) (hδ : 0<δ)
    (hcore : ∀ p, length p≤δ → InTriangle a b c p) :
    RadialCover [(a,b),(b,c),(c,a)] := by
  intro e he
  obtain ⟨t,ht,hboundary⟩ := triangle_radial harea he hδ
    (hcore _ (ray_in_small_disk e he hδ.le))
  refine ⟨t,hδ.trans_le ht,?_⟩
  rcases hboundary with h | h | h
  · exact ⟨(a,b),by simp,h⟩
  · exact ⟨(b,c),by simp,h⟩
  · exact ⟨(c,a),by simp,h⟩

theorem two_triangles_radial_of_disk {a b c d : Point} {δ : ℝ}
    (hleft : 0<orient a b c) (hright : 0<orient b a d) (hδ : 0<δ)
    (hcore : ∀ p, length p≤δ → InTriangle a b c p ∨ InTriangle b a d p) :
    RadialCover [(a,c),(c,b),(b,d),(d,a)] := by
  intro e he
  obtain ⟨t,ht,hboundary⟩ := two_triangles_radial hleft hright he hδ
    (hcore _ (ray_in_small_disk e he hδ.le))
  refine ⟨t,hδ.trans_le ht,?_⟩
  rcases hboundary with h | h | h | h
  · exact ⟨(a,c),by simp,h⟩
  · exact ⟨(c,b),by simp,h⟩
  · exact ⟨(b,d),by simp,h⟩
  · exact ⟨(d,a),by simp,h⟩

private theorem triangle_subset {a b c u v w p : Point}
    (harea : 0<orient a b c) (hu : InTriangle a b c u)
    (hv : InTriangle a b c v) (hw : InTriangle a b c w)
    (hp : InTriangle u v w p) : InTriangle a b c p := by
  have hu' := (Rod.InTriangle.halfplanes (hp := hu)) harea
  have hv' := (Rod.InTriangle.halfplanes (hp := hv)) harea
  have hw' := (Rod.InTriangle.halfplanes (hp := hw)) harea
  exact triangle_of_halfplanes harea
    ((Rod.InTriangle.orient_nonneg hp) hu'.1 hv'.1 hw'.1)
    ((Rod.InTriangle.orient_nonneg hp) hu'.2.1 hv'.2.1 hw'.2.1)
    ((Rod.InTriangle.orient_nonneg hp) hu'.2.2 hv'.2.2 hw'.2.2)

theorem star_subset_triangle {a b c u p : Point}
    (harea : 0<orient a b c) (hu : InTriangle a b c u)
    (hp : InTriangle u a b p ∨ InTriangle u b c p ∨ InTriangle u c a p) :
    InTriangle a b c p := by
  have hbc : 0≤orient b c a := by rw [← orient_cyclic]; exact harea.le
  have hca : 0≤orient c a b := by rw [orient_cyclic]; exact harea.le
  have ha : InTriangle a b c a := triangle_of_halfplanes harea (by simp) hbc (by simp)
  have hb : InTriangle a b c b := triangle_of_halfplanes harea (by simp) (by simp) hca
  have hc : InTriangle a b c c := triangle_of_halfplanes harea harea.le (by simp) (by simp)
  rcases hp with hp | hp | hp
  · exact triangle_subset harea hu ha hb hp
  · exact triangle_subset harea hu hb hc hp
  · exact triangle_subset harea hu hc ha hp

theorem star_radial_of_disk {a b c u : Point} {δ : ℝ}
    (harea : 0<orient a b c) (hu : InTriangle a b c u) (hδ : 0<δ)
    (hcore : ∀ p, length p≤δ →
      InTriangle u a b p ∨ InTriangle u b c p ∨ InTriangle u c a p) :
    RadialCover [(a,b),(b,c),(c,a)] := by
  apply triangle_radial_of_disk harea hδ
  intro p hp
  exact star_subset_triangle harea hu (hcore p hp)

theorem inTriangle_convex (a b c : Point) :
    Convex ℝ {p : Point | InTriangle a b c p} := by
  intro p hp q hq u v hu hv huv
  obtain ⟨s,hs,hsum,hsx,hsy⟩ := hp
  obtain ⟨t,ht,htsum,htx,hty⟩ := hq
  refine ⟨fun i => u*s i+v*t i,fun i =>
    add_nonneg (mul_nonneg hu (hs i)) (mul_nonneg hv (ht i)),?_,?_,?_⟩
  · simp only [Finset.sum_add_distrib,← Finset.mul_sum,hsum,htsum,mul_one]
    exact huv
  · change (∑ i, (u*s i+v*t i)*(![a,b,c] i).1)=u*p.1+v*q.1
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hsx,htx]
  · change (∑ i, (u*s i+v*t i)*(![a,b,c] i).2)=u*p.2+v*q.2
    simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hsy,hty]

theorem inTriangle_of_mem_convexHull {a b c p : Point}
    (hp : p∈convexHull ℝ ({a,b,c} : Set Point)) : InTriangle a b c p := by
  apply convexHull_min (t := {q : Point | InTriangle a b c q}) ?_
    (inTriangle_convex a b c) hp
  intro q hq
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · refine ⟨![1,0,0],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    all_goals simp [Fin.sum_univ_succ]
  · refine ⟨![0,1,0],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    all_goals simp [Fin.sum_univ_succ]
  · refine ⟨![0,0,1],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    all_goals simp [Fin.sum_univ_succ]

theorem triangle_swap_first {a b c p : Point} :
    InTriangle a b c p ↔ InTriangle b a c p :=
  Rod.MeshCertificate.triangle_reverse.trans Rod.MeshCertificate.triangle_cycle

theorem triangle_radial_of_disk_ne_zero {a b c : Point} {δ : ℝ}
    (harea : orient a b c≠0) (hδ : 0<δ)
    (hcore : ∀ p, length p≤δ → InTriangle a b c p) :
    RadialCover [(a,b),(b,c),(c,a)] := by
  rcases lt_or_gt_of_ne harea with hn | hp
  · have hr : 0<orient c b a := by
      have he : orient c b a = -orient a b c := by dsimp [orient,cross,DiskCovering.Geometry.Basic.vsub]; ring
      rw [he]
      linarith
    have hh := triangle_radial_of_disk hr hδ
      (fun p hp => Rod.MeshCertificate.triangle_reverse.mp (hcore p hp))
    intro e he
    obtain ⟨t,ht,edge,hedge,hseg⟩ := hh e he
    refine ⟨t,ht,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with rfl | rfl | rfl
    · exact ⟨(b,c),by simp,hseg.symm⟩
    · exact ⟨(a,b),by simp,hseg.symm⟩
    · exact ⟨(c,a),by simp,hseg.symm⟩
  · exact triangle_radial_of_disk hp hδ hcore

theorem two_triangles_radial_of_opposite {a b c d : Point} {δ : ℝ}
    (hopposite : orient a b c*orient a b d<0) (hδ : 0<δ)
    (hcore : ∀ p, length p≤δ → InTriangle a b c p ∨ InTriangle b a d p) :
    RadialCover [(a,c),(c,b),(b,d),(d,a)] := by
  have hne : orient a b c≠0 := by intro h; rw [h,zero_mul] at hopposite; linarith
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hd : 0<orient a b d := by
      by_contra! hd
      have := mul_nonneg_of_nonpos_of_nonpos hn.le hd
      linarith
    have hc : 0<orient b a c := by rw [orient_reverse]; linarith
    have hh := two_triangles_radial_of_disk hc hd hδ (fun p hp =>
      (hcore p hp).imp triangle_swap_first.mp triangle_swap_first.mp)
    intro e he
    obtain ⟨t,ht,edge,hedge,hseg⟩ := hh e he
    refine ⟨t,ht,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hedge
    rcases hedge with rfl | rfl | rfl | rfl
    · exact ⟨(c,b),by simp,hseg.symm⟩
    · exact ⟨(a,c),by simp,hseg.symm⟩
    · exact ⟨(d,a),by simp,hseg.symm⟩
    · exact ⟨(b,d),by simp,hseg.symm⟩
  · have hd : orient a b d<0 := by
      by_contra! hd
      have := mul_nonneg hp.le hd
      linarith
    have hd' : 0<orient b a d := by rw [orient_reverse]; linarith
    exact two_triangles_radial_of_disk hp hd' hδ hcore

theorem star_subset_triangle_ne_zero {a b c u p : Point}
    (harea : orient a b c≠0) (hu : InTriangle a b c u)
    (hp : InTriangle u a b p ∨ InTriangle u b c p ∨ InTriangle u c a p) :
    InTriangle a b c p := by
  have hc := inTriangle_convex a b c
  have ha : InTriangle a b c a := inTriangle_of_mem_convexHull
    (subset_convexHull ℝ _ (by simp))
  have hb : InTriangle a b c b := inTriangle_of_mem_convexHull
    (subset_convexHull ℝ _ (by simp))
  have hd : InTriangle a b c c := inTriangle_of_mem_convexHull
    (subset_convexHull ℝ _ (by simp))
  have htrans {v w z : Point} (hv : InTriangle a b c v)
      (hw : InTriangle a b c w) (hz : InTriangle a b c z)
      (h : InTriangle v w z p) : InTriangle a b c p := by
    rcases lt_or_gt_of_ne harea with hn | hp'
    · have hr : 0<orient c b a := by
        have he : orient c b a = -orient a b c := by dsimp [orient,cross,DiskCovering.Geometry.Basic.vsub]; ring
        rw [he]; linarith
      exact Rod.MeshCertificate.triangle_reverse.mpr (triangle_subset hr
        (Rod.MeshCertificate.triangle_reverse.mp hv) (Rod.MeshCertificate.triangle_reverse.mp hw)
        (Rod.MeshCertificate.triangle_reverse.mp hz) h)
    · exact triangle_subset hp' hv hw hz h
  rcases hp with hp | hp | hp
  · exact htrans hu ha hb hp
  · exact htrans hu hb hd hp
  · exact htrans hu hd ha hp

private theorem triangle_segment_exit_pos {a b c p q : Point}
    (harea : 0<orient a b c) (hp : InTriangle a b c p)
    (hq : ¬InTriangle a b c q) :
    ∃ z, OnSegment p q z ∧ TriangleBoundary a b c z := by
  let path : ℝ → Point := fun t => blend (1-t) p q
  have hc (u v : Point) : Continuous (fun t => orient u v (path t)) := by
    dsimp [path,orient,cross,DiskCovering.Geometry.Basic.vsub,blend]
    fun_prop
  have hclosed : IsClosed {t : ℝ | InTriangle a b c (path t)} := by
    have heq : {t : ℝ | InTriangle a b c (path t)} =
        {t | 0≤orient a b (path t)} ∩
          ({t | 0≤orient b c (path t)} ∩ {t | 0≤orient c a (path t)}) := by
      ext t
      exact ⟨fun h => (Rod.InTriangle.halfplanes (hp := h)) harea,
        fun h => triangle_of_halfplanes harea h.1 h.2.1 h.2.2⟩
    rw [heq]
    exact (isClosed_le continuous_const (hc a b)).inter
      ((isClosed_le continuous_const (hc b c)).inter
        (isClosed_le continuous_const (hc c a)))
  let S : Set ℝ := Icc 0 1 ∩ {t | InTriangle a b c (path t)}
  have hz : (0 : ℝ)∈S := by
    refine ⟨⟨le_rfl,by norm_num⟩,?_⟩
    simpa [path,blend] using hp
  have hb : BddAbove S := ⟨1,fun _ ht => ht.1.2⟩
  have hg := (isClosed_Icc.inter hclosed).isGreatest_csSup ⟨0,hz⟩ hb
  let t := sSup S
  have ht0 : 0≤t := hg.1.1.1
  have ht1 : t≤1 := hg.1.1.2
  have htT : InTriangle a b c (path t) := hg.1.2
  have htlt : t<1 := by
    apply lt_of_le_of_ne ht1
    intro he
    apply hq
    simpa [he,path,blend] using htT
  refine ⟨path t,⟨1-t,⟨by linarith,by linarith⟩,rfl⟩,?_⟩
  by_cases hab : orient a b (path t)=0
  · exact Or.inl (segment_of_triangle_edge harea htT hab)
  by_cases hbc : orient b c (path t)=0
  · have harea' : 0<orient b c a := by rw [← orient_cyclic]; exact harea
    exact Or.inr (Or.inl (segment_of_triangle_edge harea'
      (Rod.MeshCertificate.triangle_cycle.mp htT) hbc))
  by_cases hca : orient c a (path t)=0
  · have harea' : 0<orient c a b := by rw [orient_cyclic]; exact harea
    exact Or.inr (Or.inr (segment_of_triangle_edge harea'
      (Rod.MeshCertificate.triangle_cycle.mp (Rod.MeshCertificate.triangle_cycle.mp htT)) hca))
  have hh := (Rod.InTriangle.halfplanes (hp := htT)) harea
  have hs : t<1 ∧ 0<orient a b (path t) ∧ 0<orient b c (path t) ∧
      0<orient c a (path t) := ⟨htlt,lt_of_le_of_ne hh.1 (Ne.symm hab),
        lt_of_le_of_ne hh.2.1 (Ne.symm hbc),lt_of_le_of_ne hh.2.2 (Ne.symm hca)⟩
  have hopen : IsOpen {s : ℝ | s<1 ∧ 0<orient a b (path s) ∧
      0<orient b c (path s) ∧ 0<orient c a (path s)} :=
    isOpen_Iio.inter ((isOpen_lt continuous_const (hc a b)).inter
      ((isOpen_lt continuous_const (hc b c)).inter
        (isOpen_lt continuous_const (hc c a))))
  obtain ⟨s,hts,hs'⟩ := exists_right_of_open hopen hs
  have hsS : s∈S := ⟨⟨ht0.trans hts.le,hs'.1.le⟩,
    triangle_of_halfplanes harea hs'.2.1.le hs'.2.2.1.le hs'.2.2.2.le⟩
  exact (not_lt_of_ge (hg.2 hsS) hts).elim

/-- A segment from a point in a nondegenerate closed triangle to a point
outside it meets one of its three finite boundary segments.  This local
exit lemma includes edge and vertex starting points and uses no winding. -/
theorem triangle_segment_exit {a b c p q : Point}
    (harea : orient a b c≠0) (hp : InTriangle a b c p)
    (hq : ¬InTriangle a b c q) :
    ∃ z, OnSegment p q z ∧ TriangleBoundary a b c z := by
  rcases lt_or_gt_of_ne harea with hn | hpArea
  · have hr : 0<orient c b a := by
      have he : orient c b a = -orient a b c := by dsimp [orient,cross,DiskCovering.Geometry.Basic.vsub]; ring
      rw [he]
      linarith
    obtain ⟨z,hseg,hz⟩ := triangle_segment_exit_pos hr
      (Rod.MeshCertificate.triangle_reverse.mp hp)
      (fun h => hq (Rod.MeshCertificate.triangle_reverse.mpr h))
    refine ⟨z,hseg,?_⟩
    rcases hz with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h.symm)
  · exact triangle_segment_exit_pos hpArea hp hq

end
end DiskCovering.Geometry.Radial.SmallCarrierRadial
