module

public import DiskCovering.N24.Lower.B14.Footprint
meta import DiskCovering.N24.Lower.B14.Footprint

@[expose] public section

namespace DiskCovering.N24.Lower.B14.Footprint
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius comparison_lt_quarter)
open DiskCovering.Geometry.Basic (dot length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem check1 : DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck comparisonQ (24784/100000)=true := by native_decide
private theorem check3 : DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (3*comparisonQ) (82701/100000)=true := by native_decide
private theorem check4 : DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (4*comparisonQ) (1377/1000)=true := by native_decide
private theorem check24 : DiskCovering.Exact.Interval.InverseTrigUpper.asinCheck (24/25) (1288/1000)=true := by native_decide

theorem arc_cap (hR : R≤comparisonRadius) (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i≤789/10000 := by
  have cap := DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound check1 (D.rho_lt.le.trans hR)
  have h := D.boundary.halfArc_le_arcsin D.normalizedCover D.rho_half i
  change Real.pi*(Energy.Analytic.RadialStrictVoronoiCover.arc D) i≤_ at h
  have div : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i≤Real.arcsin D.rho/Real.pi := (le_div_iff₀ Real.pi_pos).mpr (by simpa only [mul_comm] using h)
  have t : Real.arcsin D.rho/Real.pi≤789/10000 := (div_le_iff₀ Real.pi_pos).mpr (by
    norm_num at cap; linarith only [cap,Real.pi_gt_d20])
  exact div.trans t

theorem center_pays (S : Finset (Fin D.B)) (v : Fin D.m)
    (h : Covers D S (D.center v) (3*comparisonRadius)) : (∑ i∈S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) i)≤26325/100000 := by
  have p := pays D (by norm_num [comparisonRadius,comparisonQ]) (by norm_num [comparisonRadius,comparisonQ]) h
  have cap := DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound check3 (x:=3*comparisonRadius) (by norm_num [comparisonRadius])
  apply p.trans ((div_le_iff₀ Real.pi_pos).mpr ?_)
  norm_num at cap
  linarith only [cap,Real.pi_gt_d20]

/-- Every charged owner's entire actual responsibility arc is present in
one of the three vertex disks of this particular original face. -/
def OnFace (f : VoronoiFace D.center) (S : Finset (Fin D.B)) : Prop :=
  ∀ i∈S,∃ v∈f.val,Covers D {i} (D.center v) (3*comparisonRadius)

theorem directly_owned (hR : R≤comparisonRadius) (i : Fin D.B) :
    Covers D {i} (D.center (D.boundary.owner i)) (3*comparisonRadius) := by
  intro k hk t ht
  have eq := Finset.mem_singleton.mp hk
  subst k
  have distance := cell_distance_le D.covering (D.owns_closed_arc i t ht)
  change sqNorm (vsub (boundaryPoint t) (D.center (D.boundary.owner i))) ≤ D.rho ^ 2 at distance
  have l := length_le_of_sq_le D.radius_nonneg distance
  linarith only [l,D.rho_lt.le.trans hR,comparison_lt_quarter,show 0≤comparisonRadius by norm_num [comparisonRadius,comparisonQ]]

theorem of_subset {s t : Finset (Fin D.B)} (incl : s⊆t) {v : Point} {r : ℝ}
    (H : Covers D t v r) : Covers D s v r := fun i hi=>H i (incl hi)

theorem join_face {f : VoronoiFace D.center} {s t : Finset (Fin D.B)} (a : OnFace D f s)
    (b : OnFace D f t) : OnFace D f (s∪t) := by
  intro i hi
  rcases Finset.mem_union.mp hi with lo|lo
  · exact a i lo
  · exact b i lo

theorem paid_vertex {f : VoronoiFace D.center} {s : Finset (Fin D.B)} {v : Fin D.m} (hv : v∈f.val)
    (H : Covers D s (D.center v) (3*comparisonRadius)) : OnFace D f s := by
  intro i hi
  exact ⟨v,hv,of_subset D (Finset.singleton_subset_iff.mpr hi) H⟩

theorem witness_cover (hR : R≤comparisonRadius) {f : VoronoiFace D.center} {s : Finset (Fin D.B)}
    (F : OnFace D f s) : Covers D s (D.witness f) (4*comparisonRadius) := by
  intro i hi t ht
  obtain ⟨v,hv,b⟩ := F i hi
  have p := b i (Finset.mem_singleton_self _) t ht
  have q := D.witness_rod_length f hv
  have tri := length_vsub_triangle (boundaryPoint t) (D.center v) (D.witness f)
  rw [length_vsub_swap (D.center v) (D.witness f)] at tri
  linarith only [tri,p,q,D.rho_lt.le.trans hR]

theorem face_pays (hR : R≤comparisonRadius) {f : VoronoiFace D.center} {s : Finset (Fin D.B)}
    (F : OnFace D f s) : (∑ i∈s,(Energy.Analytic.RadialStrictVoronoiCover.arc D) i)≤439/1000 := by
  have b := pays D (by norm_num [comparisonRadius,comparisonQ]) (by norm_num [comparisonRadius,comparisonQ])
    (witness_cover D hR F)
  have H := DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound check4 (x:=4*comparisonRadius) (by norm_num [comparisonRadius])
  apply b.trans ((div_le_iff₀ Real.pi_pos).mpr ?_)
  norm_num at H
  linarith only [H,Real.pi_gt_d20]

/-- With an owner on the face, its shared witness has distance at least
1-2U from the origin. A Pythagorean (7,24,25) circle contains its actual
unit-circle footprint and charges it less than 0.411 turn. -/
private theorem radial_shift {q p : Point} (hq : sqNorm q=1)
    (hd : 1-2*comparisonRadius≤length p) (near : length (vsub q p)≤4*comparisonRadius) :
    length (vsub q (vsmul ((7/25)/length p) p))≤24/25 := by
  let u := comparisonRadius
  let d := length p
  have d0 : 0<d := by dsimp [u,d] at *; norm_num [comparisonRadius,comparisonQ] at hd; linarith
  let x := (7/25)/d
  have xd : x*d=7/25 := div_mul_cancel₀ _ d0.ne'
  have pos : 0≤x := div_nonneg (by norm_num) d0.le
  have ds : d^2=sqNorm p := length_sq p
  have h1 : sqDist q p=1+d^2-2*dot q p := by
    rw [ds,←hq]; dsimp [sqDist,sqNorm,dot]; ring
  have h2 : sqDist q (vsmul x p)=1+(x*d)^2-2*x*dot q p := by
    rw [mul_pow,ds,←hq]; dsimp [sqDist,sqNorm,dot,vsmul]; ring
  have uq : (1-2*u)^2+1-(4*u)^2-2*(7/25)*(1-2*u)≥0 := by norm_num [u,comparisonRadius,comparisonQ]
  have uv : 0≤d+(1-2*u)-2*(7/25) := by
    change 1-2*u≤d at hd
    norm_num [u,comparisonRadius,comparisonQ] at hd ⊢; linarith
  have pr := mul_nonneg (sub_nonneg.mpr hd) uv
  have qsq := (sq_le_sq₀ (length_nonneg _) ((length_nonneg _).trans near)).mpr near
  rw [length_sq] at qsq
  change sqDist q p≤(4*u)^2 at qsq
  have dot_lo : (7/25)*d≤dot q p := by nlinarith only [h1,qsq,uq,pr]
  have paid := mul_le_mul_of_nonneg_left dot_lo pos
  rw [xd] at h2
  have fix : x*((7/25)*d)=(7/25)^2 := by rw [show x*((7/25)*d)=(7/25)*(x*d) by ring,xd]; ring
  rw [fix] at paid
  apply length_le_of_sq_le (by norm_num)
  change sqDist q (vsmul x p)≤(24/25)^2
  nlinarith only [h2,paid]

theorem marked_pays (hR : R≤comparisonRadius) {f : VoronoiFace D.center} {s : Finset (Fin D.B)}
    (F : OnFace D f s) {j : Fin D.B} (mark : D.boundary.owner j∈f.val) :
    (∑ i∈s,(Energy.Analytic.RadialStrictVoronoiCover.arc D) i)≤411/1000 := by
  let p := D.witness f
  have far := boundary_center_far D.covering (D.boundary.owner_boundary j)
  have tri := length_vsub_triangle (D.center (D.boundary.owner j)) p (0,0)
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (D.center (D.boundary.owner j)) p] at tri
  have rod := D.witness_rod_length f mark
  have d : 1-2*comparisonRadius≤length p := by linarith only [tri,rod,far,D.rho_lt.le.trans hR]
  have cov : Covers D s (vsmul ((7/25)/length p) p) (24/25) := by
    intro i hi t ht
    exact radial_shift (boundaryPoint_sqNorm t) d (witness_cover D hR F i hi t ht)
  have h := pays D (by norm_num) (by norm_num) cov
  have H := DiskCovering.Exact.Interval.InverseTrigUpper.asin_sound check24 (x:=24/25) (by norm_num)
  apply h.trans ((div_le_iff₀ Real.pi_pos).mpr ?_)
  norm_num at H; linarith only [H,Real.pi_gt_d20]

private theorem resource (hR : R≤comparisonRadius) (hb : D.B=14) (s : Finset (Fin D.B)) :
    1-(14-(s.card:ℝ))*(789/10000)≤∑ i∈s,(Energy.Analytic.RadialStrictVoronoiCover.arc D) i := by
  have h := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower D.boundary) s (fun i _=>arc_cap D hR i)
  change 1-((D.B:ℝ)-(s.card:ℝ))*_≤_ at h
  have count : (D.B : ℝ) = 14 := by exact_mod_cast hb
  simpa only [count, Energy.Analytic.RadialStrictVoronoiCover.arc, Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare] using h

theorem no_face_seven (hR : R≤comparisonRadius) (hb : D.B=14)
    {f : VoronoiFace D.center} {s : Finset (Fin D.B)} (F : OnFace D f s) : s.card≤6 := by
  by_contra! ge
  have ge' : 7≤(s.card:ℝ) := by exact_mod_cast ge
  linarith only [face_pays D hR F,resource D hR hb s,ge']

private theorem two_quotas (hR : R≤comparisonRadius) (hb : D.B=14)
    (s t : Finset (Fin D.B)) (dis : Disjoint s t) {p q : ℝ}
    (a : (∑ i∈s,(Energy.Analytic.RadialStrictVoronoiCover.arc D) i)≤p) (b : (∑ i∈t,(Energy.Analytic.RadialStrictVoronoiCover.arc D) i)≤q) :
    1-(14-((s.card:ℝ)+(t.card:ℝ)))*(789/10000)≤p+q := by
  have r := resource D hR hb (s∪t)
  rw [Finset.sum_union dis,Finset.card_union_of_disjoint dis,Nat.cast_add] at r
  exact r.trans (add_le_add a b)

theorem two_four_intersect (hR : R≤comparisonRadius) (hb : D.B=14)
    {s t : Finset (Fin D.B)} {a b : Fin D.m} (hs : s.card=4) (ht : t.card=4)
    (u : Covers D s (D.center a) (3*comparisonRadius)) (v : Covers D t (D.center b) (3*comparisonRadius)) :
    ¬Disjoint s t := by
  intro dis
  have h := two_quotas D hR hb s t dis (center_pays D s a u) (center_pays D t b v)
  norm_num [hs,ht] at h

theorem six_four_intersect (hR : R≤comparisonRadius) (hb : D.B=14)
    {s t : Finset (Fin D.B)} {a : VoronoiFace D.center} {b : Fin D.m} {j : Fin D.B}
    (hs : s.card=6) (ht : t.card=4) (mark : D.boundary.owner j∈a.val)
    (u : OnFace D a s) (v : Covers D t (D.center b) (3*comparisonRadius)) : ¬Disjoint s t := by
  intro dis
  have h := two_quotas D hR hb s t dis (marked_pays D hR u mark) (center_pays D t b v)
  norm_num [hs,ht] at h

theorem two_six_intersect (hR : R≤comparisonRadius) (hb : D.B=14)
    {s t : Finset (Fin D.B)} {a b : VoronoiFace D.center} {i j : Fin D.B}
    (hs : s.card=6) (ht : t.card=6) (ma : D.boundary.owner i∈a.val) (mb : D.boundary.owner j∈b.val)
    (u : OnFace D a s) (v : OnFace D b t) : ¬Disjoint s t := by
  intro dis
  have h := two_quotas D hR hb s t dis (marked_pays D hR u ma) (marked_pays D hR v mb)
  norm_num [hs,ht] at h

end
end DiskCovering.N24.Lower.B14.Footprint
