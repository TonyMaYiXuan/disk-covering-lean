module

public import DiskCovering.N20.Lower.Classification.TriangleFilling

@[expose] public section

/-! A real filling of an empty three-edge circuit is a single actual face.
The key containment argument uses positive angular contributions and dense
generic probes. It does not import a Jordan theorem or assume that the
supplied collection of faces already fills the geometric triangle. -/

namespace DiskCovering.N20.Lower.Classification.TriangleRegion
open Geometry.Basic (InTriangle PreparedCover blend cross vsub)
open Geometry.Rod (orient orient_sum triangle_of_halfplanes)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle SupportedCycle.AngularStep SupportedCycle.DirectionCover DiskCovering.N20.Lower.Classification.IrredundantTriangles
open scoped BigOperators
noncomputable section

private theorem orient_translate (a b x : Point) :
    orient a b x=cross (vsub a x) (vsub b x) := by
  unfold orient cross vsub
  ring

theorem triangleWeight_zero_outside {m : ℕ} {centers : Fin m → Point}
    {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (harea : 0 < orient (centers a) (centers b) (centers c))
    {x : Point} (hx : SupportedCycle.GenericProbe.Generic centers x)
    (hout : ¬ InTriangle (centers a) (centers b) (centers c) x) :
    triangleWeight (vsub (centers a) x) (vsub (centers b) x)
      (vsub (centers c) x)=0 := by
  apply triangleWeight_zero_of_mixed (hx.cross_sub_ne hab)
    (hx.cross_sub_ne hbc) (hx.cross_sub_ne hac.symm)
  · rintro ⟨ha,hb,hc⟩
    apply hout
    apply triangle_of_halfplanes harea
    · rw [orient_translate]; exact ha.le
    · rw [orient_translate]; exact hb.le
    · rw [orient_translate]; exact hc.le
  · rintro ⟨ha,hb,hc⟩
    have hs := orient_sum (centers a) (centers b) (centers c) x
    rw [orient_translate (centers b) (centers c) x,
      orient_translate (centers c) (centers a) x,
      orient_translate (centers a) (centers b) x] at hs
    linarith

theorem triangle_boundary_angle {m : ℕ} (centers : Fin m → Point)
    {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (x : Point) :
    (∑ e ∈ ({(a,b),(b,c),(c,a)} : Finset (Fin m × Fin m)),
      atPoint (centers e.1) (centers e.2) x)=
      triangleWeight (vsub (centers a) x) (vsub (centers b) x)
        (vsub (centers c) x) := by
  classical
  have h01 : (a,b) ≠ (b,c) := fun h => hab (congrArg Prod.fst h)
  have h02 : (a,b) ≠ (c,a) := fun h => hac (congrArg Prod.fst h)
  have h12 : (b,c) ≠ (c,a) := fun h => hbc (congrArg Prod.fst h)
  simp [h01,h02,h12,atPoint,triangleWeight,add_assoc]

theorem triangle_reverse_boundary_angle {m : ℕ} (centers : Fin m → Point)
    {a b c : Fin m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (x : Point) :
    (∑ e ∈ ({(b,a),(c,b),(a,c)} : Finset (Fin m × Fin m)),
      atPoint (centers e.1) (centers e.2) x)=
      -triangleWeight (vsub (centers a) x) (vsub (centers b) x)
        (vsub (centers c) x) := by
  classical
  have h01 : (b,a) ≠ (c,b) := fun h => hbc (congrArg Prod.fst h)
  have h02 : (b,a) ≠ (a,c) := fun h => hab (congrArg Prod.fst h).symm
  have h12 : (c,b) ≠ (a,c) := fun h => hac (congrArg Prod.fst h).symm
  have hs : (∑ e ∈ ({(b,a),(c,b),(a,c)} : Finset (Fin m × Fin m)),
      atPoint (centers e.1) (centers e.2) x)=
      atPoint (centers b) (centers a) x+atPoint (centers c) (centers b) x+
        atPoint (centers a) (centers c) x := by simp [h01,h02,h12,add_assoc]
  rw [hs,atPoint_swap (centers a) (centers b),
    atPoint_swap (centers b) (centers c),atPoint_swap (centers c) (centers a)]
  unfold atPoint triangleWeight
  ring

variable {N : ℕ} {ρ : ℝ} (C : PreparedCover N ρ)

theorem sideAngle_zero_outside (S : Finset (ActualFace C.center))
    {a b c : Fin C.m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (harea : 0 < orient (C.center a) (C.center b) (C.center c))
    (hboundary : DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S={(a,b),(b,c),(c,a)} ∨
      DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S={(b,a),(c,b),(a,c)})
    {x : Point} (hx : SupportedCycle.GenericProbe.Generic C.center x)
    (hout : ¬ InTriangle (C.center a) (C.center b) (C.center c) x) :
    sideAngle C S x=0 := by
  have hz := triangleWeight_zero_outside hab hbc hac harea hx hout
  rcases hboundary with h | h
  · rw [sideAngle,h,triangle_boundary_angle C.center hab hbc hac,hz]
  · rw [sideAngle,h,triangle_reverse_boundary_angle C.center hab hbc hac,hz,neg_zero]

theorem faceAngle_full_of_region (f : ActualFace C.center) {x : Point}
    (hx : SupportedCycle.GenericProbe.Generic C.center x) (hxf : x ∈ faceRegion f) :
    faceAngle f x=2*Real.pi := by
  have h := f.positive_labels
  rw [faceAngle_triangle]
  exact triangleWeight_of_contains_origin (positive_face_translated_area C f x)
    (triangle_sub_point hxf) (hx.cross_sub_ne h.1)
    (hx.cross_sub_ne h.2.1) (hx.cross_sub_ne h.2.2.1.symm)

/-- Positivity rules out a selected face above any generic point where
the actual reduced boundary has angular weight zero. -/
theorem generic_face_in_triangle (S : Finset (ActualFace C.center))
    {a b c : Fin C.m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (harea : 0 < orient (C.center a) (C.center b) (C.center c))
    (hboundary : DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S={(a,b),(b,c),(c,a)} ∨
      DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S={(b,a),(c,b),(a,c)})
    {f : ActualFace C.center} (hf : f ∈ S) {x : Point}
    (hx : SupportedCycle.GenericProbe.Generic C.center x) (hxf : x ∈ faceRegion f) :
    InTriangle (C.center a) (C.center b) (C.center c) x := by
  by_contra hn
  have hs := Finset.single_le_sum (s := S) (fun g _ => faceAngle_nonneg C g hx) hf
  rw [faceAngle_full_of_region C f hx hxf,← sideAngle_faces,
    sideAngle_zero_outside C S hab hbc hac harea hboundary hx hn] at hs
  linarith [Real.pi_pos]

/-- Density inside a real, nondegenerate triangle. Starting at any of its
closed points, first move a positive amount towards its centroid. This
gives a strict interior point while preserving a violated open halfplane;
then the common finite-line avoidance theorem supplies the generic probe. -/
theorem generic_triangle_probe_in_negative_halfplane
    {a b c p u v : Point} (harea : 0 < orient a b c)
    (hp : InTriangle a b c p) (hneg : orient u v p < 0) :
    ∃ x : Point,SupportedCycle.GenericProbe.Generic C.center x ∧
      InTriangle a b c x ∧ orient u v x < 0 := by
  let q : Point := ((a.1+b.1+c.1)/3,(a.2+b.2+c.2)/3)
  have hqa : orient a b q=orient a b c/3 := by dsimp [q,orient,cross,vsub]; ring
  have hqb : orient b c q=orient a b c/3 := by dsimp [q,orient,cross,vsub]; ring
  have hqc : orient c a q=orient a b c/3 := by dsimp [q,orient,cross,vsub]; ring
  let L := orient u v p
  let H := |orient u v q|+|L|+1
  have hH : 0 < H := by dsimp [H]; positivity
  let ε := min (1/2 : ℝ) (-L/(2*H))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos (by exact neg_pos.mpr hneg) (by positivity))
  have hεhalf : ε ≤ 1/2 := min_le_left _ _
  have hεratio : ε ≤ -L/(2*H) := min_le_right _ _
  have hεH : ε*H ≤ -L/2 := by
    have hh := (le_div_iff₀ (show 0 < 2*H by positivity)).1 hεratio
    nlinarith
  let z := blend (1-ε) p q
  have hzorient (d e : Point) : orient d e z=(1-ε)*orient d e p+ε*orient d e q := by
    dsimp [z,blend,orient,cross,vsub]
    ring
  obtain ⟨hpa,hpb,hpc⟩ := (Geometry.Rod.InTriangle.halfplanes (hp := hp)) harea
  have hpositive : 0 < orient a b z ∧ 0 < orient b c z ∧ 0 < orient c a z := by
    refine ⟨?_,?_,?_⟩
    · rw [hzorient,hqa]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hpa)
        (mul_pos hε (div_pos harea (by norm_num)))
    · rw [hzorient,hqb]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hpb)
        (mul_pos hε (div_pos harea (by norm_num)))
    · rw [hzorient,hqc]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hpc)
        (mul_pos hε (div_pos harea (by norm_num)))
  have hzneg : orient u v z < 0 := by
    have hb : orient u v q-L ≤ H := by
      dsimp [H]
      linarith [le_abs_self (orient u v q),neg_le_abs L]
    have hm := mul_le_mul_of_nonneg_left hb hε.le
    rw [hzorient]
    change (1-ε)*L+ε*orient u v q < 0
    nlinarith
  let U : Set Point :=
    (({x | 0 < orient a b x} ∩ {x | 0 < orient b c x}) ∩
      {x | 0 < orient c a x}) ∩ {x | orient u v x < 0}
  have hU : IsOpen U := by
    exact (((isOpen_lt continuous_const (by fun_prop [orient,cross,vsub])).inter
      (isOpen_lt continuous_const (by fun_prop [orient,cross,vsub]))).inter
      (isOpen_lt continuous_const (by fun_prop [orient,cross,vsub]))).inter
      (isOpen_lt (by fun_prop [orient,cross,vsub]) continuous_const)
  have hzU : z ∈ U := ⟨⟨⟨hpositive.1,hpositive.2.1⟩,hpositive.2.2⟩,hzneg⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzU)
  obtain ⟨x,hx,hy,hgeneric⟩ := generic_probe_near C.center C.general_position.injective z hδ
  have hxball : x ∈ Metric.ball z δ := by
    change max (dist x.1 z.1) (dist x.2 z.2)<δ
    simpa only [Real.dist_eq] using max_lt_iff.mpr ⟨hx,hy⟩
  have hxU := hball hxball
  exact ⟨x,hgeneric,triangle_of_halfplanes harea hxU.1.1.1.le hxU.1.1.2.le hxU.1.2.le,hxU.2⟩

theorem faceRegion_halfplane (f : ActualFace C.center) (u v : Point)
    (hg : ∀ x,SupportedCycle.GenericProbe.Generic C.center x → x ∈ faceRegion f → 0 ≤ orient u v x) :
    ∀ p,p ∈ faceRegion f → 0 ≤ orient u v p := by
  intro p hp
  by_contra hn
  obtain ⟨x,hx,hxf,hnegative⟩ := generic_triangle_probe_in_negative_halfplane C
    (f.positive_orientation C.general_position.no_three) hp (lt_of_not_ge hn)
  exact not_lt_of_ge (hg x hx hxf) hnegative

/-- Actual oriented cancellation, plus positivity of all actual faces,
forces the entire selected filling into the closed geometric triangle. -/
theorem faceRegion_subset_triangle (S : Finset (ActualFace C.center))
    {a b c : Fin C.m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (harea : 0 < orient (C.center a) (C.center b) (C.center c))
    (hboundary : DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S={(a,b),(b,c),(c,a)} ∨
      DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S={(b,a),(c,b),(a,c)})
    {f : ActualFace C.center} (hf : f ∈ S) {p : Point} (hp : p ∈ faceRegion f) :
    InTriangle (C.center a) (C.center b) (C.center c) p := by
  have hgeneric (x : Point) (hx : SupportedCycle.GenericProbe.Generic C.center x)
      (hxf : x ∈ faceRegion f) :=
    (Geometry.Rod.InTriangle.halfplanes (hp := (generic_face_in_triangle C S hab hbc hac harea hboundary hf hx hxf))) harea
  apply triangle_of_halfplanes harea
  · exact faceRegion_halfplane C f (C.center a) (C.center b)
      (fun x hx hxf => (hgeneric x hx hxf).1) p hp
  · exact faceRegion_halfplane C f (C.center b) (C.center c)
      (fun x hx hxf => (hgeneric x hx hxf).2.1) p hp
  · exact faceRegion_halfplane C f (C.center c) (C.center a)
      (fun x hx hxf => (hgeneric x hx hxf).2.2) p hp

private theorem triangle_vertex_mem {a b c : Point} :
    InTriangle a b c a ∧ InTriangle a b c b ∧ InTriangle a b c c := by
  constructor
  · refine ⟨![1,0,0],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    all_goals simp [Fin.sum_univ_succ]
  · constructor
    · refine ⟨![0,1,0],?_,?_,?_,?_⟩
      · intro i; fin_cases i <;> norm_num
      all_goals simp [Fin.sum_univ_succ]
    · refine ⟨![0,0,1],?_,?_,?_,?_⟩
      · intro i; fin_cases i <;> norm_num
      all_goals simp [Fin.sum_univ_succ]

theorem site_in_closed_empty_triangle {a b c p : Fin C.m}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (harea : 0 < orient (C.center a) (C.center b) (C.center c))
    (hempty : triangleInside C.center a b c=∅)
    (hp : InTriangle (C.center a) (C.center b) (C.center c) (C.center p)) :
    p ∈ ({a,b,c} : Finset (Fin C.m)) := by
  classical
  by_contra hn
  have hpa : p ≠ a := fun h => hn (by simp [h])
  have hpb : p ≠ b := fun h => hn (by simp [h])
  have hpc : p ≠ c := fun h => hn (by simp [h])
  obtain ⟨ha,hb,hc⟩ := (Geometry.Rod.InTriangle.halfplanes (hp := hp)) harea
  have hza : orient (C.center a) (C.center b) (C.center p) ≠ 0 :=
    C.general_position.no_three a b p hab hpb.symm hpa.symm
  have hzb : orient (C.center b) (C.center c) (C.center p) ≠ 0 :=
    C.general_position.no_three b c p hbc hpc.symm hpb.symm
  have hzc : orient (C.center c) (C.center a) (C.center p) ≠ 0 :=
    C.general_position.no_three c a p hac.symm hpa.symm hpc.symm
  have hpin : p ∈ triangleInside C.center a b c :=
    mem_triangleInside.mpr ⟨lt_of_le_of_ne ha hza.symm,
      lt_of_le_of_ne hb hzb.symm,lt_of_le_of_ne hc hzc.symm⟩
  simp [hempty] at hpin

/-- A complete actual filling with no enclosed site must consist of the
three boundary sites themselves. This turns an empty actual three-cycle
into a genuine Voronoi face rather than an abstract triangle record. -/
theorem exists_actual_face_of_empty_triangle (S : Finset (ActualFace C.center))
    {a b c : Fin C.m} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (harea : 0 < orient (C.center a) (C.center b) (C.center c))
    (hboundary : DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S={(a,b),(b,c),(c,a)} ∨
      DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S={(b,a),(c,b),(a,c)})
    (hempty : triangleInside C.center a b c=∅) :
    ∃ f : ActualFace C.center,f.val={a,b,c} := by
  classical
  have hS : S.Nonempty := by
    by_contra hn
    have hSzero : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hboundaryZero : DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S=∅ := by
      simp [hSzero,DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary,DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedEdges]
    rcases hboundary with h | h
    · have hm : (a,b) ∈ DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S := by rw [h]; simp
      simp [hboundaryZero] at hm
    · have hm : (b,a) ∈ DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary S := by rw [h]; simp
      simp [hboundaryZero] at hm
  obtain ⟨f,hf⟩ := hS
  have hlabels := f.positive_labels
  have hvertices : ∀ p ∈ f.val,C.center p ∈ faceRegion f := by
    intro p hp
    have hfval : f.val={f.labels 0,f.positiveSecond,f.positiveThird} :=
      f.eq_three_members hlabels.1 hlabels.2.2.1 hlabels.2.1
        hlabels.2.2.2.1 hlabels.2.2.2.2.1 hlabels.2.2.2.2.2
    rw [hfval] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact triangle_vertex_mem.1
    · exact triangle_vertex_mem.2.1
    · exact triangle_vertex_mem.2.2
  have hsub : f.val ⊆ ({a,b,c} : Finset (Fin C.m)) := by
    intro p hp
    exact site_in_closed_empty_triangle C hab hbc hac harea hempty
      (faceRegion_subset_triangle C S hab hbc hac harea hboundary hf (hvertices p hp))
  have hcard : ({a,b,c} : Finset (Fin C.m)).card ≤ f.val.card := by
    rw [f.card]
    simp [hab,hbc,hac]
  exact ⟨f,Finset.eq_of_subset_of_card_le hsub hcard⟩

end
end DiskCovering.N20.Lower.Classification.TriangleRegion

namespace DiskCovering.N20.Lower.Classification.IrredundantTriangles
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle DiskCovering.N20.Lower.Classification.TriangleRegion
noncomputable section

private theorem adjacent_symm {m : ℕ} {centers : Fin m → Point} {i j : Fin m}
    (h : VoronoiAdjacent centers i j) : VoronoiAdjacent centers j i := by
  obtain ⟨hne,q,hqi,hqj⟩ := h
  exact ⟨hne.symm,q,hqj,hqi⟩

/-- Every three-clique of the actual irredundant prepared covering is an
actual Voronoi face. Empty-circle geometry, the full actual F₂ filling,
outer links, and the private-point contradiction are all discharged. -/
theorem actual_three_clique_face {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper)
    (a b c : Fin D.prepared.m)
    (hab : VoronoiAdjacent D.prepared.center a b)
    (hbc : VoronoiAdjacent D.prepared.center b c)
    (hca : VoronoiAdjacent D.prepared.center c a) :
    ∃ f : D.prepared.Face,f.val={a,b,c} := by
  classical
  let C := D.prepared.toPreparedCover
  have harea : orient (C.center a) (C.center b) (C.center c) ≠ 0 :=
    C.general_position.no_three a b c hab.1 hbc.1 hca.1.symm
  by_cases hpositive : 0 < orient (C.center a) (C.center b) (C.center c)
  · exact exists_actual_face_of_empty_triangle C
      (triangleRing C a b c hab hbc hca).filling hab.1 hbc.1 hca.1.symm
      hpositive (triangleRing_boundary C a b c hab hbc hca)
      (actual_three_clique_inside_empty D hRU a b c hab hbc hca)
  · have hnegative : orient (C.center a) (C.center b) (C.center c) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpositive) harea
    have hswap : 0 < orient (C.center a) (C.center c) (C.center b) := by
      have he : orient (C.center a) (C.center c) (C.center b)=
          -orient (C.center a) (C.center b) (C.center c) := by
        unfold orient cross vsub
        ring
      rw [he]
      linarith
    have hac := adjacent_symm hca
    have hcb := adjacent_symm hbc
    have hba := adjacent_symm hab
    obtain ⟨f,hf⟩ := exists_actual_face_of_empty_triangle C
      (triangleRing C a c b hac hcb hba).filling hac.1 hcb.1 hba.1.symm
      hswap (triangleRing_boundary C a c b hac hcb hba)
      (actual_three_clique_inside_empty D hRU a c b hac hcb hba)
    refine ⟨f,?_⟩
    rw [hf]
    ext i
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto

theorem actual_three_clique_mem_faces {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper)
    (a b c : Fin D.prepared.m)
    (hab : VoronoiAdjacent D.prepared.center a b)
    (hbc : VoronoiAdjacent D.prepared.center b c)
    (hca : VoronoiAdjacent D.prepared.center c a) :
    ({a,b,c} : Finset (Fin D.prepared.m)) ∈ voronoiFaces D.prepared.center := by
  obtain ⟨f,hf⟩ := actual_three_clique_face D hRU a b c hab hbc hca
  rw [← hf]
  exact f.property

end
end DiskCovering.N20.Lower.Classification.IrredundantTriangles
