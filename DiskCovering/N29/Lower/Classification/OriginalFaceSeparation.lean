module

public import DiskCovering.N29.Lower.Classification.OriginalPolygon
public import DiskCovering.Geometry.Basic.AffineTriangle

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Rod (orient)
open Geometry.Basic (InTriangle cross)
open Geometry.Radial (sqDist_swap)
open Set Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Basic.PlaneTriangleTopology
open scoped Classical BigOperators
noncomputable section

private def faceRadiusSq {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) :=
  sqDist f.witness (c (f.labels 0))

private def powerDiff {n : ℕ} {c : Fin n → Point} (f g : VoronoiFace c) (p : Point) :=
  Geometry.Basic.AffineTriangle.gap f.witness g.witness p - faceRadiusSq f + faceRadiusSq g

private theorem circle_order {n : ℕ} {c : Fin n → Point} {r : ℝ} (N : NormalizedCover c r)
    (f : VoronoiFace c) (i : Fin n) :
    faceRadiusSq f ≤ sqDist (c i) f.witness ∧
    (sqDist (c i) f.witness = faceRadiusSq f ↔ i ∈ f.val) := by
  have h := f.witness_mem N.no_three_collinear _ (f.labels_mem 0)
  rw [sqDist_swap (c i) f.witness]
  refine ⟨h.2 i,?_,?_⟩
  · intro he
    apply (f.owners_iff N.no_three_collinear N.no_four_cocircular N.no_boundary_circumcenter i).mp
    exact ⟨h.1,fun j => he.trans_le (h.2 j)⟩
  · intro hi
    exact le_antisymm ((f.witness_mem N.no_three_collinear _ hi).2 _) (h.2 i)

def strictFace {n : ℕ} (d : Fin n → Point) (t : LabelTriple n) :=
  strictTriangle (d t.1) (d t.2.1) (d t.2.2)

/-- Strictly inside a GP face its lifted affine power lies strictly below
that of any different face, even when the two share an edge. -/
private theorem face_preference {n : ℕ} {d : Fin n → Point} {r : ℝ} (N : NormalizedCover d r)
    (f g : VoronoiFace d) (fg : f ≠ g) (t : LabelTriple n)
    (vertices : ({t.1,t.2.1,t.2.2}:Finset (Fin n))=f.val)
    {p : Point} (inside : p ∈ strictFace d t) : powerDiff f g p < 0 := by
  let idx : Fin 3 → Fin n := ![t.1,t.2.1,t.2.2]
  have eqs : (fun k => d (idx k)) = ![d t.1,d t.2.1,d t.2.2] := by
    funext k; fin_cases k <;> rfl
  have range : Finset.univ.image idx=f.val := by
    rw [←vertices]
    simp [idx,Fin.univ_succ]
  obtain ⟨wa,wpos,ws,wx,wy⟩ := Geometry.Rod.TriangleWitnessContainment.positive_barycentric_of_cross
    (a:=d t.1) (b:=d t.2.1) (c:=d t.2.2) (v:=p)
    (by simpa only [translated_edge_cross] using inside.1)
    (by simpa only [translated_edge_cross] using inside.2.1)
    (by simpa only [translated_edge_cross] using inside.2.2)
  have aff : powerDiff f g p=∑ i,wa i*powerDiff f g (d (idx i)) := by
    have lin := Geometry.Basic.AffineTriangle.gap_barycentric (s:=f.witness) (z:=g.witness) wa ws wx wy
    rw [←eqs] at lin
    unfold powerDiff
    simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,ws,one_mul]
    rw [lin]
  have mem (i : Fin 3) : idx i∈f.val := range ▸ Finset.mem_image_of_mem idx (Finset.mem_univ i)
  have nonpos (i : Fin 3) : powerDiff f g (d (idx i)) ≤ 0 := by
    have hf := (circle_order N f _).2.mpr (mem i)
    have hg := (circle_order N g (idx i)).1
    dsimp [powerDiff,Geometry.Basic.AffineTriangle.gap]; linarith only [hf,hg]
  have bad : ¬ f.val ⊆ g.val := by
    intro hs
    exact fg (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [f.card,g.card])))
  obtain ⟨j,hjf,hjg⟩ := Finset.not_subset.mp bad
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (range.symm ▸ hjf)
  have hf := (circle_order N f j).2.mpr hjf
  have hg := lt_of_le_of_ne (circle_order N g j).1 (fun he => hjg ((circle_order N g j).2.mp he.symm))
  have neg : powerDiff f g (d (idx k)) < 0 := by
    rw [hk]; dsimp [powerDiff,Geometry.Basic.AffineTriangle.gap]; linarith only [hf,hg]
  rw [aff]
  have one := Finset.single_le_sum (f:=fun i => -(wa i*powerDiff f g (d (idx i))))
    (fun i _ => neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (wpos i).le (nonpos i))) (Finset.mem_univ k)
  rw [Finset.sum_neg_distrib] at one
  linarith only [one,mul_neg_of_pos_of_neg (wpos k) neg]

theorem Recurs.separate_faces {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} (R : Recurs d mark r K) (a : Orientation K)
    {f g : ↥K.1} (fg : f≠g) :
    Disjoint (strictTriangle (d (a.val f).1) (d (a.val f).2.1) (d (a.val f).2.2))
      (strictTriangle (d (a.val g).1) (d (a.val g).2.1) (d (a.val g).2.2)) := by
  apply Set.disjoint_left.mpr
  intro p h1 h2
  have op (t : LabelTriple n) : IsOpen {c : Fin n → Point | p ∈ strictFace c t} := by
    change IsOpen ({c : Fin n → Point | 0<orient (c t.1) (c t.2.1) p} ∩
      ({c | 0<orient (c t.2.1) (c t.2.2) p} ∩ {c | 0<orient (c t.2.2) (c t.1) p}))
    exact (isOpen_lt continuous_const (by fun_prop [orient,cross,Geometry.Basic.vsub])).inter
      ((isOpen_lt continuous_const (by fun_prop [orient,cross,Geometry.Basic.vsub])).inter
        (isOpen_lt continuous_const (by fun_prop [orient,cross,Geometry.Basic.vsub])))
  have hy := R.at_original ((op (a.val f)).inter (op (a.val g))).isClosed_compl (by
    intro c C ε hc hh hF hB ⟨hf,hg⟩
    let A : VoronoiFace c := ⟨f.val,hF.symm ▸ f.property⟩
    let B : VoronoiFace c := ⟨g.val,hF.symm ▸ g.property⟩
    have ne : A≠B := fun he => fg (Subtype.ext (congrArg (fun F : VoronoiFace c => F.val) he))
    have h := face_preference hc.normalized A B ne (a.val f) (a.property.1 f).1 hf
    have k := face_preference hc.normalized B A ne.symm (a.val g) (a.property.1 g).1 hg
    dsimp only [powerDiff,Geometry.Basic.AffineTriangle.gap] at h k; linarith)
  exact hy ⟨h1,h2⟩

theorem Recurs.winding_count {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {K : DiagramLabels n} (R : Recurs d mark r K) (a : Orientation K)
    (pos : ∀ f,0<tripleArea d (a.val f)) {p : Point} (off : OffSiteLines d p) :
    (∑ e ∈ K.2,edgeTurn d p e) = if p∈⋃ f,physicalTriangle d (a.val f) then 2*Real.pi else 0 := by
  have strict {f : ↥K.1} (hp : p∈physicalTriangle d (a.val f)) : p∈strictFace d (a.val f) := by
    obtain ⟨_,hij,hik,hjk⟩ := a.property.1 f
    obtain ⟨h₁,h₂,h₃⟩ := (Geometry.Rod.InTriangle.halfplanes (hp := (show InTriangle (d (a.val f).1) (d (a.val f).2.1) (d (a.val f).2.2) p from hp))) (pos f)
    exact ⟨lt_of_le_of_ne h₁ (off _ _ hij).symm,lt_of_le_of_ne h₂ (off _ _ hjk).symm,
      lt_of_le_of_ne h₃ (off _ _ hik.symm).symm⟩
  rw [←a.integral (edgeTurn d p) (fun e => by
    dsimp [edgeTurn]
    rw [Geometry.Rod.AngularHolonomy.signedAngle_swap (Geometry.Basic.vsub (d e.1) p) (Geometry.Basic.vsub (d e.2) p), add_neg_cancel])]
  simp_rw [a.triangle_turn pos off]
  by_cases covered : p∈⋃ f,physicalTriangle d (a.val f)
  · rw [ite_eq_left covered]
    obtain ⟨f,hf⟩ := mem_iUnion.mp covered
    rw [Finset.sum_eq_single f,ite_eq_left hf]
    · intro g _ hgf
      apply ite_eq_right
      exact fun hg => Set.disjoint_left.mp (R.separate_faces a hgf) (strict hg) (strict hf)
    · simp
  · rw [ite_eq_right covered]
    apply Finset.sum_eq_zero
    intro f _
    exact ite_eq_right (fun h => covered (mem_iUnion.mpr ⟨f,h⟩))

/-- One actual oriented disk. The degree and closed physical filling refer
to the same original boundary and all of its original face slots. -/
structure GeometricDisk {n : ℕ} (d : Fin n → Point) {K : DiagramLabels n} (a : Orientation K) : Prop where
  positive : ∀ f,0 < tripleArea d (a.val f)
  disjoint : ∀ f g, f≠g → Disjoint (strictFace d (a.val f)) (strictFace d (a.val g))
  filling : (⋃ f,physicalTriangle d (a.val f))=polygonDomain d K.2
  degree : ∀ p,OffSiteLines d p →
    (∑ e ∈ K.2,edgeTurn d p e) = if p∈polygonDomain d K.2 then 2*Real.pi else 0

theorem Recurs.geometric_disk {M n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim}
    {r : ℝ} {K : DiagramLabels n} (R : Recurs d mark r K) (hm : CappedMinimum M n r d) :
    ∃ a : Orientation K, GeometricDisk d a := by
  obtain ⟨a,h,filled⟩ := R.polygon_filling hm
  refine ⟨a,h,fun f g fg => R.separate_faces a fg,filled,fun p off => ?_⟩
  simpa only [←filled] using R.winding_count a h off

end
end DiskCovering.N29.Lower.Classification
