module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import DiskCovering.Geometry.FiniteComplex.FiniteOrientedBoundary

@[expose] public section

/-!
Positive orientations of the original Voronoi faces.  Empty circumcircles
force the third sites of two faces sharing an edge onto opposite sides.
Consequently no directed edge is repeated, and every nonempty subfamily
has a genuine free edge.  Neither a supplied embedding nor a supplied
orientation is part of the interface.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)

open Radial.RadialNormalization FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical BigOperators
noncomputable section

theorem orient_rotate (a b c : Point) : orient b c a=orient a b c := by
  dsimp [orient,vsub,cross]
  ring

theorem orient_swap (a b c : Point) : orient a c b= -orient a b c := by
  dsimp [orient,vsub,cross]
  ring

/-- The original sorted labels are used, with one possible transposition
to make the physical signed area positive. -/
def positiveTriangle {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) : Triangle (Fin n) :=
  if 0<orient (c (f.labels 0)) (c (f.labels 1)) (c (f.labels 2)) then
    ⟨f.labels 0,f.labels 1,f.labels 2⟩
  else ⟨f.labels 0,f.labels 2,f.labels 1⟩

theorem positiveTriangle_vertices {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) :
    (positiveTriangle f).vertices=f.val := by
  ext i
  rw [f.mem_iff_labels]
  unfold positiveTriangle
  split_ifs <;> simp [FiniteComplex.FiniteLinkEuler.Triangle.vertices,or_comm]

theorem positiveTriangle_positive {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) :
    0<orient (c (positiveTriangle f).a) (c (positiveTriangle f).b)
      (c (positiveTriangle f).c) := by
  have hne : orient (c (f.labels 0)) (c (f.labels 1)) (c (f.labels 2))≠0 :=
    h.no_three_collinear _ _ _ (f.labels.injective.ne (by decide))
      (f.labels.injective.ne (by decide)) (f.labels.injective.ne (by decide))
  unfold positiveTriangle
  split_ifs with hp
  · exact hp
  · change 0<orient (c (f.labels 0)) (c (f.labels 2)) (c (f.labels 1))
    rw [orient_swap]
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) hne)

theorem positiveTriangle_valid {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) :
    (positiveTriangle f).Valid (siteGraph c) := by
  unfold positiveTriangle
  split_ifs
  · exact faceTriangle_valid h f
  · exact ⟨f.edge_is_voronoi_adjacent h.no_three_collinear 0 2 (by decide),
      f.edge_is_voronoi_adjacent h.no_three_collinear 2 1 (by decide),
      f.edge_is_voronoi_adjacent h.no_three_collinear 1 0 (by decide)⟩

def directedEdges {V : Type*} [DecidableEq V] (t : Triangle V) : Finset (V×V) :=
  {(t.a,t.b),(t.b,t.c),(t.c,t.a)}

theorem directed_or_swap_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (t : Triangle V) (ht : t.Valid G) (a b : V) :
    ((a,b)∈directedEdges t ∨ (b,a)∈directedEdges t) ↔
      a≠b ∧ a∈t.vertices ∧ b∈t.vertices := by
  have hab := ht.1.ne
  have hbc := ht.2.1.ne
  have hca := ht.2.2.ne
  simp only [directedEdges,FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,
    Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro (he | he) <;> rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp_all [Ne.symm hab, Ne.symm hbc, Ne.symm hca]
  · rintro ⟨hne,ha,hb⟩
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals simp_all

theorem directed_edge_owners {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) {a b : Fin n}
    (hab : (a,b)∈directedEdges (positiveTriangle f)) :
    ∃ d∈f.val, a∈f.val ∧ b∈f.val ∧ a≠b ∧ b≠d ∧ a≠d ∧
      0<orient (c a) (c b) (c d) := by
  let t := positiveTriangle f
  have hpos := positiveTriangle_positive h f
  have ht := positiveTriangle_valid h f
  have ha : t.a∈f.val := by rw [←positiveTriangle_vertices f]; simp [t,FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hb : t.b∈f.val := by rw [←positiveTriangle_vertices f]; simp [t,FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have hd : t.c∈f.val := by rw [←positiveTriangle_vertices f]; simp [t,FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  change (a,b)∈directedEdges t at hab
  simp only [directedEdges,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hab
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨t.c,hd,ha,hb,ht.1.1,ht.2.1.1,Ne.symm ht.2.2.1,hpos⟩
  · exact ⟨t.a,ha,hb,hd,ht.2.1.1,ht.2.2.1,Ne.symm ht.1.1,
      by rw [orient_rotate (c t.a) (c t.b) (c t.c)]; exact hpos⟩
  · exact ⟨t.b,hb,hd,ha,ht.2.2.1,ht.1.1,Ne.symm ht.2.1.1,
      by rw [orient_rotate (c t.b) (c t.c) (c t.a),
        orient_rotate (c t.a) (c t.b) (c t.c)]; exact hpos⟩

theorem face_vertices_of_three {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) {a b d : Fin n}
    (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (ha : a∈f.val) (hb : b∈f.val) (hd : d∈f.val) : f.val={a,b,d} := by
  have hf := (faceTriangle f).vertices_eq_three (siteGraph c)
    (faceTriangle_valid h f) hab had hbd
    (by simpa only [faceTriangle_vertices] using ha)
    (by simpa only [faceTriangle_vertices] using hb)
    (by simpa only [faceTriangle_vertices] using hd)
  simpa only [faceTriangle_vertices] using hf

/-- A fourth original label is strictly farther from a genuine face's
circumcenter.  Equality would violate the actual no-four-cocircular field. -/
theorem face_strictly_farther {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) {a b d e : Fin n}
    (hab : a≠b) (had : a≠d) (hae : a≠e)
    (hbd : b≠d) (hbe : b≠e) (hde : d≠e)
    (ha : a∈f.val) (hb : b∈f.val) (hd : d∈f.val) :
    sqDist f.witness (c a)<sqDist f.witness (c e) := by
  have hfa := f.witness_mem h.no_three_collinear a ha
  have hfb := f.witness_mem h.no_three_collinear b hb
  have hfd := f.witness_mem h.no_three_collinear d hd
  have habEq := le_antisymm (hfa.2 b) (hfb.2 a)
  have hadEq := le_antisymm (hfa.2 d) (hfd.2 a)
  by_contra! hle
  exact h.no_four_cocircular a b d e hab had hae hbd hbe hde
    ⟨f.witness,habEq,hadEq,le_antisymm (hfa.2 e) hle⟩

/-- Two different original faces cannot carry the same positive directed
edge.  This is proved from their real empty circles, before any planar
complex or outer face is constructed. -/
theorem directed_edge_unique {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f g : VoronoiFace c) (edge : Fin n×Fin n)
    (hf : edge∈directedEdges (positiveTriangle f))
    (hg : edge∈directedEdges (positiveTriangle g)) : f=g := by
  rcases edge with ⟨a,b⟩
  obtain ⟨d,hdf,haf,hbf,hab,hbd,had,hposD⟩ := directed_edge_owners h f hf
  obtain ⟨e,heg,hag,hbg,_,hbe,hae,hposE⟩ := directed_edge_owners h g hg
  by_contra hfg
  have hde : d≠e := by
    intro he
    apply hfg
    apply Subtype.ext
    rw [face_vertices_of_three h f hab had hbd haf hbf hdf,
      face_vertices_of_three h g hab hae hbe hag hbg heg,he]
  have hfe := face_strictly_farther h f hab had hae hbd hbe hde haf hbf hdf
  have hgd := face_strictly_farther h g hab hae had hbe hbd hde.symm hag hbg heg
  have hfa := f.witness_mem h.no_three_collinear a haf
  have hfb := f.witness_mem h.no_three_collinear b hbf
  have hfd := f.witness_mem h.no_three_collinear d hdf
  have hga := g.witness_mem h.no_three_collinear a hag
  have hgb := g.witness_mem h.no_three_collinear b hbg
  have hge := g.witness_mem h.no_three_collinear e heg
  have hfAB := le_antisymm (hfa.2 b) (hfb.2 a)
  have hfAD := le_antisymm (hfa.2 d) (hfd.2 a)
  have hgAB := le_antisymm (hga.2 b) (hgb.2 a)
  have hgAE := le_antisymm (hga.2 e) (hge.2 a)
  have hid := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.bisector_gap_relation
    (c := c d) (d := c e) hgAB hfAB
  rw [hfAD,hgAE] at hid
  have hnegative : orient (c a) (c b) (c d)*
      (sqDist g.witness (c e)-sqDist g.witness (c a)-
        (sqDist f.witness (c e)-sqDist f.witness (c a)))<0 :=
    mul_neg_of_pos_of_neg hposD (by linarith)
  have hpositive : 0<orient (c a) (c b) (c e)*
      (sqDist g.witness (c d)-sqDist g.witness (c a)-
        (sqDist f.witness (c d)-sqDist f.witness (c a))) :=
    mul_pos hposE (by linarith)
  rw [hfAD,hgAE] at hnegative hpositive
  linarith only [hid,hnegative,hpositive]

theorem directed_area_positive {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (f : VoronoiFace c) :
    0<∑ e∈directedEdges (positiveTriangle f), cross (c e.1) (c e.2) := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid h f
  have hAB : (t.a,t.b)≠(t.b,t.c) := fun he => ht.1.1 (congrArg Prod.fst he)
  have hAC : (t.a,t.b)≠(t.c,t.a) := fun he => ht.2.2.1 (congrArg Prod.fst he).symm
  have hBC : (t.b,t.c)≠(t.c,t.a) := fun he => ht.2.1.1 (congrArg Prod.fst he)
  have he : (∑ e∈directedEdges t, cross (c e.1) (c e.2))=
      orient (c t.a) (c t.b) (c t.c) := by
    simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,
      Finset.mem_singleton,hAB,hAC,hBC,or_self,not_false_eq_true,
      Finset.sum_singleton]
    dsimp [orient,cross,vsub]
    ring
  rw [he]
  exact positiveTriangle_positive h f

/-- The free edge belongs to an original face and is incident to exactly
one face of the selected subfamily.  This also handles arbitrary proper
subfamilies, as needed by linear independence and filling. -/
theorem exists_free_directed_edge {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (S : Finset (VoronoiFace c)) (hS : S.Nonempty) :
    ∃ e∈S.biUnion (fun f=>directedEdges (positiveTriangle f)),
      (S.filter (fun f=>e∈directedEdges (positiveTriangle f) ∨
        e.swap∈directedEdges (positiveTriangle f))).card=1 := by
  exact FiniteComplex.FiniteOrientedBoundary.exists_free_edge S
    (fun f=>directedEdges (positiveTriangle f)) c hS
    (fun f _=>directed_area_positive h f)
    (fun f _ g _ e hf hg=>directed_edge_unique h f g e hf hg)

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
