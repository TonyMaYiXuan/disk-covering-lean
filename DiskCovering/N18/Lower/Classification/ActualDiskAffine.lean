module

public import DiskCovering.N18.Lower.Classification.Prepared
public import DiskCovering.Geometry.Rod.Triangulation
public import DiskCovering.Geometry.UnitDiskVoronoi.FaceSides

@[expose] public section

/-!
The straight realization of the *full* actual Voronoi face family.

The argument uses the affine lower support planes of the paraboloid.  In
particular, the intersection assertion below is proved for actual witnesses;
it is not part of an assumed planar-complex record.  The small barycentric
interface avoids importing any theorem about an abstract Delaunay complex.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Rod (orient)
open Geometry.Basic (dot sqNorm)

open scoped BigOperators
open Geometry.UnitDiskVoronoi

noncomputable section
set_option maxHeartbeats 0

section AffineSupport

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite affine combination, with all zero coefficients retained. -/
structure Barycentric (c : V → Point) (s : Finset V) (x : Point) where
  weight : V → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  supported : ∀ i, i ∉ s → weight i = 0
  mass : (∑ i, weight i) = 1
  first : (∑ i, weight i * (c i).1) = x.1
  second : (∑ i, weight i * (c i).2) = x.2

def Hull (c : V → Point) (s : Finset V) (x : Point) : Prop :=
  Nonempty (Barycentric c s x)

def supportValue (w : Point) (r : ℝ) (p : Point) : ℝ :=
  2 * dot w p + r - sqNorm w

theorem norm_sub_supportValue (w p : Point) (r : ℝ) :
    sqNorm p - supportValue w r p = sqDist w p - r := by
  dsimp [supportValue, sqNorm, sqDist, dot]
  ring

/-- A strict supporting plane.  This is used as a generic algebraic lemma;
`face_support` below constructs it from the actual Voronoi point. -/
structure StrictSupport (c : V → Point) (s : Finset V) where
  point : Point
  level : ℝ
  lower : ∀ i, supportValue point level (c i) ≤ sqNorm (c i)
  equality : ∀ i, supportValue point level (c i) = sqNorm (c i) ↔ i ∈ s

def Barycentric.height {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) : ℝ := ∑ i, b.weight i * sqNorm (c i)

omit [DecidableEq V] in
theorem Barycentric.affine_eval {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) (w : Point) (r : ℝ) :
    (∑ i, b.weight i * supportValue w r (c i)) = supportValue w r x := by
  calc
    (∑ i, b.weight i * supportValue w r (c i)) =
        2 * w.1 * (∑ i, b.weight i * (c i).1) +
        2 * w.2 * (∑ i, b.weight i * (c i).2) +
        (r - sqNorm w) * (∑ i, b.weight i) := by
      simp only [supportValue, dot]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = supportValue w r x := by rw [b.first, b.second, b.mass]; dsimp [supportValue, dot]; ring

theorem Barycentric.height_eq_support {c : V → Point} {s : Finset V} {x : Point}
    (b : Barycentric c s x) (H : StrictSupport c s) :
    b.height = supportValue H.point H.level x := by
  rw [← b.affine_eval H.point H.level]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · rw [(H.equality i).2 hi]
  · simp only [b.supported i hi, zero_mul]

omit [DecidableEq V] in
theorem Barycentric.support_le_height {c : V → Point} {s t : Finset V} {x : Point}
    (b : Barycentric c s x) (H : StrictSupport c t) :
    supportValue H.point H.level x ≤ b.height := by
  rw [← b.affine_eval H.point H.level]
  exact Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (H.lower i) (b.nonneg i))

omit [DecidableEq V] in
theorem Barycentric.supported_of_height_eq {c : V → Point} {s t : Finset V}
    {x : Point} (b : Barycentric c s x) (H : StrictSupport c t)
    (heq : b.height = supportValue H.point H.level x) :
    ∀ i, i ∉ t → b.weight i = 0 := by
  intro i hi
  by_contra hweight
  have hweightpos : 0 < b.weight i :=
    lt_of_le_of_ne (b.nonneg i) (Ne.symm hweight)
  have hstrict : supportValue H.point H.level (c i) < sqNorm (c i) := by
    apply lt_of_le_of_ne (H.lower i)
    exact fun h => hi ((H.equality i).1 h)
  have hsum : (∑ j, b.weight j * supportValue H.point H.level (c j)) < b.height := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (H.lower j) (b.nonneg j)
    · exact ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hstrict hweightpos⟩
  rw [b.affine_eval, ← heq] at hsum
  exact (lt_irrefl _) hsum

/-- Two strict exposed simplices meet exactly in their common labelled
vertices.  The proof is the two opposing affine-height inequalities. -/
theorem hull_intersection {c : V → Point} {s t : Finset V} {x : Point}
    (Hs : StrictSupport c s) (Ht : StrictSupport c t) :
    Hull c s x ∧ Hull c t x ↔ Hull c (s ∩ t) x := by
  constructor
  · rintro ⟨⟨b⟩, ⟨d⟩⟩
    have hle : b.height ≤ d.height := by
      rw [b.height_eq_support Hs]
      exact d.support_le_height Hs
    have hge : d.height ≤ b.height := by
      rw [d.height_eq_support Ht]
      exact b.support_le_height Ht
    have hbt := b.supported_of_height_eq Ht
      ((le_antisymm hle hge).trans (d.height_eq_support Ht))
    refine ⟨{ b with supported := ?_ }⟩
    intro i hi
    by_cases his : i ∈ s
    · exact hbt i (fun hit => hi (Finset.mem_inter.mpr ⟨his, hit⟩))
    · exact b.supported i his
  · rintro ⟨b⟩
    constructor
    · refine ⟨{ b with supported := ?_ }⟩
      exact fun i hi => b.supported i (fun hit => hi (Finset.mem_inter.mp hit).1)
    · refine ⟨{ b with supported := ?_ }⟩
      exact fun i hi => b.supported i (fun hit => hi (Finset.mem_inter.mp hit).2)

omit [DecidableEq V] in
theorem hull_empty {c : V → Point} {x : Point} : ¬ Hull c ∅ x := by
  rintro ⟨b⟩
  have hz : ∀ i, b.weight i = 0 := fun i => b.supported i (by simp)
  simpa [hz] using b.mass

theorem hull_singleton_self (c : V → Point) (i : V) : Hull c {i} (c i) := by
  refine ⟨⟨fun j => if j = i then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j; split_ifs <;> norm_num
  · intro j hj; simp only [Finset.mem_singleton] at hj; simp [hj]
  · simp
  · simp
  · simp

omit [Fintype V] [DecidableEq V] in
theorem singleton_support (c : V → Point) (hinj : Function.Injective c) (i : V) :
    Nonempty (StrictSupport c {i}) := by
  refine ⟨⟨c i, 0, ?_, ?_⟩⟩
  · intro j
    have hid := norm_sub_supportValue (c i) (c j) 0
    have hn : 0 ≤ sqDist (c i) (c j) := by unfold sqDist; positivity
    linarith
  · intro j
    rw [Finset.mem_singleton]
    constructor
    · intro heq
      have hz : sqDist (c i) (c j) = 0 := by
        have hid := norm_sub_supportValue (c i) (c j) 0
        rw [heq] at hid
        linarith
      have hc : c i = c j := by
        have hx : (c i).1 = (c j).1 := by
          dsimp [sqDist] at hz
          nlinarith [sq_nonneg ((c i).2 - (c j).2)]
        have hy : (c i).2 = (c j).2 := by
          dsimp [sqDist] at hz
          nlinarith [sq_nonneg ((c i).1 - (c j).1)]
        exact Prod.ext hx hy
      exact (hinj hc).symm
    · rintro rfl
      dsimp [supportValue, dot, sqNorm]
      ring

end AffineSupport

variable {R : ℝ} (P : StrictInput R)

abbrev Vertex := Fin P.diagram.m
abbrev Face := P.Face

/-- The actual circumcenter gives the strict lower support of this face. -/
def face_support (f : Face P) : StrictSupport P.diagram.center f.val where
  point := P.facePoint f
  level := sqDist (P.facePoint f) (P.diagram.center (f.labels 0))
  lower := by
    intro i
    have hnear := (f.witness_mem P.diagram.general_position.no_three _
      (f.labels_mem 0)).2 i
    have hid := norm_sub_supportValue (P.facePoint f) (P.diagram.center i)
      (sqDist (P.facePoint f) (P.diagram.center (f.labels 0)))
    change sqDist (P.facePoint f) (P.diagram.center (f.labels 0)) ≤
      sqDist (P.facePoint f) (P.diagram.center i) at hnear
    linarith
  equality := by
    intro i
    have hzero := f.witness_mem P.diagram.general_position.no_three _ (f.labels_mem 0)
    have hid := norm_sub_supportValue (P.facePoint f) (P.diagram.center i)
      (sqDist (P.facePoint f) (P.diagram.center (f.labels 0)))
    constructor
    · intro heq
      have hd : sqDist (P.facePoint f) (P.diagram.center i) =
          sqDist (P.facePoint f) (P.diagram.center (f.labels 0)) := by linarith
      apply (f.owners_iff P.diagram.general_position.no_three
        P.diagram.general_position.no_four P.diagram.general_position.no_boundary_three i).1
      refine ⟨hzero.1, ?_⟩
      intro j
      change sqDist (P.facePoint f) (P.diagram.center i) ≤ _
      rw [hd]
      exact hzero.2 j
    · intro hi
      have hd := P.face_equidistant f hi (f.labels_mem 0)
      linarith

theorem face_intersection (f g : Face P) (x : Point) :
    Hull P.diagram.center f.val x ∧ Hull P.diagram.center g.val x ↔
      Hull P.diagram.center (f.val ∩ g.val) x :=
  hull_intersection (face_support P f) (face_support P g)

/-- No additional actual center can lie in a closed actual face. -/
theorem site_in_face_iff (f : Face P) (i : Vertex P) :
    Hull P.diagram.center f.val (P.diagram.center i) ↔ i ∈ f.val := by
  constructor
  · intro hi
    obtain ⟨H⟩ := singleton_support P.diagram.center P.diagram.general_position.injective i
    have hh := (hull_intersection (face_support P f) H).1
      ⟨hi, hull_singleton_self P.diagram.center i⟩
    by_contra hin
    have hempty : f.val ∩ {i} = ∅ := by ext j; simp; aesop
    rw [hempty] at hh
    exact hull_empty hh
  · intro hi
    obtain ⟨b⟩ := hull_singleton_self P.diagram.center i
    refine ⟨{ b with supported := ?_ }⟩
    intro j hj
    apply b.supported j
    simpa only [Finset.mem_singleton] using fun h : j = i => hj (h ▸ hi)

/-- The shared Voronoi side lemma on the prepared covering. -/
theorem shared_edge_opposite_sides (f g : Face P) {i j k l : Vertex P}
    (hij : i ≠ j) (hi : i ∈ f.val) (hj : j ∈ f.val)
    (hk : k ∈ f.val) (hkg : k ∉ g.val)
    (hi' : i ∈ g.val) (hj' : j ∈ g.val)
    (hl : l ∈ g.val) (hlf : l ∉ f.val) :
    orient (P.diagram.center i) (P.diagram.center j) (P.diagram.center k) *
      orient (P.diagram.center i) (P.diagram.center j) (P.diagram.center l) < 0 := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.shared_pair_opposite P.diagram.general_position.injective
    P.diagram.general_position.no_three P.diagram.general_position.no_four
    P.diagram.general_position.no_boundary_three f g hij hi hj hk hi' hj' hl hlf hkg

end
end DiskCovering.N18.Lower.Classification.ActualDisk
