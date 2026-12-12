module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.RingFilling
public import DiskCovering.N20.Lower.Classification.IrredundantTriangles

@[expose] public section

/-! A triangle of actual Voronoi edges cannot surround an actual boundary
owner.  Its F₂ filling comes from the full actual graph and Euler identity.
The nonzero angle at a strictly enclosed site forces a selected incident
face, whereas an omitted boundary owner's actual link has coefficient zero.
Together with the three-disk argument and private frontier this proves that
every actual three-clique has no other actual site strictly inside it. -/

namespace DiskCovering.N20.Lower.Classification.IrredundantTriangles
open Geometry.Basic (PreparedCover blend cross vsub)
open Geometry.Rod (orient)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle SupportedCycle.AngularStep
open scoped BigOperators
noncomputable section

def triangleRing {N : ℕ} {r : ℝ} (C : PreparedCover N r) (a b c : Fin C.m)
    (hab : VoronoiAdjacent C.center a b) (hbc : VoronoiAdjacent C.center b c)
    (hca : VoronoiAdjacent C.center c a) : ActualRing C where
  n := 3
  three_le := le_rfl
  vertex := ![a,b,c]
  injective := by
    intro i j hij
    have ha := hab.1
    have hb := hbc.1
    have hc := hca.1
    fin_cases i <;> fin_cases j <;> simp_all
  adjacent := by
    intro i
    fin_cases i
    · simpa [finRotate_apply] using hab
    · simpa [finRotate_apply] using hbc
    · simpa [finRotate_apply] using hca

variable {N : ℕ} {r : ℝ} (C : PreparedCover N r) (a b c : Fin C.m)
    (hab : VoronoiAdjacent C.center a b) (hbc : VoronoiAdjacent C.center b c)
    (hca : VoronoiAdjacent C.center c a)

theorem triangleRing_boundary :
    DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary (triangleRing C a b c hab hbc hca).filling=
      {(a,b),(b,c),(c,a)} ∨
    DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary (triangleRing C a b c hab hbc hca).filling=
      {(b,a),(c,b),(a,c)} := by
  have hh := (triangleRing C a b c hab hbc hca).oriented_boundary
  have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rcases hh with h | h
  · left
    rw [h]
    change Finset.image (fun i : Fin 3 => (![a,b,c] i, ![a,b,c] (finRotate 3 i))) Finset.univ = _
    rw [hu, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    rfl
  · right
    rw [h]
    change Finset.image (fun i : Fin 3 => (![a,b,c] (finRotate 3 i), ![a,b,c] i)) Finset.univ = _
    rw [hu, Finset.image_insert, Finset.image_insert, Finset.image_singleton]
    rfl

theorem triangleRing_angle {p : Point}
    (hp : 0 < orient (C.center a) (C.center b) p ∧
      0 < orient (C.center b) (C.center c) p ∧
      0 < orient (C.center c) (C.center a) p) :
    sideAngle C (triangleRing C a b c hab hbc hca).filling p=2*Real.pi ∨
    sideAngle C (triangleRing C a b c hab hbc hca).filling p= -(2*Real.pi) := by
  classical
  have ha := hab.1
  have hb := hbc.1
  have hc := hca.1
  have hid (x y : Point) : cross (vsub x p) (vsub y p)=orient x y p := by
    unfold orient cross vsub
    ring
  have hturn := triangleWeight_all_positive
    (show 0 < cross (vsub (C.center a) p) (vsub (C.center b) p) by rw [hid]; exact hp.1)
    (show 0 < cross (vsub (C.center b) p) (vsub (C.center c) p) by rw [hid]; exact hp.2.1)
    (show 0 < cross (vsub (C.center c) p) (vsub (C.center a) p) by rw [hid]; exact hp.2.2)
  have hABBC : (a,b) ≠ (b,c) := fun he => ha (congrArg Prod.fst he)
  have hABCA : (a,b) ≠ (c,a) := fun he => hc (congrArg Prod.fst he).symm
  have hBCCA : (b,c) ≠ (c,a) := fun he => hb (congrArg Prod.fst he)
  have hBACB : (b,a) ≠ (c,b) := fun he => hb (congrArg Prod.fst he)
  have hBAAC : (b,a) ≠ (a,c) := fun he => ha (congrArg Prod.fst he).symm
  have hCBAC : (c,b) ≠ (a,c) := fun he => hc (congrArg Prod.fst he)
  rcases triangleRing_boundary C a b c hab hbc hca with h | h
  · left
    unfold sideAngle
    rw [h]
    simpa [hABBC,hABCA,hBCCA,triangleWeight,atPoint,add_assoc] using hturn
  · right
    unfold sideAngle
    rw [h]
    simp only [Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
      hBACB,hBAAC,hCBAC,or_self,not_false_eq_true,Finset.sum_singleton]
    rw [atPoint_swap (C.center a) (C.center b),
      atPoint_swap (C.center b) (C.center c),atPoint_swap (C.center c) (C.center a)]
    have ht : atPoint (C.center a) (C.center b) p+
        atPoint (C.center b) (C.center c) p+
        atPoint (C.center c) (C.center a) p=2*Real.pi := hturn
    linarith

theorem triangleRing_boundary_avoids {p : Point}
    (hp : 0 < orient (C.center a) (C.center b) p ∧
      0 < orient (C.center b) (C.center c) p ∧
      0 < orient (C.center c) (C.center a) p) :
    ∀ e ∈ DiskCovering.N20.Lower.Classification.SupportedCycle.actualDirectedBoundary (triangleRing C a b c hab hbc hca).filling,
      ∀ t : ℝ,0 ≤ t → t ≤ 1 → blend t (C.center e.1) (C.center e.2) ≠ p := by
  have havoid {x y : Point} (hxy : 0 < orient x y p) (t : ℝ) : blend t x y ≠ p := by
    intro he
    have hz : orient x y (blend t x y)=0 := by unfold orient cross vsub blend; ring
    rw [he] at hz
    linarith
  have hswap (x y : Point) (t : ℝ) : blend t y x=blend (1-t) x y := by
    ext <;> unfold blend <;> ring
  intro e he t _ _
  rcases triangleRing_boundary C a b c hab hbc hca with h | h
  · rw [h] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact havoid hp.1 t
    · exact havoid hp.2.1 t
    · exact havoid hp.2.2 t
  · rw [h] at he
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · rw [hswap]; exact havoid hp.1 (1-t)
    · rw [hswap]; exact havoid hp.2.1 (1-t)
    · rw [hswap]; exact havoid hp.2.2 (1-t)

theorem triangleRing_contains_inside {p : Fin C.m}
    (hp : p ∈ triangleInside C.center a b c) :
    ∃ f ∈ (triangleRing C a b c hab hbc hca).filling,p ∈ f.val := by
  have hstrict := mem_triangleInside.mp hp
  have hnonzero : sideAngle C (triangleRing C a b c hab hbc hca).filling
      (C.center p) ≠ 0 := by
    rcases triangleRing_angle C a b c hab hbc hca hstrict with h | h
    · rw [h]; positivity
    · rw [h]; exact neg_ne_zero.mpr (by positivity)
  obtain ⟨f,hf,hpf⟩ := exists_face_of_sideAngle_ne_zero C
    (triangleRing C a b c hab hbc hca).filling (C.center p)
    (triangleRing_boundary_avoids C a b c hab hbc hca hstrict) hnonzero
  exact ⟨f,hf,actual_face_contains_site_only_at_vertex C f p hpf⟩

/-- This is the missing boundary-owner exclusion for an arbitrary actual
three-clique; its ring may contain both inner and outer labels. -/
theorem triangleInside_no_boundary {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper)
    (a b c : Fin D.prepared.m)
    (hab : VoronoiAdjacent D.prepared.center a b)
    (hbc : VoronoiAdjacent D.prepared.center b c)
    (hca : VoronoiAdjacent D.prepared.center c a) :
    ∀ p ∈ triangleInside D.prepared.center a b c,
      p ∉ unitBoundaryCells D.prepared.center := by
  intro p hp hpouter
  let C := D.prepared.toPreparedCover
  let E := triangleRing C a b c hab hbc hca
  obtain ⟨f,hf,hpf⟩ := triangleRing_contains_inside C a b c hab hbc hca hp
  have hnot := triangleInside_not_boundary_vertex hp
  have hoff : ∀ i : Fin E.n,E.vertex i ≠ p := by
    intro i hi
    have hsite : E.vertex i ∈ ({a,b,c} : Finset (Fin D.prepared.m)) := by
      change (![a,b,c] i) ∈ ({a,b,c} : Finset (Fin D.prepared.m))
      fin_cases i
      · exact Finset.mem_insert_self a _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
    exact hnot (hi ▸ hsite)
  have hzero := SupportedCycle.ActualRing.outer_face_zero D hRU E p hpouter hoff f hpf
  exact (Finset.mem_filter.mp hf).2 hzero

theorem actual_three_clique_inside_empty {R : ℝ} (D : Data R) (hRU : R ≤ radiusUpper)
    (a b c : Fin D.prepared.m)
    (hab : VoronoiAdjacent D.prepared.center a b)
    (hbc : VoronoiAdjacent D.prepared.center b c)
    (hca : VoronoiAdjacent D.prepared.center c a) :
    triangleInside D.prepared.center a b c=∅ :=
  triangleInside_empty_of_no_boundary D.prepared.toPreparedCover a b c hab hbc hca
    (triangleInside_no_boundary D hRU a b c hab hbc hca)

end
end DiskCovering.N20.Lower.Classification.IrredundantTriangles
