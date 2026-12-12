module

public import DiskCovering.N23.Lower.Classification.B15ArcBlocks
meta import DiskCovering.N23.Lower.Classification.B15ArcBlocks
meta import DiskCovering.N23.Lower.Classification.B15ShortEars

@[expose] public section

/-! A long outer cap is represented by its two actual faces. The finite
local identity below examines only two diagonals in two four-position
windows (15×2×15×2 choices). Overlapping distinct caps force either two
different faces on one original boundary edge or three faces on one
original edge. Both are impossible in the actual diagram.
-/
namespace DiskCovering.N23.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients

namespace B15LongCaps

/-- Entry zero is the short ear, entry one the face on the three-step base. -/
def shape {b : ℕ} (a : Fin b) (diagonal side : Fin 2) : Finset (Fin b) :=
  if side=0 then
    if diagonal=0 then window a else window (advance a 1)
  else if diagonal=0 then {a,advance a 2,advance a 3}
    else {a,advance a 1,advance a 3}

theorem shape_zero_zero {b : ℕ} (a : Fin b) : shape a 0 0 = window a := by
  rw [shape,ite_eq_left rfl,ite_eq_left rfl]

theorem shape_one_zero {b : ℕ} (a : Fin b) : shape a 1 0 = window (advance a 1) := by
  rw [shape,ite_eq_left rfl,ite_eq_right (by decide : (1 : Fin 2)≠0)]

theorem shape_zero_one {b : ℕ} (a : Fin b) : shape a 0 1 = {a,advance a 2,advance a 3} := by
  rw [shape,ite_eq_right (by decide : (1 : Fin 2)≠0),ite_eq_left rfl]

theorem shape_one_one {b : ℕ} (a : Fin b) : shape a 1 1 = {a,advance a 1,advance a 3} := by
  rw [shape,ite_eq_right (by decide : (1 : Fin 2)≠0),ite_eq_right (by decide : (1 : Fin 2)≠0)]

def fourShapes {b : ℕ} (a : Fin b) (t : Fin 2) (c : Fin b) (u : Fin 2) :
    Fin 4→Finset (Fin b) := ![shape a t 0,shape a t 1,shape c u 0,shape c u 1]

def BoundaryConflict {b : ℕ} (S : Fin 4→Finset (Fin b)) : Prop :=
  ∃ p q : Fin 4, S p≠S q ∧ ∃ i : Fin b,
    i∈S p ∧ finRotate b i∈S p ∧ i∈S q ∧ finRotate b i∈S q

instance {b : ℕ} (S : Fin 4→Finset (Fin b)) : Decidable (BoundaryConflict S) := by
  unfold BoundaryConflict; infer_instance

def TripleConflict {b : ℕ} (S : Fin 4→Finset (Fin b)) : Prop :=
  ∃ p q r : Fin 4, S p≠S q ∧ S p≠S r ∧ S q≠S r ∧
    2≤(S p∩S q∩S r).card

instance {b : ℕ} (S : Fin 4→Finset (Fin b)) : Decidable (TripleConflict S) := by
  unfold TripleConflict; infer_instance

theorem local_overlap_check : ∀ b : Fin 16, b.val=15 →
    ∀ a c : Fin b.val, ∀ t u : Fin 2, (a≠c ∨ t≠u) →
      2≤(DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4∩DiskCovering.N23.Lower.Classification.B15ArcBlocks.window c 4).card →
      BoundaryConflict (fourShapes a t c u) ∨ TripleConflict (fourShapes a t c u) := by
  native_decide

theorem middle_distinct_check : ∀ b : Fin 16, b.val=15 →
    ∀ a : Fin b.val, a≠advance a 2 ∧ advance a 1≠advance a 3 := by native_decide

end B15LongCaps

open scoped BigOperators Classical
noncomputable section

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

theorem face_of_owner_image_outer (f : D.Face) (S : Finset (Fin D.B))
    (hf : f.val=S.image D.boundary.owner) : f∈D.outerFaces := by
  apply (D.mem_outerFaces f).mpr
  rw [hf]
  rintro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  exact D.boundary.owner_boundary i

theorem face_of_owner_image_indices (f : D.Face) (S : Finset (Fin D.B))
    (hf : f.val=S.image D.boundary.owner) : D.outerIndices f=S := by
  ext i
  rw [D.mem_outerIndices,hf]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨j,hj,hji⟩
    exact D.owner_injective hji ▸ hj
  · intro hi
    exact ⟨i,hi,rfl⟩

theorem face_adjacent_members (f : D.Face) {a b : Fin D.m}
    (hne : a≠b) (ha : a∈f.val) (hb : b∈f.val) : VoronoiAdjacent D.center a b :=
  ⟨hne,f.witness,f.witness_mem D.normalizedCover.no_three_collinear a ha,
    f.witness_mem D.normalizedCover.no_three_collinear b hb⟩

structure LongCap (a : Fin D.B) where
  diagonal : Fin 2
  ear : D.Face
  outer : D.Face
  ear_vertices : ear.val=(DiskCovering.N23.Lower.Classification.B15LongCaps.shape a diagonal 0).image D.boundary.owner
  outer_vertices : outer.val=(DiskCovering.N23.Lower.Classification.B15LongCaps.shape a diagonal 1).image D.boundary.owner

namespace LongCap
variable {D} {a : Fin D.B} (P : D.LongCap a)

def face : Fin 2→D.Face := ![P.ear,P.outer]

theorem face_vertices (j : Fin 2) :
    (P.face j).val=(DiskCovering.N23.Lower.Classification.B15LongCaps.shape a P.diagonal j).image D.boundary.owner := by
  fin_cases j
  · exact P.ear_vertices
  · exact P.outer_vertices

theorem face_outer (j : Fin 2) : P.face j∈D.outerFaces :=
  D.face_of_owner_image_outer _ _ (P.face_vertices j)

theorem face_indices (j : Fin 2) : D.outerIndices (P.face j)=DiskCovering.N23.Lower.Classification.B15LongCaps.shape a P.diagonal j :=
  D.face_of_owner_image_indices _ _ (P.face_vertices j)

end LongCap

theorem long_cap_from_face (hB : D.B=15) (a : Fin D.B) (t : Fin 2)
    (f : D.Face) (hf : f.val=(DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 1).image D.boundary.owner) :
    ∃ P : D.LongCap a, P.outer=f ∧ P.diagonal=t := by
  have hd := DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a
  obtain rfl | rfl : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  · have hfa : f.val={D.boundary.owner a,D.boundary.owner (advance a 2),
        D.boundary.owner (advance a 3)} := by
      simpa only [DiskCovering.N23.Lower.Classification.B15LongCaps.shape_zero_one,Finset.image_insert,Finset.image_singleton] using hf
    have h20 : VoronoiAdjacent D.center (D.boundary.owner (advance a 2)) (D.boundary.owner a) :=
      D.face_adjacent_members f (D.owner_injective.ne hd.1.symm)
        (by rw [hfa];simp) (by rw [hfa];simp)
    have h01 := D.owner_next_adjacent a
    have h12 := D.owner_next_adjacent (advance a 1)
    have he1 : advance a 1=finRotate D.B a := by simp [advance]
    have he2 : advance a 2=finRotate D.B (advance a 1) := by
      simp only [advance,Function.iterate_succ_apply']
    rw [←he1] at h01
    rw [←he2] at h12
    obtain ⟨g,hg⟩ := D.three_cycle_is_face h01 h12 h20
    have hg' : g.val=(DiskCovering.N23.Lower.Classification.B15LongCaps.shape a 0 0).image D.boundary.owner := by
      rw [hg,DiskCovering.N23.Lower.Classification.B15LongCaps.shape_zero_zero,window,Finset.image_insert,Finset.image_insert,
        Finset.image_singleton]
      simp only [advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
    exact ⟨⟨0,g,f,hg',hf⟩,rfl,rfl⟩
  · have hfa : f.val={D.boundary.owner a,D.boundary.owner (advance a 1),
        D.boundary.owner (advance a 3)} := by
      simpa only [DiskCovering.N23.Lower.Classification.B15LongCaps.shape_one_one,Finset.image_insert,Finset.image_singleton] using hf
    have h31 : VoronoiAdjacent D.center (D.boundary.owner (advance a 3))
        (D.boundary.owner (advance a 1)) :=
      D.face_adjacent_members f (D.owner_injective.ne hd.2.symm)
        (by rw [hfa];simp) (by rw [hfa];simp)
    have h12 := D.owner_next_adjacent (advance a 1)
    have h23 := D.owner_next_adjacent (advance a 2)
    have he2 : advance a 2=finRotate D.B (advance a 1) := by
      simp only [advance,Function.iterate_succ_apply']
    have he3 : advance a 3=finRotate D.B (advance a 2) := by
      simp only [advance,Function.iterate_succ_apply']
    rw [←he2] at h12
    rw [←he3] at h23
    obtain ⟨g,hg⟩ := D.three_cycle_is_face h12 h23 h31
    have hg' : g.val=(DiskCovering.N23.Lower.Classification.B15LongCaps.shape a 1 0).image D.boundary.owner := by
      rw [hg,DiskCovering.N23.Lower.Classification.B15LongCaps.shape_one_zero,window,Finset.image_insert,Finset.image_insert,
        Finset.image_singleton]
      simp only [advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
    exact ⟨⟨1,g,f,hg',hf⟩,rfl,rfl⟩

theorem b15_long_cap_exists (hB : D.B=15) (a : Fin D.B)
    (hadj : VoronoiAdjacent D.center (D.boundary.owner a)
      (D.boundary.owner (advance a 3))) : Nonempty (D.LongCap a) := by
  obtain ⟨f,hf|hf⟩ := D.b15_three_chord_face_shape hB a hadj
  · obtain ⟨P,_,_⟩ := D.long_cap_from_face hB a 1 f (by
      rw [DiskCovering.N23.Lower.Classification.B15LongCaps.shape_one_one,Finset.image_insert,Finset.image_insert,Finset.image_singleton]
      exact hf)
    exact ⟨P⟩
  · obtain ⟨P,_,_⟩ := D.long_cap_from_face hB a 0 f (by
      rw [DiskCovering.N23.Lower.Classification.B15LongCaps.shape_zero_one,Finset.image_insert,Finset.image_insert,Finset.image_singleton]
      exact hf)
    exact ⟨P⟩

theorem three_faces_outer_inter_le_one (f g k : D.Face)
    (hfg : f≠g) (hfk : f≠k) (hgk : g≠k) :
    (D.outerIndices f∩D.outerIndices g∩D.outerIndices k).card≤1 := by
  by_contra hn
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq
    (show 2≤(D.outerIndices f∩D.outerIndices g∩D.outerIndices k).card by omega)
  obtain ⟨a,b,hab,hSab⟩ := Finset.card_eq_two.mp hcard
  have ha : a∈D.outerIndices f∩D.outerIndices g∩D.outerIndices k :=
    hS (by rw [hSab];simp)
  have hb : b∈D.outerIndices f∩D.outerIndices g∩D.outerIndices k :=
    hS (by rw [hSab];simp)
  have haf := (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1
  have hbf := (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1
  let e : Edge D.center := edgeOfAdjacent (D.face_adjacent_members f
    (D.owner_injective.ne hab) ((D.mem_outerIndices f a).mp haf) ((D.mem_outerIndices f b).mp hbf))
  have hsub : ({f,g,k} : Finset D.Face)⊆Finset.univ.filter (fun q=>touch q e) := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl
    all_goals
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      simp only [touch,e,edgeOfAdjacent,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    · exact ⟨(D.mem_outerIndices _ _).mp haf,(D.mem_outerIndices _ _).mp hbf⟩
    · exact ⟨(D.mem_outerIndices _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).2,
        (D.mem_outerIndices _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).2⟩
    · exact ⟨(D.mem_outerIndices _ _).mp (Finset.mem_inter.mp ha).2,
        (D.mem_outerIndices _ _).mp (Finset.mem_inter.mp hb).2⟩
  have hc := (Finset.card_le_card hsub).trans
    (touching_faces_card_le_two D.normalizedCover e)
  simp [hfg,hfk,hgk] at hc

theorem actual_four_faces_no_conflict (F : Fin 4→D.Face) (S : Fin 4→Finset (Fin D.B))
    (hS : ∀ i,D.outerIndices (F i)=S i) :
    ¬(DiskCovering.N23.Lower.Classification.B15LongCaps.BoundaryConflict S ∨ DiskCovering.N23.Lower.Classification.B15LongCaps.TripleConflict S) := by
  rintro (⟨p,q,hpq,i,hpi,hpn,hqi,hqn⟩|⟨p,q,r,hpq,hpr,hqr,hI⟩)
  · have hp := D.boundaryFace_unique i (F p)
      ((D.mem_outerIndices _ _).mp (by rw [hS];exact hpi))
      (by rw [D.boundary.next_eq_finRotate]
          exact (D.mem_outerIndices _ _).mp (by rw [hS];exact hpn))
    have hq := D.boundaryFace_unique i (F q)
      ((D.mem_outerIndices _ _).mp (by rw [hS];exact hqi))
      (by rw [D.boundary.next_eq_finRotate]
          exact (D.mem_outerIndices _ _).mp (by rw [hS];exact hqn))
    exact hpq (by rw [←hS p,←hS q,hp,hq])
  · have he {i j : Fin 4} (h : S i≠S j) : F i≠F j := by
      intro hh
      exact h (by rw [←hS i,←hS j,hh])
    have hc := D.three_faces_outer_inter_le_one (F p) (F q) (F r)
      (he hpq) (he hpr) (he hqr)
    simp only [hS] at hc
    omega

theorem long_caps_inter_le_one (hB : D.B=15) {a b : Fin D.B}
    (P : D.LongCap a) (Q : D.LongCap b) (hne : a≠b ∨ P.diagonal≠Q.diagonal) :
    (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4∩DiskCovering.N23.Lower.Classification.B15ArcBlocks.window b 4).card≤1 := by
  by_contra hn
  have h := DiskCovering.N23.Lower.Classification.B15LongCaps.local_overlap_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a b P.diagonal Q.diagonal hne (by omega)
  apply D.actual_four_faces_no_conflict ![P.ear,P.outer,Q.ear,Q.outer]
    (DiskCovering.N23.Lower.Classification.B15LongCaps.fourShapes a P.diagonal b Q.diagonal) ?_ h
  intro i
  fin_cases i
  · exact P.face_indices 0
  · exact P.face_indices 1
  · exact Q.face_indices 0
  · exact Q.face_indices 1

theorem long_cap_outer_unique (hB : D.B=15) {a : Fin D.B}
    (P Q : D.LongCap a) : P.outer=Q.outer := by
  have hd : P.diagonal=Q.diagonal := by
    by_contra hn
    have h := D.long_caps_inter_le_one hB P Q (Or.inr hn)
    rw [Finset.inter_self,D.ownerArcBlock_card hB a 4 (by omega)] at h
    omega
  apply Subtype.ext
  rw [P.outer_vertices,Q.outer_vertices,hd]

def longChordStarts : Finset (Fin D.B) := Finset.univ.filter fun a=>
  VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (advance a 3))

theorem mem_longChordStarts (a : Fin D.B) : a∈D.longChordStarts ↔
    VoronoiAdjacent D.center (D.boundary.owner a) (D.boundary.owner (advance a 3)) := by
  simp only [longChordStarts,Finset.mem_filter,Finset.mem_univ,true_and]

/-- There is at most one original three-step OO chord. -/
theorem b15_long_chord_count_le_one (hB : D.B=15) : D.longChordStarts.card≤1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra hab
  have ha' := (D.mem_longChordStarts a).mp ha
  have hb' := (D.mem_longChordStarts b).mp hb
  obtain ⟨P⟩ := D.b15_long_cap_exists hB a ha'
  obtain ⟨Q⟩ := D.b15_long_cap_exists hB b hb'
  have hI := D.long_caps_inter_le_one hB P Q (Or.inl hab)
  have hu : 7≤(DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4∪DiskCovering.N23.Lower.Classification.B15ArcBlocks.window b 4).card := by
    have h := Finset.card_union_add_card_inter (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4) (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window b 4)
    rw [D.ownerArcBlock_card hB a 4 (by omega),D.ownerArcBlock_card hB b 4 (by omega)] at h
    omega
  exact D.b15_no_seven_owner_blocks hB _ _ hu
    (D.b15_owner_block_short hB a 4 (Or.inr rfl) ha')
    (D.b15_owner_block_short hB b 4 (Or.inr rfl) hb')

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
