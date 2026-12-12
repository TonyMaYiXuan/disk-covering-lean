module

public import DiskCovering.N12.Lower.Classification.InteriorLinks

@[expose] public section

/-! Boundary incidence after exposing an interior root vertex.  The new
boundary is the old boundary with its root edge replaced by two spokes.
The incidence formula is derived from the old formula and literal face
deletion; it is not an additional disk assumption. -/

namespace DiskCovering.N12.Lower.Classification

open scoped Classical

noncomputable section

namespace InteriorRoot

variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} {h : LegalDisk B I fs}
  (r : InteriorRoot h)

def RootSpoke (u v : Fin (B+I)) : Prop :=
  (u = r.vertex ∧ (v = h.rootLeft ∨ v = h.rootRight)) ∨
    ((u = h.rootLeft ∨ u = h.rootRight) ∧ v = r.vertex)

def newBoundaryPair (u v : Fin (B+I)) : Prop :=
  (boundaryPair B u.val v.val ∧ ¬ r.RootPair u v) ∨ r.RootSpoke u v

theorem rootPair_contains {u v : Fin (B+I)} (hp : r.RootPair u v) :
    containsVertex fs r.face u.val ∧ containsVertex fs r.face v.val := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨r.root_contains_left,r.root_contains_right⟩
  · exact ⟨r.root_contains_right,r.root_contains_left⟩

theorem rootSpoke_contains {u v : Fin (B+I)} (hp : r.RootSpoke u v) :
    containsVertex fs r.face u.val ∧ containsVertex fs r.face v.val := by
  rcases hp with ⟨rfl,hp⟩ | ⟨hp,rfl⟩
  · rcases hp with rfl | rfl
    · exact ⟨r.root_contains_vertex,r.root_contains_left⟩
    · exact ⟨r.root_contains_vertex,r.root_contains_right⟩
  · rcases hp with rfl | rfl
    · exact ⟨r.root_contains_left,r.root_contains_vertex⟩
    · exact ⟨r.root_contains_right,r.root_contains_vertex⟩

theorem rootPair_boundary {u v : Fin (B+I)} (hp : r.RootPair u v) :
    boundaryPair B u.val v.val := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact h.root_boundary_pair
  · exact h.root_boundary_pair_rev

theorem rootPair_not_spoke {u v : Fin (B+I)} (hp : r.RootPair u v) :
    ¬ r.RootSpoke u v := by
  rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [RootSpoke,
      r.vertex_ne_left.symm,r.vertex_ne_right.symm]

theorem rootSpoke_not_boundary {u v : Fin (B+I)} (hp : r.RootSpoke u v) :
    ¬ boundaryPair B u.val v.val := by
  rcases hp with ⟨rfl,_⟩ | ⟨_,rfl⟩
  · intro hb
    exact (not_lt_of_ge r.interior) hb.1
  · intro hb
    exact (not_lt_of_ge r.interior) hb.2.1

theorem root_pair_partition {u v : Fin (B+I)} (hne : u ≠ v) :
    (containsVertex fs r.face u.val ∧ containsVertex fs r.face v.val) ↔
      r.RootPair u v ∨ r.RootSpoke u v := by
  constructor
  · rintro ⟨hu,hv⟩
    rcases (r.root_contains_iff u).1 hu with rfl | rfl | rfl <;>
      rcases (r.root_contains_iff v).1 hv with rfl | rfl | rfl <;>
      simp_all [RootPair,RootSpoke]
  · intro hp
    rcases hp with hp | hp
    · exact r.rootPair_contains hp
    · exact r.rootSpoke_contains hp

/-- The complete incidence law for the new boundary, still on the
original site labels and remaining original face indices. -/
theorem remaining_pair_incidence (u v : Fin (B+I)) (hne : u ≠ v) :
    (r.remainingPairFaces u v).card =
      if r.newBoundaryPair u v then 1 else if r.remainingSiteAdj u v then 2 else 0 := by
  classical
  have hc := r.remaining_pair_count u v
  by_cases hp : r.RootPair u v
  · have hb := r.rootPair_boundary hp
    have hf := r.rootPair_contains hp
    have hold : pairFaceCount fs u.val v.val = 1 := by
      rw [h.pair_incidence u v hne]
      simp only [hb,ite_true]
    have hn : ¬ r.newBoundaryPair u v := by
      rintro (⟨_,hn⟩ | hs)
      · exact hn hp
      · exact r.rootPair_not_spoke hp hs
    have hna : ¬ r.remainingSiteAdj u v := by
      intro ha
      exact ((r.remainingSiteAdj_iff u v).1 ha).2 hp
    rw [ite_eq_left hf,hold] at hc
    simp only [hn,hna,ite_false]
    omega
  · by_cases hs : r.RootSpoke u v
    · have hf := r.rootSpoke_contains hs
      have hb := r.rootSpoke_not_boundary hs
      have ha : siteAdj (B+I) fs u v := ⟨hne,r.face,hf⟩
      have hold : pairFaceCount fs u.val v.val = 2 := by
        rw [h.pair_incidence u v hne]
        simp only [hb,ha,ite_false,ite_true]
      have hn : r.newBoundaryPair u v := Or.inr hs
      rw [ite_eq_left hf,hold] at hc
      simp only [hn,ite_true]
      omega
    · have hf : ¬ (containsVertex fs r.face u.val ∧ containsVertex fs r.face v.val) := by
        intro hf
        rcases (r.root_pair_partition hne).1 hf with hp' | hs'
        · exact hp hp'
        · exact hs hs'
      rw [ite_eq_right hf,Nat.add_zero] at hc
      rw [hc,h.pair_incidence u v hne]
      have hnew : r.newBoundaryPair u v ↔ boundaryPair B u.val v.val := by
        simp only [newBoundaryPair,hp,hs,not_false_eq_true,and_true,or_false]
      have hadj : r.remainingSiteAdj u v ↔ siteAdj (B+I) fs u v := by
        rw [r.remainingSiteAdj_iff]
        simp only [hp,not_false_eq_true,and_true]
      simp only [hnew,hadj]

end InteriorRoot


end
end DiskCovering.N12.Lower.Classification
