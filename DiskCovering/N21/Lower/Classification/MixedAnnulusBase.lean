module

public import DiskCovering.N21.Lower.Classification.OuterCapFour
meta import DiskCovering.N21.Lower.Classification.OuterCapFour
public import DiskCovering.N21.Lower.Classification.DeepSeparation
meta import DiskCovering.N21.Lower.Classification.DeepSeparation
public import DiskCovering.N21.Lower.Classification.BoundaryOwnerLink
meta import DiskCovering.N21.Lower.Classification.BoundaryOwnerLink

@[expose] public section

/-!
Physical boundary labels which survive cap removal.  An owner is active
precisely when it has an actual inner neighbor.  Every real BBI edge has
a forward original block of one, two, or three steps; every intermediate
owner is proved inactive by the actual cap faces.  Thus root edges join
consecutive active owners, independently of an assumed annular embedding.
-/

namespace DiskCovering.N21.Lower.Classification

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover

variable {R : ℝ} (D : StrictVoronoiCover R)

def ActiveOwner (o : Fin D.B) : Prop :=
  ∃ v∈D.interiorSites,VoronoiAdjacent D.center (D.boundary.owner o) v

def activeOwners : Finset (Fin D.B) := by
  classical
  exact Finset.univ.filter D.ActiveOwner
def activeCount : ℕ := D.activeOwners.card

theorem mem_activeOwners (o : Fin D.B) : o∈D.activeOwners ↔ D.ActiveOwner o := by
  simp [activeOwners]

theorem inactive_iff_no_inner (o : Fin D.B) : o∉D.activeOwners ↔ D.NoInnerNeighbor o := by
  simp only [D.mem_activeOwners,ActiveOwner,NoInnerNeighbor,not_exists,not_and]

theorem active_of_face (f : D.Face) {o : Fin D.B} {v : Fin D.m}
    (hvI : v∈D.interiorSites) (hvf : v∈f.val) (hof : D.boundary.owner o∈f.val) :
    o∈D.activeOwners := by
  apply (D.mem_activeOwners o).mpr
  refine ⟨v,hvI,?_⟩
  have hne : D.boundary.owner o≠v := by
    intro he
    exact (Finset.mem_sdiff.mp hvI).2 (he ▸ ((D.owner_iff _).mpr ⟨o,rfl⟩))
  exact ⟨hne,D.witness f,D.witness_nearest f hof,D.witness_nearest f hvf⟩

/-- The decoration is actual original faces.  Step zero is intentionally
not a root edge; it occurs only for an empty fan between equal guards. -/
inductive RootCap (i j : Fin D.B) where
  | edge (last_eq : j=D.boundary.next i)
  | triangle (face : D.Face)
      (face_eq : face.val={D.capSite i 0,D.capSite i 1,D.capSite i 2})
      (last_eq : j=D.capIndex i 2)
  | quadrilateral (left right : D.Face)
      (triangulation :
        (left.val={D.capSite i 0,D.capSite i 1,D.capSite i 2} ∧
          right.val={D.capSite i 0,D.capSite i 2,D.capSite i 3}) ∨
        (left.val={D.capSite i 0,D.capSite i 1,D.capSite i 3} ∧
          right.val={D.capSite i 1,D.capSite i 2,D.capSite i 3}))
      (last_eq : j=D.capIndex i 3)

namespace RootCap

variable {D} {i j : Fin D.B} (E : D.RootCap i j)

def step : ℕ := match E with
  | .edge _ => 1
  | .triangle _ _ _ => 2
  | .quadrilateral _ _ _ _ => 3

theorem step_bounds : 1≤E.step ∧ E.step≤3 := by cases E <;> simp [step]

theorem last_eq : j=(D.boundary.next)^[E.step] i := by
  cases E with
  | edge he => simpa only [step,Function.iterate_one,Function.comp_apply] using he
  | triangle f hf he => simpa [step,capIndex] using he
  | quadrilateral f g hf he => simpa [step,capIndex] using he

theorem deleted_no_inner (hB : D.B=13 ∨ D.B=14) (k : ℕ)
    (hk0 : 0<k) (hk : k<E.step) :
    D.NoInnerNeighbor ((D.boundary.next)^[k] i) := by
  cases E with
  | edge he => simp only [step] at hk; omega
  | triangle f hf he =>
      simp only [step] at hk
      have hk1 : k=1 := by omega
      subst k
      exact D.outer_ear_no_inner i f (by simpa [capSite,capIndex] using hf)
  | quadrilateral f g hdiag he =>
      simp only [step] at hk
      have hh : D.NoInnerNeighbor (D.capIndex i 1) ∧ D.NoInnerNeighbor (D.capIndex i 2) := by
        rcases hdiag with hh | hh
        · exact DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.cap_four_left_diagonal_no_inner hB i f g hh.1 hh.2
        · exact DiskCovering.N21.Lower.Classification.StrictVoronoiCover.ActualAngularCycle.cap_four_right_diagonal_no_inner hB i f g hh.1 hh.2
      have hk12 : k=1 ∨ k=2 := by omega
      rcases hk12 with rfl | rfl
      · simpa [capIndex] using hh.1
      · simpa [capIndex] using hh.2

theorem cap_face_at_root (hstep : 2≤E.step) :
    ∃ f : D.Face,D.boundary.owner i∈f.val ∧ D.boundary.owner j∈f.val ∧
      f.val⊆D.boundaryOwners := by
  cases E with
  | edge he => simp only [step] at hstep; omega
  | triangle f hf he =>
      refine ⟨f,?_,?_,?_⟩
      · rw [hf]; simp [capSite,capIndex]
      · rw [he,hf]; simp [capSite]
      · rw [hf]
        simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
        exact ⟨D.capSite_boundary i 0,D.capSite_boundary i 1,D.capSite_boundary i 2⟩
  | quadrilateral f g hdiag he =>
      rcases hdiag with hh | hh
      · refine ⟨g,?_,?_,?_⟩
        · rw [hh.2]; simp [capSite,capIndex]
        · rw [he,hh.2]; simp [capSite]
        · rw [hh.2]
          simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
          exact ⟨D.capSite_boundary i 0,D.capSite_boundary i 2,D.capSite_boundary i 3⟩
      · refine ⟨f,?_,?_,?_⟩
        · rw [hh.1]; simp [capSite,capIndex]
        · rw [he,hh.1]; simp [capSite]
        · rw [hh.1]
          simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
          exact ⟨D.capSite_boundary i 0,D.capSite_boundary i 1,D.capSite_boundary i 3⟩

include E in
/-- There is exactly one actual BBI root face at this active outer edge.
The other actual face, when present, is one of the proved BBB cap faces. -/
theorem mixed_face_unique (hij : i≠j)
    (f g : D.Face) {u v : Fin D.m}
    (hu : u∈D.interiorSites) (hv : v∈D.interiorSites)
    (huf : u∈f.val) (hvg : v∈g.val)
    (hif : D.boundary.owner i∈f.val) (hjf : D.boundary.owner j∈f.val)
    (hig : D.boundary.owner i∈g.val) (hjg : D.boundary.owner j∈g.val) : f=g := by
  by_cases hstep : E.step=1
  · have he : j=D.boundary.next i := by simpa only [hstep,Function.iterate_one] using E.last_eq
    exact D.boundary_pair_unique i f g hif (by simpa only [he] using hjf)
      hig (by simpa only [he] using hjg)
  · have hs : 2≤E.step := by have := E.step_bounds; omega
    obtain ⟨q,hiq,hjq,hqB⟩ := E.cap_face_at_root hs
    have hfq : f≠q := by
      intro he
      exact (Finset.mem_sdiff.mp hu).2 (hqB (by simpa only [he] using huf))
    have hgq : g≠q := by
      intro he
      exact (Finset.mem_sdiff.mp hv).2 (hqB (by simpa only [he] using hvg))
    rcases D.pair_faces_exhausted (D.owner_injective.ne hij) f q hfq
      hif hjf hiq hjq g hig hjg with he | he
    · exact he.symm
    · exact (hgq he).elim

end RootCap

namespace ActualAngularCycle

variable {D} (C : D.ActualAngularCycle)

theorem support_owners_active : C.supportOwners⊆D.activeOwners := by
  intro o ho
  obtain ⟨i,rfl⟩ := (C.mem_supportOwners o).mp ho
  apply D.active_of_face (C.support i).outside
    (v := C.cycle.vertex i)
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,C.vertex_is_interior i⟩
  · rw [(C.support i).outside_eq]; simp
  · rw [(C.support i).outside_eq]; simp

theorem active_count_ge_support : C.K≤D.activeCount := Finset.card_le_card C.support_owners_active

include C in
theorem active_count_six (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) : 6≤D.activeCount :=
  (C.six_le_support_count hR hB).trans C.active_count_ge_support

theorem small_root_step_gate {n : ℕ} (hn : n=13 ∨ n=14) :
    ∀ i j : Fin n,i≠j → (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i j).card+10≤n →
      j=finRotate n i ∨ j=finRotate n (finRotate n i) ∨
      j=finRotate n (finRotate n (finRotate n i)) := by
  rcases hn with rfl | rfl <;> native_decide

include C in
/-- The cap decoration is extracted for the specified short direction of
one actual outer pair; it cannot silently choose a different frame. -/
theorem root_cap_of_short_pair (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13 ∨ D.B=14) (f : D.Face) {i j : Fin D.B} (hij : i≠j)
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val)
    (hshort : (D.outerBlock i j).card+10≤D.B) : Nonempty (D.RootCap i j) := by
  have hcase := small_root_step_gate hB i j hij hshort
  have hfullB : D.B=12 ∨ D.B=13 ∨ D.B=14 := Or.inr hB
  have hsite := D.capSite_injective hB i
  have h01 := hsite.ne (by decide : (0 : Fin 4)≠1)
  have h02 := hsite.ne (by decide : (0 : Fin 4)≠2)
  have h03 := hsite.ne (by decide : (0 : Fin 4)≠3)
  have h12 := hsite.ne (by decide : (1 : Fin 4)≠2)
  have h13 := hsite.ne (by decide : (1 : Fin 4)≠3)
  have h23 := hsite.ne (by decide : (2 : Fin 4)≠3)
  rcases hcase with he | he | he
  · exact ⟨.edge (by simpa only [D.next_eq_rotate] using he)⟩
  · have he' : j=D.capIndex i 2 := by simpa [capIndex,D.next_eq_rotate] using he
    have hca : VoronoiAdjacent D.center (D.capSite i 2) (D.capSite i 0) :=
      ⟨h02.symm,D.witness f,D.witness_nearest f (by simpa [capSite,he'] using hj),
        D.witness_nearest f hi⟩
    obtain ⟨g,hg⟩ := C.actual_outer_triangle hR hfullB
      (D.capSite i 0) (D.capSite i 1) (D.capSite i 2) h01 h12 h02
      (D.capSite_boundary i 0) (D.capSite_boundary i 1) (D.capSite_boundary i 2)
      (D.owner_adjacent_next i) (D.owner_adjacent_next (D.boundary.next i)) hca
    exact ⟨.triangle g hg he'⟩
  · have he' : j=D.capIndex i 3 := by simpa [capIndex,D.next_eq_rotate] using he
    have hda : VoronoiAdjacent D.center (D.capSite i 3) (D.capSite i 0) :=
      ⟨h03.symm,D.witness f,D.witness_nearest f (by simpa [capSite,he'] using hj),
        D.witness_nearest f hi⟩
    have hquad := C.actual_outer_quadrilateral hR hfullB
      (D.capSite i 0) (D.capSite i 1) (D.capSite i 2) (D.capSite i 3)
      h01 h02 h03 h12 h13 h23
      (D.capSite_boundary i 0) (D.capSite_boundary i 1)
      (D.capSite_boundary i 2) (D.capSite_boundary i 3)
      (D.owner_adjacent_next i) (D.owner_adjacent_next (D.boundary.next i))
      (D.owner_adjacent_next (D.boundary.next (D.boundary.next i))) hda
    rcases hquad with ⟨g,h,hg,hh⟩ | ⟨g,h,hg,hh⟩
    · exact ⟨.quadrilateral g h (Or.inl ⟨hg,hh⟩) he'⟩
    · exact ⟨.quadrilateral g h (Or.inr ⟨hg,hh⟩) he'⟩

include C in
theorem actual_root_cap (hR : R≤(upperRadius : ℝ))
    (hB : D.B=13 ∨ D.B=14) (f : D.Face) {i j : Fin D.B} (hij : i≠j)
    (hi : D.boundary.owner i∈f.val) (hj : D.boundary.owner j∈f.val) :
    Nonempty (D.RootCap i j) ∨ Nonempty (D.RootCap j i) := by
  have hle : D.B≤14 := by omega
  rcases D.actual_outer_pair_short hR hle f hij hi hj with hs | hs
  · exact Or.inl (C.root_cap_of_short_pair hR hB f hij hi hj hs.2)
  · exact Or.inr (C.root_cap_of_short_pair hR hB f hij.symm hj hi hs.2)

end ActualAngularCycle

namespace RootCap

variable {D} {i j : Fin D.B} (E : D.RootCap i j)

theorem block_points_gate {n : ℕ} (hn : n=13 ∨ n=14) :
    ∀ (i : Fin n) (s : Fin 4),0<s.val →
      (DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i ((finRotate n)^[s.val] i)).card=s.val+1 ∧
      ∀ q∈DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i ((finRotate n)^[s.val] i),
        q=i ∨ q=(finRotate n)^[s.val] i ∨
          ∃ k : Fin 4,0<k.val ∧ k.val<s.val ∧ q=(finRotate n)^[k.val] i := by
  rcases hn with rfl | rfl <;> native_decide

theorem block_card (hB : D.B=13 ∨ D.B=14) :
    (D.outerBlock i j).card=E.step+1 := by
  let s : Fin 4 := ⟨E.step,by have := E.step_bounds; omega⟩
  have he : (D.boundary.next : Fin D.B→Fin D.B)=finRotate D.B := funext D.next_eq_rotate
  have hj : j=(finRotate D.B)^[s.val] i := by simpa only [he] using E.last_eq
  have hb := (block_points_gate hB i s (show 0 < s.val from E.step_bounds.1)).1
  exact (congrArg (fun x => (D.outerBlock i x).card) hj).trans hb

include E in
theorem no_active_between (hB : D.B=13 ∨ D.B=14)
    {q : Fin D.B} (hq : q∈D.outerBlock i j) (hqi : q≠i) (hqj : q≠j) :
    q∉D.activeOwners := by
  let s : Fin 4 := ⟨E.step,by have := E.step_bounds; omega⟩
  have he : (D.boundary.next : Fin D.B→Fin D.B)=finRotate D.B := funext D.next_eq_rotate
  have hj : j=(finRotate D.B)^[s.val] i := by simpa only [he] using E.last_eq
  have hq' : q∈DiskCovering.N21.Lower.Classification.OuterCapGeometry.block i ((finRotate D.B)^[s.val] i) := by
    simpa only [hj,outerBlock] using hq
  rcases (block_points_gate hB i s (show 0 < s.val from E.step_bounds.1)).2 q hq'
    with hq | hq | ⟨k,hk0,hks,hq⟩
  · exact (hqi hq).elim
  · exact (hqj (hq.trans hj.symm)).elim
  · apply (D.inactive_iff_no_inner q).mpr
    rw [hq,←he]
    exact E.deleted_no_inner hB k.val hk0 hks

include E in
theorem active_block_endpoints (hB : D.B=13 ∨ D.B=14)
    (hi : i∈D.activeOwners) (hj : j∈D.activeOwners) :
    D.outerBlock i j∩D.activeOwners={i,j} := by
  ext q
  simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hq,hqA⟩
    by_cases hqi : q=i
    · exact Or.inl hqi
    by_cases hqj : q=j
    · exact Or.inr hqj
    exact (E.no_active_between hB hq hqi hqj hqA).elim
  · rintro (he | he)
    · subst q
      exact ⟨DiskCovering.N21.Lower.Classification.OuterCapGeometry.left_mem i j,hi⟩
    · subst q
      exact ⟨DiskCovering.N21.Lower.Classification.OuterCapGeometry.right_mem i j,hj⟩

end RootCap
end StrictVoronoiCover
end
end DiskCovering.N21.Lower.Classification
