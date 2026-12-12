module

public import DiskCovering.N26.Lower.Minimality.PairedFaces
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper)
open Geometry.Basic (length)
open Geometry.Radial (RadialStrictVoronoiCover)

open Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiStarArea
open scoped Classical BigOperators
noncomputable section

/-- Each nonempty proper subset of the vertices of a simple oriented cycle
contains at most one fewer consecutive edges than its cardinality. -/
private theorem cycle_internal_count {k : ℕ} {V : Type*} [DecidableEq V]
    (v : Fin k → V) (hv : Function.Injective v) (S : Finset V)
    (I : Finset (Fin k)) (hI : ∀ i ∈ I, v i ∈ S ∧ v (finRotate k i) ∈ S)
    {m : ℕ} (hm : 0 < m) (hs : S.card ≤ m) (hk : m < k) : I.card < m := by
  by_contra! hlarge
  have sub : I.image v ⊆ S := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (hI i hi).1
  have size : (I.image v).card=I.card := Finset.card_image_of_injective I hv
  have equal : I.image v = S := Finset.eq_of_subset_of_card_le sub (by omega)
  have step (i : Fin k) (hi : i ∈ I) : finRotate k i ∈ I := by
    have h := (hI i hi).2
    rw [←equal] at h
    obtain ⟨j,hj,eqv⟩ := Finset.mem_image.mp h
    simpa only [←hv eqv] using hj
  obtain ⟨start,hstart⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have allIter (t : ℕ) : (finRotate k)^[t] start ∈ I := by
    induction t with
    | zero => exact hstart
    | succ t ih => rw [Function.iterate_succ_apply']; exact step _ ih
  have isUniv : I=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    let t := k-start.val+j.val
    have he : (finRotate k)^[t] start = j := by
      apply Fin.ext
      rw [finRotate_iterate_val,show start.val+t=k+j.val by dsimp [t]; have := start.isLt; omega]
      simp [Nat.mod_eq_of_lt j.isLt]
    exact he ▸ allIter t
  have card := Finset.card_le_card sub
  rw [size,isUniv,Finset.card_univ,Fintype.card_fin] at card
  omega

/-- A true III triangle is the backside of at most two edges of a long
simple cycle. This remains valid at all shell chords and deep-site choices. -/
theorem inside_at_most_two {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (hk : 4 ≤ C.cycle.length) (f : D.Face) :
    (Finset.univ.filter (fun i => (C.support i).inside=f)).card ≤ 2 := by
  have hh := cycle_internal_count C.cycle.vertex C.cycle.vertex_injective f.val
    (Finset.univ.filter (fun i => (C.support i).inside=f)) (m := 3) (by
      intro i hi
      rw [←(Finset.mem_filter.mp hi).2,(C.support i).inside_eq]
      simp) (by decide) (D.face_card f).le (by omega)
  omega

theorem outside_at_most_one {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (hk : 3 ≤ C.cycle.length) (f : D.Face) :
    (Finset.univ.filter (fun i => (C.support i).outside=f)).card ≤ 1 := by
  let I := Finset.univ.filter (fun i => (C.support i).outside=f)
  change I.card ≤ 1
  by_cases hi : I.Nonempty
  · obtain ⟨j,hj⟩ := hi
    let S := f.val \ D.boundaryOwners
    let o := D.boundary.owner (C.support j).owner
    have ho : o ∈ D.boundaryOwners := (D.owner_iff o).2 ⟨_,rfl⟩
    have hof : o ∈ f.val := by rw [←(Finset.mem_filter.mp hj).2,(C.support j).outside_eq]; simp [o]
    have sub : S ⊆ f.val.erase o := by
      intro y hy
      obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp hy
      exact Finset.mem_erase.mpr ⟨fun e => hn (e.symm ▸ ho),hf⟩
    have hs : S.card ≤ 2 := by
      have hc := Finset.card_le_card sub
      rw [Finset.card_erase_of_mem hof,D.face_card] at hc
      exact hc
    have hh := cycle_internal_count C.cycle.vertex C.cycle.vertex_injective S I (m := 2) (by
      intro i hi
      have hmem : C.cycle.vertex i ∈ f.val ∧ C.cycle.vertex (finRotate _ i) ∈ f.val := by
        rw [←(Finset.mem_filter.mp hi).2,(C.support i).outside_eq]
        simp
      exact ⟨Finset.mem_sdiff.mpr ⟨hmem.1,C.vertex_is_interior i⟩,
        Finset.mem_sdiff.mpr ⟨hmem.2,C.vertex_is_interior _⟩⟩) (by decide) hs (by omega)
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hi]

theorem owner_of_outside {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (i : Fin C.cycle.length) (v : Fin D.m)
    (hv : v ∈ D.boundaryOwners) (hf : v ∈ (C.support i).outside.val) :
    v = D.boundary.owner (C.support i).owner := by
  rw [(C.support i).outside_eq] at hf
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with h|h|h
  · exact False.elim (C.vertex_is_interior i (h ▸ hv))
  · exact False.elim (C.vertex_is_interior _ (h ▸ hv))
  · exact h

theorem inside_ne_outside {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (i j : Fin C.cycle.length) :
    (C.support i).inside ≠ (C.support j).outside := by
  intro e
  let o := D.boundary.owner (C.support j).owner
  have hf : o ∈ (C.support i).inside.val := by rw [e,(C.support j).outside_eq]; simp [o]
  exact ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) _).mp (C.support i).insideIII o hf ((D.owner_iff o).2 ⟨_,rfl⟩)

/-- Neither face in an actual III/OII support can carry a boundary rim edge,
which has two distinct genuine boundary owners. -/
theorem support_disjoint_rim {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (h : Geometry.Radial.RadialNormalization.NormalizedCover D.center workingUpper)
    (i : Fin C.cycle.length) :
    (C.support i).inside ∉ originalRimFaces D.boundary h workingUpper_lt_half ∧
    (C.support i).outside ∉ originalRimFaces D.boundary h workingUpper_lt_half := by
  have members (j : Fin D.B) :
      let f := outerFace D.boundary h workingUpper_lt_half j
      let a := D.boundary.owner j
      let b := D.boundary.owner (D.boundary.next j)
      a ∈ f.val ∧ b ∈ f.val ∧ a ≠ b := by
    obtain ⟨_,_,ha,hb,hab,_,_,_⟩ := Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directed_edge_owners h _
      (edge_in_outerFace D.boundary h workingUpper_lt_half j)
    exact ⟨ha,hb,hab⟩
  have own (k : Fin D.B) : D.boundary.owner k ∈ D.boundaryOwners :=
    (D.owner_iff _).2 ⟨k,rfl⟩
  constructor
  · intro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    have ha := (members j).1
    rw [hj] at ha
    exact ((Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces D) _).mp (C.support i).insideIII _ ha (own j)
  · intro hi
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    obtain ⟨ha,hb,hab⟩ := members j
    rw [hj] at ha hb
    exact hab ((owner_of_outside C i _ (own j) ha).trans
      (owner_of_outside C i _ (own _) hb).symm)

end
end DiskCovering.N26.Lower.Minimality
