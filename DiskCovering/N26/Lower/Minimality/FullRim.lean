module

public import DiskCovering.N26.Lower.Minimality.BoundaryCaps
public import DiskCovering.N26.Lower.Classification.ActualWord
public import DiskCovering.N26.Lower.Classification.CentralBranches
public import DiskCovering.N26.Lower.B14.Catalog

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FullRim
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.N26.Lower.Classification Classification.ActualCentral
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.N26.Lower.Residual Residual.WindowWords
open scoped Classical BigOperators
noncomputable section

theorem no_owner_face {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper) (hb : D.B=14) :
    IsEmpty (OwnerFace D.center) := by
  constructor
  intro f
  have mem : f.val∈DiskCovering.N26.Lower.Minimality.BoundaryCaps26.allOwnerFaces D.center := Finset.mem_filter.mpr ⟨Finset.mem_univ _,f.property⟩
  rw [DiskCovering.N26.Lower.Minimality.BoundaryCaps26.fourteen_no_owner_face D.boundary D.normalizedCover (D.rho_lt.trans_le hR).le D.within_budget hb] at mem
  exact Finset.notMem_empty _ mem

theorem rim_size {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=14) (A : Frame D.center D.rho D.boundary)
    (full : originalBlock A.root=interiorSites D.center) : 9≤A.rim.size ∧ A.rim.size≤11 := by
  let D' := DiskCovering.N26.Lower.Classification.atCap D hR
  obtain ⟨X⟩ := (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.actual_angular_cycle_exists_of_third D') ((D.rho_lt.trans_le hR).trans (by norm_num [workingUpper]))
  obtain ⟨lo,_⟩ := (DiskCovering.N26.Lower.Classification.shell_cases X hm).1 hb
  have sub : Finset.univ.image X.cycle.vertex ⊆ originalBlock A.root ∩ shellSites D.center := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    rw [full]
    exact Finset.mem_inter.mpr ⟨mem_interiorSites.mpr (X.vertex_is_interior i),DiskCovering.N26.Lower.Classification.cycle_shell D' X i⟩
  have ct := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ X.cycle.vertex_injective,Finset.card_univ,Fintype.card_fin,
    ←A.rim.size_eq_shell_card] at ct
  have bound : A.rim.size < (interiorSites D.center).card :=
    A.root_off_rim.trans_le (le_of_eq (congrArg Finset.card full))
  have total := boundary_card_add_interior_card D.center
  rw [←D.boundary.count_eq_boundary_card] at total
  change D.B+_=D.m at total
  omega

variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def word : List ℕ := List.ofFn A.advance

theorem word_index (i : Fin A.rim.size) : (word A)[i.val]'(by simpa only [word,List.length_ofFn] using i.isLt)=A.advance i := by simp [word]

theorem word_total (full : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) :
    (word A).sum=C.count := by
  let _ : IsEmpty (OwnerFace d) := ho
  simpa only [word,List.sum_ofFn,Fintype.card_of_isEmpty,add_zero] using A.advance_sum full

/-- Every middle face has the two original owner labels in their actual positive
order along the true cut. This includes the first three faces of longer fans. -/
theorem middle_triangle (full : originalBlock A.root = interiorSites d) (ho : IsEmpty (OwnerFace d))
    (i : Fin A.rim.size) (j : Fin (A.advance i)) :
    let u := C.owner (A.ownerAt full i j.castSucc)
    let v := C.owner (A.ownerAt full i j.succ)
    let s := A.rim.vertex i
    let f := A.middleFace i j
    f.val={u,v,s} ∧ (u,v)∈directedEdges (positiveTriangle f) := by
  let P := A.star i
  have hj : j.val<P.length-3 := j.isLt
  let k : Fin (P.length-1) := ⟨j.val+1,by omega⟩
  let l : Fin P.length := ⟨j.val+1,by have := k.isLt; omega⟩
  let r : Fin P.length := ⟨j.val+2,by have := k.isLt; omega⟩
  have h₁ : A.slot i j.castSucc=l := Fin.ext rfl
  have h₂ : A.slot i j.succ=r := Fin.ext rfl
  have hu := A.ownerAt_eq full i j.castSucc
  have hv := A.ownerAt_eq full i j.succ
  rw [h₁] at hu
  rw [h₂] at hv
  change C.owner (A.ownerAt full i j.castSucc) = P.vertex l at hu
  change C.owner (A.ownerAt full i j.succ) = P.vertex r at hv
  have hs : (A.middleFace i j).val={A.rim.vertex i,P.vertex l,P.vertex r} := P.face_vertices k
  have hh : (C.owner (A.ownerAt full i j.castSucc),C.owner (A.ownerAt full i j.succ))∈
      directedEdges (positiveTriangle (A.middleFace i j)) := by
    rw [A.ownerAt_next full ho i j]
    apply DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed C A.diagram.normalized A.diagram.radius_lt_half
    · rw [hs,hu]; simp
    · rw [←A.ownerAt_next full ho i j,hs,hv]; simp
  refine ⟨?_,hh⟩
  rw [hs,hu,hv]
  ext z
  simp [or_comm,or_left_comm]

theorem join_triangle (i : Fin A.rim.size) :
    let s := A.rim.vertex i
    let t := A.rim.vertex (finRotate A.rim.size i)
    let o := C.owner (A.supportOwner i)
    let f := A.rim.outsideFace i
    f.val={o,t,s} ∧ (t,s)∈directedEdges (positiveTriangle f) := by
  constructor
  · rw [A.rim.outside_vertices,A.supportOwner_eq]
    ext z
    simp [or_comm,or_left_comm]
  · exact A.rim.outside_edge i

/-- The interior third is an actual site chosen from the opposite original
triangle. It may coincide with a nonadjacent rim vertex. -/
theorem inward_triangle (i : Fin A.rim.size) :
    let s := A.rim.vertex i
    let t := A.rim.vertex (finRotate A.rim.size i)
    let f := A.rim.insideFace i
    ∃ v, f.val={s,t,v} ∧ s≠t ∧ s≠v ∧ t≠v ∧ (s,t)∈directedEdges (positiveTriangle f) := by
  have e := A.rim.inside_edge i
  obtain ⟨v,hv,hs,ht,hst,htv,hsv,_⟩ := directed_edge_owners A.diagram.normalized _ e
  exact ⟨v,(A.rim.insideFace i).eq_three_members hst hsv htv hs ht hv,hst,hsv,htv,e⟩

theorem middle_ne_join (full : originalBlock A.root=interiorSites d)
    (i : Fin A.rim.size) (a : Fin (A.advance i)) (j : Fin A.rim.size) :
    A.middleFace i a≠A.rim.outsideFace j := by
  intro H
  have eq := congrArg (fun f : VoronoiFace d => f.val ∩ interiorSites d) H
  change (A.middleFace i a).val ∩ _= (A.rim.outsideFace j).val ∩ _ at eq
  rw [A.middle_one_shell full,A.outer_two_shell] at eq
  have e := congrArg Finset.card eq
  have ne : A.rim.vertex j≠A.rim.vertex (finRotate A.rim.size j) :=
    A.rim.vertex.injective.ne (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := A.seven; omega) j).symm
  rw [Finset.card_singleton,Finset.card_pair ne] at e
  omega

theorem inward_ne_middle (full : originalBlock A.root=interiorSites d)
    (i j : Fin A.rim.size) (k : Fin (A.advance j)) : A.rim.insideFace i≠A.middleFace j k := by
  intro H
  have sub : (A.rim.insideFace i).val⊆interiorSites d :=
    fun _ hv => full ▸ A.rim.inside_subset i hv
  rw [H] at sub
  have cnt := A.middle_one_shell full j k
  rw [Finset.inter_eq_left.mpr sub] at cnt
  have hz := congrArg Finset.card cnt
  simp [(A.middleFace j k).card] at hz

theorem inward_ne_join (full : originalBlock A.root=interiorSites d)
    (i j : Fin A.rim.size) : A.rim.insideFace i≠A.rim.outsideFace j := by
  intro H
  have sub : (A.rim.insideFace i).val⊆interiorSites d :=
    fun _ hv => full ▸ A.rim.inside_subset i hv
  rw [H] at sub
  have ss : A.rim.support j ∈ (A.rim.outsideFace j).val := by rw [A.rim.outside_vertices]; simp
  exact mem_interiorSites.mp (sub ss) (A.rim.support_outer j)

/-- The finite word catalog reads genuine advances. A fan of length at least
three supplies Block000 from its first three OOI faces regardless of its tail. -/
theorem catalog_alternative {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=14) (A : Frame D.center D.rho D.boundary)
    (full : originalBlock A.root=interiorSites D.center) :
    (∃ i,3≤A.advance i) ∨
    ∃ job∈B14.Residual.windows, ∃ start<(word A).length, ∃ rev, matchAt job.key (word A) rev start=true := by
  by_cases large : ∃ i,3≤A.advance i
  · exact Or.inl large
  right
  have small : ∀ u∈word A,u≤2 := by
    intro u hu
    have he : ∃ i,A.advance i=u := by simpa only [word,List.mem_ofFn] using hu
    obtain ⟨i,rfl⟩ := he
    by_contra! bad
    exact large ⟨i,by omega⟩
  have size := rim_size D hR hm hb A full
  have hs : 9≤(word A).length ∧ (word A).length≤11 := by simpa [word] using size
  have total := (word_total A full (no_owner_face D hR hb)).trans hb
  have ok := B14.Residual.all_pure (word A) hs total small
  obtain ⟨job,hj,start,hs,rev,hraw,_⟩ := Residual.WindowWords.read_hit (word A) B14.Residual.windows ok
  exact ⟨job,hj,start,hs,rev,hraw⟩

end
end DiskCovering.N26.Lower.Minimality.FullRim
