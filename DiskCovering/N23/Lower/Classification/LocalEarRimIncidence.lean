module

public import DiskCovering.N23.Lower.Classification.SixChargeRimGap
public import DiskCovering.N23.Lower.Classification.EarRimPorts

@[expose] public section

/-! Exact incidences of original central rim edges with original
central faces. A triangular face has at most two edges on this rim, and
a patch partner has two exactly when it satisfies `ShortPatch`
(`shortPatch_iff_partner_two_rim`). These are finite incidence and
orientation statements, with no triangulation catalogue and no
full-charge hypothesis.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def rimFaceEdges (g : D.Face) : Finset (Fin D.centralBoundary.size) :=
  Finset.univ.filter (fun i=>D.centralBoundary.insideFace i=g)

theorem mem_rimFaceEdges (g : D.Face) (i : Fin D.centralBoundary.size) :
    i∈rimFaceEdges D g ↔ D.centralBoundary.insideFace i=g := by
  simp only [rimFaceEdges,Finset.mem_filter,Finset.mem_univ,true_and]

private theorem rotate_closed_eq_univ {n : ℕ} (T : Finset (Fin n))
    (hne : T.Nonempty) (hnext : ∀ i∈T,finRotate n i∈T) : T=Finset.univ := by
  obtain ⟨i,hi⟩ := hne
  have hit (k : ℕ) : (finRotate n)^[k] i∈T := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hnext _ ih
  apply Finset.eq_univ_iff_forall.mpr
  intro j
  have he : (finRotate n)^[n-i.val+j.val] i=j := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    have hsum : i.val+(n-i.val+j.val)=n+j.val := by have h:=i.isLt;omega
    rw [hsum,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]
  exact he ▸ hit (n-i.val+j.val)

private theorem rim_sources_subset (g : D.Face) :
    (rimFaceEdges D g).image D.centralBoundary.vertex⊆g.val := by
  intro v hv
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
  have he := (mem_rimFaceEdges D g i).mp hi
  obtain ⟨_,_,ha,_,_,_⟩ := directed_edge_owners D.normalizedCover
    (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
  exact he ▸ ha

/-- Three rim edges on a triangle would exhaust its three vertices;
their successor-closed sources would then exhaust the entire original
rim, which has at least seven vertices.
-/
theorem rimFaceEdges_card_le_two (g : D.Face) : (rimFaceEdges D g).card≤2 := by
  have hsub := rim_sources_subset D g
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ D.centralBoundary.vertex.injective,g.card] at hc
  by_contra hnot
  have hthree : (rimFaceEdges D g).card=3 := by omega
  have himage : (rimFaceEdges D g).image D.centralBoundary.vertex=g.val :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ D.centralBoundary.vertex.injective,hthree,g.card])
  have hnext (i : Fin D.centralBoundary.size) (hi : i∈rimFaceEdges D g) :
      finRotate D.centralBoundary.size i∈rimFaceEdges D g := by
    have he := (mem_rimFaceEdges D g i).mp hi
    obtain ⟨_,_,_,hb,_,_⟩ := directed_edge_owners D.normalizedCover
      (D.centralBoundary.insideFace i) (D.centralBoundary.inside_edge i)
    rw [he,←himage] at hb
    obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp hb
    have hj' := D.centralBoundary.vertex.injective hv
    exact hj' ▸ hj
  have hfull := rotate_closed_eq_univ (rimFaceEdges D g)
    (Finset.card_pos.mp (by omega)) hnext
  rw [hfull,Finset.card_univ,Fintype.card_fin] at hthree
  have hs := D.seven_le_centralShell
  have he := D.centralBoundary_size
  omega

theorem normal_rimFaceEdges (f : NormalFace D S) :
    rimFaceEdges D f.val.val={normalIndex D S f.val f.property} := by
  ext i
  rw [mem_rimFaceEdges,Finset.mem_singleton]
  constructor
  · intro hi
    have hn : normalEdge D S i := by
      change S.site∈(D.centralBoundary.insideFace i).val
      rw [hi]
      exact f.val.property
    exact normal_index_unique D S hn (normalIndex_normal D S f.val f.property)
      (hi.trans (normalIndex_face D S f.val f.property).symm)
  · intro hi
    rw [hi]
    exact normalIndex_face D S f.val f.property

theorem patch_rimFaceEdges (f : PatchFace D S) : rimFaceEdges D f.val.val=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact f.property ⟨i,(mem_rimFaceEdges D f.val.val i).mp hi⟩

theorem central_rim_incidence_sum :
    (∑ g∈D.centralFaces,(rimFaceEdges D g).card)=D.centralBoundary.size := by
  simp only [rimFaceEdges,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  have hone (i : Fin D.centralBoundary.size) :
      (∑ g∈D.centralFaces,if D.centralBoundary.insideFace i=g then (1 : ℕ) else 0)=1 := by
    have hm : D.centralBoundary.insideFace i∈D.centralFaces :=
      (D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset i)
    simp [hm]
  simp only [hone,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one]

/-- Every original rim edge has one inside face. The normal root faces
each contribute one, and the patch root faces contribute none. -/
theorem nonroot_rim_incidence_identity :
    (∑ g : NonRootFace D S,(rimFaceEdges D g.val).card)+
      Fintype.card (NormalFace D S)=D.centralBoundary.size := by
  have hroot : (∑ f : Face D S,(rimFaceEdges D f.val).card)=
      Fintype.card (NormalFace D S) := by
    have he := Equiv.sum_comp (faceSplit D S) (fun f=>(rimFaceEdges D f.val).card)
    rw [Fintype.sum_sum_type] at he
    change (∑ f : NormalFace D S,(rimFaceEdges D f.val.val).card)+
      (∑ f : PatchFace D S,(rimFaceEdges D f.val.val).card)=
      (∑ f : Face D S,(rimFaceEdges D f.val).card) at he
    rw [←he]
    simp only [normal_rimFaceEdges,Finset.card_singleton,patch_rimFaceEdges,
      Finset.card_empty,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,mul_zero,add_zero]
  have he := Equiv.sum_comp (centralSplit D S) (fun f=>(rimFaceEdges D f.val).card)
  rw [Fintype.sum_sum_type] at he
  change (∑ f : Face D S,(rimFaceEdges D f.val).card)+
    (∑ f : NonRootFace D S,(rimFaceEdges D f.val).card)=
    (∑ f : ↥D.centralFaces,(rimFaceEdges D f.val).card) at he
  have htotal := (Finset.sum_coe_sort D.centralFaces
    (fun f => (rimFaceEdges D f).card)).trans (central_rim_incidence_sum D)
  have hsum := he.trans htotal
  rw [hroot] at hsum
  omega

theorem nonroot_rim_incidence_sum (hs : D.centralShell.card=7)
    (hn : Fintype.card (NormalFace D S)=2) :
    (∑ g : NonRootFace D S,(rimFaceEdges D g.val).card)=5 := by
  have hsum := nonroot_rim_incidence_identity D S
  have hsize := D.centralBoundary_size.trans hs
  omega

/-- Every rim edge of a partner is one of the two original edges at
its ear. This inclusion does not assert that both edges are present.
-/
theorem partner_rimFaceEdges_subset (hd : D.centralDeep.card=1)
    (f : PatchFace D S) :
    rimFaceEdges D (partner D S f).val⊆
      {(finRotate D.centralBoundary.size).symm (earIndex D S hd f),earIndex D S hd f} := by
  intro i hi
  have he := partner_rim_contains_ear D S f i
    ((mem_rimFaceEdges D _ i).mp hi)
  apply Finset.mem_insert.mpr
  rcases he with he | he
  · exact Or.inr (Finset.mem_singleton.mpr
      (D.centralBoundary.vertex.injective (he.symm.trans (earIndex_eq D S hd f).symm)))
  · exact Or.inl (by
      have hh := D.centralBoundary.vertex.injective (he.symm.trans (earIndex_eq D S hd f).symm)
      simpa only [Equiv.symm_apply_apply] using congrArg (finRotate D.centralBoundary.size).symm hh)

theorem partner_two_rim_inside (hd : D.centralDeep.card=1)
    (f : PatchFace D S) (hc : (rimFaceEdges D (partner D S f).val).card=2) :
    D.centralBoundary.insideFace ((finRotate D.centralBoundary.size).symm (earIndex D S hd f))=
      (partner D S f).val ∧
    D.centralBoundary.insideFace (earIndex D S hd f)=(partner D S f).val := by
  have hsub := partner_rimFaceEdges_subset D S hd f
  have he : rimFaceEdges D (partner D S f).val=
      {(finRotate D.centralBoundary.size).symm (earIndex D S hd f),earIndex D S hd f} := by
    have hne : (finRotate D.centralBoundary.size).symm (earIndex D S hd f)≠earIndex D S hd f := by
      intro h
      have hp := (finRotate D.centralBoundary.size).apply_symm_apply (earIndex D S hd f)
      rw [h] at hp
      exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have hsize:=D.centralBoundary.size_ge_three; omega) _ hp
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hc,Finset.card_pair hne]
  constructor
  · apply (mem_rimFaceEdges D _ _).mp
    rw [he];simp
  · apply (mem_rimFaceEdges D _ _).mp
    rw [he];simp

theorem shortPatch_iff_partner_two_rim (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (f : PatchFace D S) :
    ShortPatch D S hz f ↔ (rimFaceEdges D (partner D S f).val).card=2 := by
  constructor
  · intro hf
    have hsub : ({portEdge D S hz f.val 0,portEdge D S hz f.val 1} :
        Finset (Fin D.centralBoundary.size))⊆rimFaceEdges D (partner D S f).val := by
      intro i hi
      rcases (show i=portEdge D S hz f.val 0 ∨ i=portEdge D S hz f.val 1 by simpa using hi)
        with rfl | rfl
      · exact (mem_rimFaceEdges D _ _).mpr (hf 0)
      · exact (mem_rimFaceEdges D _ _).mpr (hf 1)
    have hne : portEdge D S hz f.val 0≠portEdge D S hz f.val 1 := by
      intro he
      exact (by decide : (0 : Fin 2)≠1)
        (nonnormal_port_injective D S hz f.property f.property he).2
    have hlow := Finset.card_le_card hsub
    simp only [Finset.card_pair hne] at hlow
    exact Nat.le_antisymm (rimFaceEdges_card_le_two D _) hlow
  · intro hc
    have hi := partner_two_rim_inside D S hd f hc
    obtain ⟨j,k,hjk,hj,hk⟩ := local_ear_ports D S hz hd f hi
    intro t
    have ht : t=j ∨ t=k := by omega
    rcases ht with rfl | rfl
    · rw [hj];exact hi.1
    · rw [hk];exact hi.2

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
