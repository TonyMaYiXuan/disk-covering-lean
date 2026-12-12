module

public import DiskCovering.N23.Lower.Classification.EarSevenBudget

@[expose] public section

/-! Order the actual five-face star with two nonadjacent patch faces
and one specified patch at position zero. The construction rotates the
existing complete incidence cycle and, if necessary, reverses it. All
index identities are elementary arithmetic; no graph catalogue or
new combinatorial certificate is introduced. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteCyclicList DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

structure NonadjacentCycle (capPatch : PatchFace D S) where
  face : Fin 5 ≃ Face D S
  adjacent : ∀ i,(spokeSystem D S).graph.Adj (face i) (face (finRotate 5 i))
  cap_face : face 0=capPatch.val
  normal_iff : ∀ i,normal D S (face i) ↔ i≠0 ∧ i≠2

private def shift5 (s : Fin 5) : Fin 5 ≃ Fin 5 where
  toFun i := ⟨(s.val+i.val)%5,Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val+5-s.val)%5,Nat.mod_lt _ (by decide)⟩
  left_inv := by
    intro i
    apply Fin.ext
    change (((s.val+i.val)%5+5-s.val)%5)=i.val
    have hs:=s.isLt
    have hi:=i.isLt
    omega
  right_inv := by
    intro i
    apply Fin.ext
    change (s.val+(i.val+5-s.val)%5)%5=i.val
    have hs:=s.isLt
    have hi:=i.isLt
    omega

private theorem shift5_zero (s : Fin 5) : shift5 s 0=s := by
  apply Fin.ext
  change (s.val+0)%5=s.val
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt s.isLt

private theorem shift5_next (s i : Fin 5) :
    shift5 s (finRotate 5 i)=finRotate 5 (shift5 s i) := by
  apply Fin.ext
  change (s.val+(finRotate 5 i).val)%5=(finRotate 5 (shift5 s i)).val
  rw [finRotate_val,finRotate_val]
  change (s.val+(i.val+1)%5)%5=((s.val+i.val)%5+1)%5
  omega

private def reverse5 : Fin 5 ≃ Fin 5 where
  toFun i := ⟨(5-i.val)%5,Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(5-i.val)%5,Nat.mod_lt _ (by decide)⟩
  left_inv := by
    intro i
    apply Fin.ext
    change (5-(5-i.val)%5)%5=i.val
    have hi:=i.isLt
    omega
  right_inv := by
    intro i
    apply Fin.ext
    change (5-(5-i.val)%5)%5=i.val
    have hi:=i.isLt
    omega

private theorem reverse5_zero : reverse5 0=0 := by decide
private theorem reverse5_two : reverse5 2=3 := by decide
private theorem reverse5_next (i : Fin 5) :
    finRotate 5 (reverse5 (finRotate 5 i))=reverse5 i := by
  apply Fin.ext
  rw [finRotate_val]
  change ((5-(finRotate 5 i).val)%5+1)%5=(5-i.val)%5
  rw [finRotate_val]
  have hi:=i.isLt
  omega

private theorem normal_neighbor_of_patch (hnop : noPatchPairs D S)
    (f : PatchFace D S) {g : Face D S}
    (hadj : (spokeSystem D S).graph.Adj f.val g) : normal D S g := by
  obtain ⟨j,hj⟩ := (spokeSystem_adj D S f.val g).mp hadj
  have h:=hnop (f.val,j) f.property
  rwa [hj] at h

/-- The designated physical patch is position 0. The other patch is
position 2, so the order is P0,N1,P2,N3,N4. -/
theorem nonadjacentCycle_exists
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hnop : noPatchPairs D S) (fC : PatchFace D S) :
    Nonempty (NonadjacentCycle D S fC) := by
  have hF : Fintype.card (Face D S)=5 := by
    have h:=Fintype.card_congr (faceSplit D S)
    simp only [Fintype.card_sum,hn,hp] at h
    omega
  obtain ⟨xs,hnd,hlen,hfull,hedges⟩ :=
    (spokeSystem D S).ordered_faces (spokeSystem_connected D S)
  obtain ⟨C⟩ := enumeration_of_list (spokeSystem D S).graph xs hnd hlen hfull hedges
  rcases C with ⟨n,hn₃,v,hv,he⟩
  have hc:=Fintype.card_congr (Equiv.ofBijective v hv)
  simp only [Fintype.card_fin,hF] at hc
  subst n
  let e₀ : Fin 5 ≃ Face D S := Equiv.ofBijective v hv
  let e : Fin 5 ≃ Face D S := (shift5 (e₀.symm fC.val)).trans e₀
  have he0 : e 0=fC.val := by
    simp only [e,Equiv.trans_apply,shift5_zero,Equiv.apply_symm_apply]
  have hadj (i : Fin 5) : (spokeSystem D S).graph.Adj (e i) (e (finRotate 5 i)) := by
    change (spokeSystem D S).graph.Adj (v (shift5 (e₀.symm fC.val) i))
      (v (shift5 (e₀.symm fC.val) (finRotate 5 i)))
    rw [shift5_next]
    exact (he _ _).mpr ⟨shift5 (e₀.symm fC.val) i,rfl⟩
  have hne : ((Finset.univ : Finset (PatchFace D S)).erase fC).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem (Finset.mem_univ fC),Finset.card_univ,hp]
    norm_num
  obtain ⟨fP,hfP⟩:=hne
  have hPC : fP≠fC := (Finset.mem_erase.mp hfP).1
  have hPCv : fP.val≠fC.val := fun h=>hPC (Subtype.ext h)
  have hset : ({fC,fP} : Finset (PatchFace D S))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hp,Finset.card_pair hPC.symm]
  have honly (f : PatchFace D S) : f.val=fC.val ∨ f.val=fP.val := by
    have hmem : f∈({fC,fP} : Finset (PatchFace D S)) := by
      rw [hset]
      exact Finset.mem_univ _
    rcases Finset.mem_insert.mp hmem with h|h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h))
  have hN1 : normal D S (e 1) := by
    apply normal_neighbor_of_patch D S hnop fC
    have h:=hadj 0
    simpa only [he0,show finRotate 5 0=(1 : Fin 5) from by decide] using h
  have hN4 : normal D S (e 4) := by
    apply normal_neighbor_of_patch D S hnop fC
    have h:=(hadj 4).symm
    simpa only [he0,show finRotate 5 4=(0 : Fin 5) from by decide] using h
  let i : Fin 5 := e.symm fP.val
  have hei : e i=fP.val := e.apply_symm_apply fP.val
  have hi0 : i≠0 := by
    intro h
    rw [h] at hei
    exact hPCv (hei.symm.trans he0)
  have hi1 : i≠1 := by
    intro h
    rw [h] at hei
    exact fP.property (hei ▸ hN1)
  have hi4 : i≠4 := by
    intro h
    rw [h] at hei
    exact fP.property (hei ▸ hN4)
  have hi23 : i=2 ∨ i=3 := by
    have hi0' : i.val≠0 := fun h=>hi0 (Fin.ext h)
    have hi1' : i.val≠1 := fun h=>hi1 (Fin.ext h)
    have hi4' : i.val≠4 := fun h=>hi4 (Fin.ext h)
    have hival : i.val=2 ∨ i.val=3 := by have hi:=i.isLt;omega
    exact hival.elim (fun h=>Or.inl (Fin.ext h)) (fun h=>Or.inr (Fin.ext h))
  have make (r : Fin 5 ≃ Face D S)
      (hr0 : r 0=fC.val) (hr2 : r 2=fP.val)
      (hradj : ∀ j,(spokeSystem D S).graph.Adj (r j) (r (finRotate 5 j))) :
      Nonempty (NonadjacentCycle D S fC) := by
    refine ⟨⟨r,hradj,hr0,?_⟩⟩
    intro j
    constructor
    · intro hj
      constructor
      · intro heq
        rw [heq,hr0] at hj
        exact fC.property hj
      · intro heq
        rw [heq,hr2] at hj
        exact fP.property hj
    · intro hj
      by_contra hnormal
      rcases honly ⟨r j,hnormal⟩ with h0|h2
      · exact hj.1 (r.injective (h0.trans hr0.symm))
      · exact hj.2 (r.injective (h2.trans hr2.symm))
  rcases hi23 with hi2|hi3
  · apply make e he0
    · simpa only [hi2] using hei
    · exact hadj
  · let r : Fin 5 ≃ Face D S := reverse5.trans e
    apply make r
    · simpa only [r,Equiv.trans_apply,reverse5_zero] using he0
    · simpa only [r,Equiv.trans_apply,reverse5_two,hi3] using hei
    · intro j
      have h:=(hadj (reverse5 (finRotate 5 j))).symm
      rw [reverse5_next] at h
      exact h

namespace NonadjacentCycle
variable {D S} {fC : PatchFace D S} (C : NonadjacentCycle D S fC)

theorem normal_one : normal D S (C.face 1) :=
  (C.normal_iff 1).mpr (by decide)
theorem normal_three : normal D S (C.face 3) :=
  (C.normal_iff 3).mpr (by decide)
theorem normal_four : normal D S (C.face 4) :=
  (C.normal_iff 4).mpr (by decide)
theorem patch_zero : ¬normal D S (C.face 0) := by
  rw [C.cap_face]
  exact fC.property
theorem patch_two : ¬normal D S (C.face 2) := fun h=>((C.normal_iff 2).mp h).2 rfl

theorem incoming_adjacent (i : Fin 5) :
    (spokeSystem D S).graph.Adj (C.face i) (C.face ((finRotate 5).symm i)) := by
  simpa only [Equiv.apply_symm_apply] using (C.adjacent ((finRotate 5).symm i)).symm

def incoming (i : Fin 5) : Fin 2 :=
  Classical.choose ((spokeSystem_adj D S _ _).mp (C.incoming_adjacent i))
def outgoing (i : Fin 5) : Fin 2 :=
  Classical.choose ((spokeSystem_adj D S _ _).mp (C.adjacent i))

theorem outgoing_face (i : Fin 5) :
    (mate D S (C.face i,C.outgoing i)).1=C.face (finRotate 5 i) :=
  Classical.choose_spec ((spokeSystem_adj D S _ _).mp (C.adjacent i))
theorem incoming_face (i : Fin 5) :
    (mate D S (C.face i,C.incoming i)).1=C.face ((finRotate 5).symm i) :=
  Classical.choose_spec ((spokeSystem_adj D S _ _).mp (C.incoming_adjacent i))

theorem ports_ne (i : Fin 5) : C.incoming i≠C.outgoing i := by
  intro h
  have he : C.face ((finRotate 5).symm i)=C.face (finRotate 5 i) := by
    rw [←C.incoming_face i,←C.outgoing_face i,h]
  have hi:=(C.face.injective he)
  apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne (by decide : 3≤5) i
  rw [←hi,Equiv.apply_symm_apply]

theorem mate_outgoing (i : Fin 5) :
    mate D S (C.face i,C.outgoing i)=
      (C.face (finRotate 5 i),C.incoming (finRotate 5 i)) := by
  apply Prod.ext (C.outgoing_face i)
  apply mate_face_injective D S (C.face (finRotate 5 i))
  have hm:=congrArg Prod.fst (mate_involutive D S (C.face i,C.outgoing i))
  have he : (C.face (finRotate 5 i),(mate D S (C.face i,C.outgoing i)).2)=
      mate D S (C.face i,C.outgoing i) := Prod.ext (C.outgoing_face i).symm rfl
  change (mate D S (C.face (finRotate 5 i),(mate D S (C.face i,C.outgoing i)).2)).1=
    (mate D S (C.face (finRotate 5 i),C.incoming (finRotate 5 i))).1
  rw [he,hm,C.incoming_face,Equiv.symm_apply_apply]

theorem mate_incoming (i : Fin 5) :
    mate D S (C.face i,C.incoming i)=
      (C.face ((finRotate 5).symm i),C.outgoing ((finRotate 5).symm i)) := by
  have h:=C.mate_outgoing ((finRotate 5).symm i)
  simp only [Equiv.apply_symm_apply] at h
  rw [←h,mate_involutive]

/-- Only a two-element port sum is reordered; its physical face and
phase are unchanged. -/
theorem port_sum (i : Fin 5) (v : Fin 2→ℝ) :
    v 0+v 1=v (C.incoming i)+v (C.outgoing i) := by
  have hset : ({C.incoming i,C.outgoing i} : Finset (Fin 2))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [C.ports_ne i])
  calc
    _=∑ j : Fin 2,v j := by rw [Fin.sum_univ_two]
    _=_ := by rw [←hset];simp [C.ports_ne i]

end NonadjacentCycle

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

