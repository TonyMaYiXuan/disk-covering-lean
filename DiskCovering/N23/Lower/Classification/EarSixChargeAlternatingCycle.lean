module

public import DiskCovering.N23.Lower.Classification.EarSixChargeAdjacentCycle

@[expose] public section

/-! The original alternating four-face cycle P0,N1,P2,N3.
A designated patch and its actual selected port fix the orientation:
that port is the incoming port of P0. All four faces and their physical
mate relations are preserved. No adjacent-patch relation is introduced. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteCyclicList DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

structure SixChargeAlternatingCycle (capPatch : PatchFace D S) (capPort : Fin 2) where
  face : Fin 4 ≃ Face D S
  adjacent : ∀ i,(spokeSystem D S).graph.Adj (face i) (face (finRotate 4 i))
  cap_face : face 0=capPatch.val
  normal_iff : ∀ i,normal D S (face i) ↔ i=1 ∨ i=3
  cap_mate : face 3=(mate D S (capPatch.val,capPort)).1

private def shift4 (s : Fin 4) : Fin 4 ≃ Fin 4 where
  toFun i := ⟨(s.val+i.val)%4,Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(i.val+4-s.val)%4,Nat.mod_lt _ (by decide)⟩
  left_inv := by
    intro i
    apply Fin.ext
    change (((s.val+i.val)%4+4-s.val)%4)=i.val
    have hs:=s.isLt
    have hi:=i.isLt
    omega
  right_inv := by
    intro i
    apply Fin.ext
    change (s.val+(i.val+4-s.val)%4)%4=i.val
    have hs:=s.isLt
    have hi:=i.isLt
    omega

private theorem shift4_zero (s : Fin 4) : shift4 s 0=s := by
  apply Fin.ext
  change (s.val+0)%4=s.val
  simpa only [Nat.add_zero] using Nat.mod_eq_of_lt s.isLt

private theorem shift4_next (s i : Fin 4) :
    shift4 s (finRotate 4 i)=finRotate 4 (shift4 s i) := by
  apply Fin.ext
  change (s.val+(finRotate 4 i).val)%4=(finRotate 4 (shift4 s i)).val
  rw [finRotate_val,finRotate_val]
  change (s.val+(i.val+1)%4)%4=((s.val+i.val)%4+1)%4
  omega

private theorem shift4_one (s : Fin 4) : shift4 s 1=finRotate 4 s := by
  have h:=shift4_next s 0
  simpa only [show finRotate 4 0=(1 : Fin 4) from by decide,shift4_zero] using h

private theorem shift4_three (s : Fin 4) : shift4 s 3=(finRotate 4).symm s := by
  apply (finRotate 4).injective
  rw [Equiv.apply_symm_apply]
  have h:=shift4_next s 3
  simpa only [show finRotate 4 3=(0 : Fin 4) from by decide,shift4_zero] using h.symm

private def reverse4 : Fin 4 ≃ Fin 4 where
  toFun i := ⟨(4-i.val)%4,Nat.mod_lt _ (by decide)⟩
  invFun i := ⟨(4-i.val)%4,Nat.mod_lt _ (by decide)⟩
  left_inv := by
    intro i
    apply Fin.ext
    change (4-(4-i.val)%4)%4=i.val
    have hi:=i.isLt
    omega
  right_inv := by
    intro i
    apply Fin.ext
    change (4-(4-i.val)%4)%4=i.val
    have hi:=i.isLt
    omega

private theorem reverse4_zero : reverse4 0=0 := by decide
private theorem reverse4_three : reverse4 3=1 := by decide
private theorem reverse4_next (i : Fin 4) :
    finRotate 4 (reverse4 (finRotate 4 i))=reverse4 i := by
  apply Fin.ext
  rw [finRotate_val]
  change ((4-(finRotate 4 i).val)%4+1)%4=(4-i.val)%4
  rw [finRotate_val]
  have hi:=i.isLt
  omega

/-- The specified physical patch port is placed on the incoming
spoke. No-patch-pair and the exact original counts force the remaining
labels to alternate; there is no cyclic-word enumeration. -/
theorem sixChargeAlternatingCycle_exists
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=2)
    (hnop : noPatchPairs D S) (fC : PatchFace D S) (jC : Fin 2) :
    Nonempty (SixChargeAlternatingCycle D S fC jC) := by
  let g : Face D S:=(mate D S (fC.val,jC)).1
  have hg : normal D S g:=hnop (fC.val,jC) fC.property
  have hadj : (spokeSystem D S).graph.Adj fC.val g:=
    (spokeSystem_adj D S _ _).mpr ⟨jC,rfl⟩
  have hF : Fintype.card (Face D S)=4 := by
    have h:=Fintype.card_congr (faceSplit D S)
    simp only [Fintype.card_sum,hn,hp] at h
    omega
  obtain ⟨xs,hnd,hlen,hfull,hedges⟩:=
    (spokeSystem D S).ordered_faces (spokeSystem_connected D S)
  obtain ⟨C⟩:=enumeration_of_list (spokeSystem D S).graph xs hnd hlen hfull hedges
  rcases C with ⟨n,hn₃,v,hv,he⟩
  have hc:=Fintype.card_congr (Equiv.ofBijective v hv)
  simp only [Fintype.card_fin,hF] at hc
  subst n
  let e₀ : Fin 4 ≃ Face D S:=Equiv.ofBijective v hv
  let e (s : Fin 4) : Fin 4 ≃ Face D S:=(shift4 s).trans e₀
  have he_adj (s i : Fin 4) :
      (spokeSystem D S).graph.Adj (e s i) (e s (finRotate 4 i)) := by
    change (spokeSystem D S).graph.Adj (v (shift4 s i))
      (v (shift4 s (finRotate 4 i)))
    rw [shift4_next]
    exact (he _ _).mpr ⟨shift4 s i,rfl⟩
  have make (r : Fin 4 ≃ Face D S)
      (hr0 : r 0=fC.val) (hr3 : r 3=g)
      (hradj : ∀ i,(spokeSystem D S).graph.Adj (r i) (r (finRotate 4 i))) :
      Nonempty (SixChargeAlternatingCycle D S fC jC) := by
    have hn3 : normal D S (r 3):=hr3.symm ▸ hg
    have hn1 : normal D S (r 1) := by
      have h:=hradj 0
      rw [show finRotate 4 0=(1 : Fin 4) from by decide] at h
      obtain ⟨j,hj⟩:=(spokeSystem_adj D S _ _).mp h
      have hn0 : ¬normal D S (r 0):=hr0.symm ▸ fC.property
      have hh:=hnop (r 0,j) hn0
      rwa [hj] at hh
    let n1 : NormalFace D S:=⟨r 1,hn1⟩
    let n3 : NormalFace D S:=⟨r 3,hn3⟩
    have hne : n1≠n3 := by
      intro hh
      have hi:=r.injective (congrArg Subtype.val hh)
      exact (by decide : (1 : Fin 4)≠3) hi
    have hset : ({n1,n3} : Finset (NormalFace D S))=Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,hn,Finset.card_pair hne]
    refine ⟨⟨r,hradj,hr0,?_,hr3⟩⟩
    intro i
    constructor
    · intro hi
      have hm : (⟨r i,hi⟩ : NormalFace D S)∈({n1,n3} : Finset (NormalFace D S)) := by
        rw [hset]
        exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hm with h1|h3
      · exact Or.inl (r.injective (congrArg Subtype.val h1))
      · exact Or.inr (r.injective (congrArg Subtype.val (Finset.mem_singleton.mp h3)))
    · rintro (h1|h3)
      · exact h1.symm ▸ hn1
      · exact h3.symm ▸ hn3
  obtain ⟨k,hk⟩:=(he fC.val g).mp hadj
  rcases Sym2.eq_iff.mp hk with ⟨hk0,hk1⟩|⟨hk0,hk1⟩
  · let r : Fin 4 ≃ Face D S:=reverse4.trans (e k)
    apply make r
    · simpa only [r,Equiv.trans_apply,reverse4_zero,e,shift4_zero,e₀,Equiv.ofBijective_apply] using hk0
    · simpa only [r,Equiv.trans_apply,reverse4_three,e,shift4_one,e₀,Equiv.ofBijective_apply] using hk1
    · intro i
      have hh:=(he_adj k (reverse4 (finRotate 4 i))).symm
      rw [reverse4_next] at hh
      exact hh
  · apply make (e (finRotate 4 k))
    · simpa only [e,Equiv.trans_apply,shift4_zero,e₀,Equiv.ofBijective_apply] using hk1
    · simpa only [e,Equiv.trans_apply,shift4_three,e₀,Equiv.ofBijective_apply,Equiv.symm_apply_apply] using hk0
    · exact he_adj (finRotate 4 k)

namespace SixChargeAlternatingCycle
variable {D S} {fC : PatchFace D S} {jC : Fin 2}
variable (C : SixChargeAlternatingCycle D S fC jC)

theorem normal_one : normal D S (C.face 1) :=
  (C.normal_iff 1).mpr (Or.inl rfl)
theorem normal_three : normal D S (C.face 3) :=
  (C.normal_iff 3).mpr (Or.inr rfl)
theorem patch_zero : ¬normal D S (C.face 0) := by
  rw [C.cap_face]
  exact fC.property
theorem patch_two : ¬normal D S (C.face 2) := by
  intro h
  rcases (C.normal_iff 2).mp h with h|h <;> cases h

theorem incoming_adjacent (i : Fin 4) :
    (spokeSystem D S).graph.Adj (C.face i) (C.face ((finRotate 4).symm i)) := by
  simpa only [Equiv.apply_symm_apply] using (C.adjacent ((finRotate 4).symm i)).symm

def incoming (i : Fin 4) : Fin 2 :=
  Classical.choose ((spokeSystem_adj D S _ _).mp (C.incoming_adjacent i))
def outgoing (i : Fin 4) : Fin 2 :=
  Classical.choose ((spokeSystem_adj D S _ _).mp (C.adjacent i))

theorem outgoing_face (i : Fin 4) :
    (mate D S (C.face i,C.outgoing i)).1=C.face (finRotate 4 i) :=
  Classical.choose_spec ((spokeSystem_adj D S _ _).mp (C.adjacent i))
theorem incoming_face (i : Fin 4) :
    (mate D S (C.face i,C.incoming i)).1=C.face ((finRotate 4).symm i) :=
  Classical.choose_spec ((spokeSystem_adj D S _ _).mp (C.incoming_adjacent i))

theorem ports_ne (i : Fin 4) : C.incoming i≠C.outgoing i := by
  intro h
  have he : C.face ((finRotate 4).symm i)=C.face (finRotate 4 i) := by
    rw [←C.incoming_face i,←C.outgoing_face i,h]
  have hi:=C.face.injective he
  apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne (by decide : 3≤4) i
  rw [←hi,Equiv.apply_symm_apply]

theorem port_cases (i : Fin 4) (j : Fin 2) :
    j=C.incoming i ∨ j=C.outgoing i := by
  have hset : ({C.incoming i,C.outgoing i} : Finset (Fin 2))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [C.ports_ne i])
  have hj : j∈({C.incoming i,C.outgoing i} : Finset (Fin 2)) := by
    rw [hset]
    exact Finset.mem_univ _
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hj

theorem distinct_ports_cases (i : Fin 4) (j k : Fin 2) (hjk : j≠k) :
    (j=C.incoming i ∧ k=C.outgoing i) ∨
      (j=C.outgoing i ∧ k=C.incoming i) := by
  rcases C.port_cases i j with hj|hj <;> rcases C.port_cases i k with hk|hk
  · exact (hjk (hj.trans hk.symm)).elim
  · exact Or.inl ⟨hj,hk⟩
  · exact Or.inr ⟨hj,hk⟩
  · exact (hjk (hj.trans hk.symm)).elim

theorem mate_outgoing (i : Fin 4) :
    mate D S (C.face i,C.outgoing i)=
      (C.face (finRotate 4 i),C.incoming (finRotate 4 i)) := by
  apply Prod.ext (C.outgoing_face i)
  apply mate_face_injective D S (C.face (finRotate 4 i))
  have hm:=congrArg Prod.fst (mate_involutive D S (C.face i,C.outgoing i))
  have he : (C.face (finRotate 4 i),(mate D S (C.face i,C.outgoing i)).2)=
      mate D S (C.face i,C.outgoing i) := Prod.ext (C.outgoing_face i).symm rfl
  dsimp only
  rw [he,hm,C.incoming_face,Equiv.symm_apply_apply]

theorem mate_incoming (i : Fin 4) :
    mate D S (C.face i,C.incoming i)=
      (C.face ((finRotate 4).symm i),C.outgoing ((finRotate 4).symm i)) := by
  have h:=C.mate_outgoing ((finRotate 4).symm i)
  simp only [Equiv.apply_symm_apply] at h
  have hh:=congrArg (mate D S) h
  rw [mate_involutive D S] at hh
  exact hh.symm

theorem port_sum (i : Fin 4) (v : Fin 2→ℝ) :
    v 0+v 1=v (C.incoming i)+v (C.outgoing i) := by
  have hset : ({C.incoming i,C.outgoing i} : Finset (Fin 2))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [C.ports_ne i])
  calc
    _=∑ j : Fin 2,v j := by rw [Fin.sum_univ_two]
    _=_ := by rw [←hset];simp [C.ports_ne i]

/-- Orientation is fixed by the original selected patch port. -/
theorem cap_incoming : C.incoming 0=jC := by
  apply mate_face_injective D S fC.val
  have h:=C.incoming_face 0
  rw [show (finRotate 4).symm 0=(3 : Fin 4) from by decide,
    C.cap_face,C.cap_mate] at h
  exact h

end SixChargeAlternatingCycle

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
