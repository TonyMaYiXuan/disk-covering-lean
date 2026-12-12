module

public import DiskCovering.N23.Lower.Classification.EarSevenBudget

@[expose] public section

/-! The original five-face spoke cycle with two adjacent patch faces.
A designated physical patch is position 0 and its adjacent patch is
position 1. Rotation and reversal reorder only the original faces.
No graph catalogue, replacement triangulation or scalar premise is used. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteCyclicList DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

structure CapAdjacentCycle (capPatch : PatchFace D S) where
  face : Fin 5 ≃ Face D S
  adjacent : ∀ i,(spokeSystem D S).graph.Adj (face i) (face (finRotate 5 i))
  cap_face : face 0=capPatch.val
  normal_iff : ∀ i,normal D S (face i) ↔ i≠0 ∧ i≠1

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

private theorem shift5_one (s : Fin 5) : shift5 s 1=finRotate 5 s := by
  have h:=shift5_next s 0
  simpa only [show finRotate 5 0=(1 : Fin 5) from by decide,shift5_zero] using h

private theorem shift5_four (s : Fin 5) : shift5 s 4=(finRotate 5).symm s := by
  apply (finRotate 5).injective
  rw [Equiv.apply_symm_apply]
  have h:=shift5_next s 4
  simpa only [show finRotate 5 4=(0 : Fin 5) from by decide,shift5_zero] using h.symm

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
private theorem reverse5_one : reverse5 1=4 := by decide
private theorem reverse5_next (i : Fin 5) :
    finRotate 5 (reverse5 (finRotate 5 i))=reverse5 i := by
  apply Fin.ext
  rw [finRotate_val]
  change ((5-(finRotate 5 i).val)%5+1)%5=(5-i.val)%5
  rw [finRotate_val]
  have hi:=i.isLt
  omega

/-- With exactly two patch faces, a patch adjacency connects the
designated patch to the other original patch. -/
theorem cap_adjacent_patch_neighbor
    (hp : Fintype.card (PatchFace D S)=2)
    (hadj : patchAdjacent D S) (fC : PatchFace D S) :
    ∃ fP : PatchFace D S,fP≠fC ∧ (spokeSystem D S).graph.Adj fC.val fP.val := by
  obtain ⟨a,b,hab⟩:=hadj
  have hne : a≠b := fun h=>hab.ne (congrArg Subtype.val h)
  have hset : ({a,b} : Finset (PatchFace D S))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hp,Finset.card_pair hne]
  have hm : fC∈({a,b} : Finset (PatchFace D S)) := by
    rw [hset]
    exact Finset.mem_univ _
  rcases (show fC=a ∨ fC=b by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hm) with rfl|rfl
  · exact ⟨b,hne.symm,hab⟩
  · exact ⟨a,hne,hab.symm⟩

/-- Existence of the actual order P0,P1,N2,N3,N4, with any specified
original patch fixed at position 0. -/
theorem capAdjacentCycle_exists
    (hn : Fintype.card (NormalFace D S)=3)
    (hp : Fintype.card (PatchFace D S)=2)
    (hadj : patchAdjacent D S) (fC : PatchFace D S) :
    Nonempty (CapAdjacentCycle D S fC) := by
  obtain ⟨fP,hPC,hadjP⟩:=cap_adjacent_patch_neighbor D S hp hadj fC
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
  have hF : Fintype.card (Face D S)=5 := by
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
  let e₀ : Fin 5 ≃ Face D S := Equiv.ofBijective v hv
  let e (s : Fin 5) : Fin 5 ≃ Face D S := (shift5 s).trans e₀
  have he_adj (s i : Fin 5) :
      (spokeSystem D S).graph.Adj (e s i) (e s (finRotate 5 i)) := by
    change (spokeSystem D S).graph.Adj (v (shift5 s i))
      (v (shift5 s (finRotate 5 i)))
    rw [shift5_next]
    exact (he _ _).mpr ⟨shift5 s i,rfl⟩
  have make (r : Fin 5 ≃ Face D S)
      (hr0 : r 0=fC.val) (hr1 : r 1=fP.val)
      (hradj : ∀ i,(spokeSystem D S).graph.Adj (r i) (r (finRotate 5 i))) :
      Nonempty (CapAdjacentCycle D S fC) := by
    refine ⟨⟨r,hradj,hr0,?_⟩⟩
    intro i
    constructor
    · intro hi
      constructor
      · intro h
        rw [h,hr0] at hi
        exact fC.property hi
      · intro h
        rw [h,hr1] at hi
        exact fP.property hi
    · intro hi
      by_contra hnormal
      rcases honly ⟨r i,hnormal⟩ with h0|h1
      · exact hi.1 (r.injective (h0.trans hr0.symm))
      · exact hi.2 (r.injective (h1.trans hr1.symm))
  obtain ⟨k,hk⟩:=(he fC.val fP.val).mp hadjP
  rcases Sym2.eq_iff.mp hk with ⟨hk0,hk1⟩|⟨hk0,hk1⟩
  · apply make (e k)
    · simpa only [e,Equiv.trans_apply,shift5_zero,e₀,Equiv.ofBijective_apply] using hk0
    · simpa only [e,Equiv.trans_apply,shift5_one,e₀,Equiv.ofBijective_apply] using hk1
    · exact he_adj k
  · let r : Fin 5 ≃ Face D S := reverse5.trans (e (finRotate 5 k))
    apply make r
    · simpa only [r,Equiv.trans_apply,reverse5_zero,e,shift5_zero,e₀,Equiv.ofBijective_apply] using hk1
    · simpa only [r,Equiv.trans_apply,reverse5_one,e,shift5_four,e₀,Equiv.ofBijective_apply,
        Equiv.symm_apply_apply] using hk0
    · intro i
      have h:=(he_adj (finRotate 5 k) (reverse5 (finRotate 5 i))).symm
      rw [reverse5_next] at h
      exact h

namespace CapAdjacentCycle
variable {D S} {fC : PatchFace D S} (C : CapAdjacentCycle D S fC)

theorem normal_two : normal D S (C.face 2) :=
  (C.normal_iff 2).mpr (by decide)
theorem normal_three : normal D S (C.face 3) :=
  (C.normal_iff 3).mpr (by decide)
theorem normal_four : normal D S (C.face 4) :=
  (C.normal_iff 4).mpr (by decide)
theorem patch_zero : ¬normal D S (C.face 0) := by
  rw [C.cap_face]
  exact fC.property
theorem patch_one : ¬normal D S (C.face 1) := fun h=>((C.normal_iff 1).mp h).2 rfl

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
  have hi:=C.face.injective he
  apply DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne (by decide : 3≤5) i
  rw [←hi,Equiv.apply_symm_apply]

theorem port_cases (i : Fin 5) (j : Fin 2) :
    j=C.incoming i ∨ j=C.outgoing i := by
  have hset : ({C.incoming i,C.outgoing i} : Finset (Fin 2))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [C.ports_ne i])
  have hj : j∈({C.incoming i,C.outgoing i} : Finset (Fin 2)) := by
    rw [hset]
    exact Finset.mem_univ _
  simpa only [Finset.mem_insert,Finset.mem_singleton] using hj

theorem distinct_ports_cases (i : Fin 5) (j k : Fin 2) (hjk : j≠k) :
    (j=C.incoming i ∧ k=C.outgoing i) ∨
      (j=C.outgoing i ∧ k=C.incoming i) := by
  rcases C.port_cases i j with hj|hj <;> rcases C.port_cases i k with hk|hk
  · exact (hjk (hj.trans hk.symm)).elim
  · exact Or.inl ⟨hj,hk⟩
  · exact Or.inr ⟨hj,hk⟩
  · exact (hjk (hj.trans hk.symm)).elim

theorem mate_outgoing (i : Fin 5) :
    mate D S (C.face i,C.outgoing i)=
      (C.face (finRotate 5 i),C.incoming (finRotate 5 i)) := by
  apply Prod.ext (C.outgoing_face i)
  apply mate_face_injective D S (C.face (finRotate 5 i))
  have hm:=congrArg Prod.fst (mate_involutive D S (C.face i,C.outgoing i))
  have he : (C.face (finRotate 5 i),(mate D S (C.face i,C.outgoing i)).2)=
      mate D S (C.face i,C.outgoing i) := Prod.ext (C.outgoing_face i).symm rfl
  dsimp only
  rw [he,hm,C.incoming_face,Equiv.symm_apply_apply]

theorem mate_incoming (i : Fin 5) :
    mate D S (C.face i,C.incoming i)=
      (C.face ((finRotate 5).symm i),C.outgoing ((finRotate 5).symm i)) := by
  have h:=C.mate_outgoing ((finRotate 5).symm i)
  simp only [Equiv.apply_symm_apply] at h
  have hh:=congrArg (mate D S) h
  rw [mate_involutive D S] at hh
  exact hh.symm

theorem port_sum (i : Fin 5) (v : Fin 2→ℝ) :
    v 0+v 1=v (C.incoming i)+v (C.outgoing i) := by
  have hset : ({C.incoming i,C.outgoing i} : Finset (Fin 2))=Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [C.ports_ne i])
  calc
    _=∑ j : Fin 2,v j := by rw [Fin.sum_univ_two]
    _=_ := by rw [←hset];simp [C.ports_ne i]

/-- An actual normal mate of patch 0 must use its incoming port and
is exactly face 4. The outgoing mate is the other patch, face 1. -/
theorem normal_mate_position (fN : NormalFace D S) (jN jP : Fin 2)
    (hm : mate D S (fN.val,jN)=(fC.val,jP)) :
    jP=C.incoming 0 ∧ fN.val=C.face 4 := by
  have hback : mate D S (fC.val,jP)=(fN.val,jN) := by
    rw [←hm]
    exact mate_involutive D S (fN.val,jN)
  rcases C.port_cases 0 jP with hj|hj
  · refine ⟨hj,?_⟩
    have hf:=C.incoming_face 0
    rw [show (finRotate 5).symm 0=(4 : Fin 5) from by decide,
      C.cap_face,←hj,hback] at hf
    exact hf
  · have hf:=C.outgoing_face 0
    rw [show finRotate 5 0=(1 : Fin 5) from by decide,
      C.cap_face,←hj,hback] at hf
    exact (C.patch_one (hf ▸ fN.property)).elim

/-- An actual patch mate of patch 0 must be its outgoing port, with
the other physical patch's incoming port. -/
theorem patch_mate_position (fP : PatchFace D S) (jC jP : Fin 2)
    (hm : mate D S (fC.val,jC)=(fP.val,jP)) :
    jC=C.outgoing 0 ∧ fP.val=C.face 1 ∧ jP=C.incoming 1 := by
  rcases C.port_cases 0 jC with hj|hj
  · have hf:=C.incoming_face 0
    rw [show (finRotate 5).symm 0=(4 : Fin 5) from by decide,
      C.cap_face,←hj,hm] at hf
    change (fP : Face D S) = C.face 4 at hf
    exact (fP.property (hf.symm ▸ C.normal_four)).elim
  · have h:=C.mate_outgoing 0
    rw [show finRotate 5 0=(1 : Fin 5) from by decide,C.cap_face,←hj,hm] at h
    exact ⟨hj,congrArg Prod.fst h,congrArg Prod.snd h⟩

end CapAdjacentCycle

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

