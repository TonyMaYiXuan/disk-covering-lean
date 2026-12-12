module

public import DiskCovering.N23.Lower.Classification.EarSevenBudget
meta import DiskCovering.N23.Lower.Classification.EarSevenBudget

@[expose] public section

/-! Ordering the actual degree-five origin star. Two adjacent patch faces
occupy the last two places after a rotation; no triangulation is enumerated.
All five original faces and all ten physical endpoint incidences remain. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

structure AdjacentCycle where
  face : Fin 5 ≃ Face D S
  adjacent : ∀ i, (spokeSystem D S).graph.Adj (face i) (face (finRotate 5 i))
  normal_iff : ∀ i, normal D S (face i) ↔ i.val<3

private def rotate5 (s i : Fin 5) : Fin 5 :=
  ⟨(s.val+2+i.val)%5,Nat.mod_lt _ (by decide)⟩

private theorem rotate5_facts (s : Fin 5) :
    Function.Bijective (rotate5 s) ∧ rotate5 s 3=s ∧ rotate5 s 4=finRotate 5 s ∧
      ∀ i,rotate5 s (finRotate 5 i)=finRotate 5 (rotate5 s i) := by
  have h : ∀ s : Fin 5,
      Function.Bijective (rotate5 s) ∧ rotate5 s 3=s ∧ rotate5 s 4=finRotate 5 s ∧
      ∀ i,rotate5 s (finRotate 5 i)=finRotate 5 (rotate5 s i) := by native_decide
  exact h s

theorem adjacentCycle_exists
    (hn : Fintype.card (NormalFace D S)=3) (hp : Fintype.card (PatchFace D S)=2)
    (hadj : patchAdjacent D S) : Nonempty (AdjacentCycle D S) := by
  have hF : Fintype.card (Face D S)=5 := by
    have h := Fintype.card_congr (faceSplit D S)
    simp only [Fintype.card_sum,hn,hp] at h
    omega
  obtain ⟨xs,hnd,hlen,hfull,hedges⟩ := (spokeSystem D S).ordered_faces (spokeSystem_connected D S)
  obtain ⟨C⟩ := enumeration_of_list (spokeSystem D S).graph xs hnd hlen hfull hedges
  rcases C with ⟨n,hn₃,v,hv,he⟩
  have hc := Fintype.card_congr (Equiv.ofBijective v hv)
  simp only [Fintype.card_fin,hF] at hc
  subst n
  obtain ⟨p,q,hpq⟩ := hadj
  obtain ⟨i,hi⟩ := (he p.val q.val).mp hpq
  have hpi : ¬normal D S (v i) ∧ ¬normal D S (v (finRotate 5 i)) := by
    rcases Sym2.eq_iff.mp hi with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · exact ⟨by simpa only [h₀] using p.property,by simpa only [h₁] using q.property⟩
    · exact ⟨by simpa only [h₀] using q.property,by simpa only [h₁] using p.property⟩
  let e : Fin 5 ≃ Face D S :=
    (Equiv.ofBijective (rotate5 i) (rotate5_facts i).1).trans (Equiv.ofBijective v hv)
  have hp₃ : ¬normal D S (e 3) := by simpa only [e,Equiv.trans_apply,Equiv.ofBijective_apply,
    (rotate5_facts i).2.1] using hpi.1
  have hp₄ : ¬normal D S (e 4) := by simpa only [e,Equiv.trans_apply,Equiv.ofBijective_apply,
    (rotate5_facts i).2.2.1] using hpi.2
  let p₃ : PatchFace D S := ⟨e 3,hp₃⟩
  let p₄ : PatchFace D S := ⟨e 4,hp₄⟩
  have hpne : p₃≠p₄ := by
    intro h
    have hh := e.injective (congrArg Subtype.val h)
    exact absurd hh (by decide)
  have hall : ({p₃,p₄} : Finset (PatchFace D S))=Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,hp,Finset.card_pair hpne]
  have honly (f : PatchFace D S) : f.val=e 3 ∨ f.val=e 4 := by
    have hm : f∈({p₃,p₄} : Finset (PatchFace D S)) := by rw [hall]; exact Finset.mem_univ f
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.elim (fun h => Or.inl (congrArg Subtype.val h))
      (fun h => Or.inr (congrArg Subtype.val h))
  refine ⟨⟨e,?_,?_⟩⟩
  · intro j
    change (spokeSystem D S).graph.Adj (v (rotate5 i j)) (v (rotate5 i (finRotate 5 j)))
    rw [(rotate5_facts i).2.2.2 j]
    exact (he _ _).mpr ⟨rotate5 i j,rfl⟩
  · intro j
    constructor
    · intro hj
      by_contra hlt
      have hcases : j=3 ∨ j=4 := by
        fin_cases j <;> first | exact (hlt (by decide)).elim | decide
      rcases hcases with rfl | rfl
      · exact hp₃ hj
      · exact hp₄ hj
    · intro hj
      by_contra hnormal
      rcases honly ⟨e j,hnormal⟩ with he₃ | he₄
      · have hh := e.injective he₃
        subst j
        exact absurd hj (by decide)
      · have hh := e.injective he₄
        subst j
        exact absurd hj (by decide)

namespace AdjacentCycle
variable {D S} (C : AdjacentCycle D S)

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
    rw [←C.incoming_face,←C.outgoing_face,h]
  have hi := C.face.injective he
  have hn : (finRotate 5).symm i≠finRotate 5 i := by fin_cases i <;> decide
  exact hn hi

def port (i : Fin 5) : Fin 2 ≃ Fin 2 :=
  Equiv.ofBijective ![C.incoming i,C.outgoing i] (by
    have hi : Function.Injective (![C.incoming i,C.outgoing i] : Fin 2 → Fin 2) := by
      intro j k h
      fin_cases j <;> fin_cases k
      · rfl
      · exact (C.ports_ne i (by simpa using h)).elim
      · exact (C.ports_ne i (by simpa using h.symm)).elim
      · rfl
    exact ⟨hi,Finite.surjective_of_injective hi⟩)

@[simp] theorem port_zero (i : Fin 5) : C.port i 0=C.incoming i := rfl
@[simp] theorem port_one (i : Fin 5) : C.port i 1=C.outgoing i := rfl

theorem mate_outgoing (i : Fin 5) :
    mate D S (C.face i,C.outgoing i)=(C.face (finRotate 5 i),C.incoming (finRotate 5 i)) := by
  apply Prod.ext (C.outgoing_face i)
  apply mate_face_injective D S (C.face (finRotate 5 i))
  have hm := congrArg Prod.fst (mate_involutive D S (C.face i,C.outgoing i))
  have he : (C.face (finRotate 5 i),(mate D S (C.face i,C.outgoing i)).2)=
      mate D S (C.face i,C.outgoing i) := Prod.ext (C.outgoing_face i).symm rfl
  dsimp only
  rw [he,hm,C.incoming_face,Equiv.symm_apply_apply]

theorem mate_incoming (i : Fin 5) :
    mate D S (C.face i,C.incoming i)=(C.face ((finRotate 5).symm i),C.outgoing ((finRotate 5).symm i)) := by
  have h := C.mate_outgoing ((finRotate 5).symm i)
  simp only [Equiv.apply_symm_apply] at h
  rw [← h,mate_involutive D S]

def normalFace (i : Fin 3) : NormalFace D S :=
  ⟨C.face ⟨i.val,by omega⟩,(C.normal_iff _).mpr i.isLt⟩

def patchFace (i : Fin 2) : PatchFace D S :=
  ⟨C.face ⟨i.val+3,by omega⟩,by
    intro h
    have hh : i.val+3<3 := (C.normal_iff _).mp h
    omega⟩

def normalEquiv : Fin 3 ≃ NormalFace D S := Equiv.ofBijective C.normalFace (by
  constructor
  · intro i j hij
    have h := C.face.injective (congrArg Subtype.val hij)
    exact Fin.ext (congrArg (fun x : Fin 5 => x.val) h)
  · intro f
    let i := C.face.symm f.val
    have hi : i.val<3 := (C.normal_iff i).mp (by simpa only [i,Equiv.apply_symm_apply] using f.property)
    refine ⟨⟨i.val,hi⟩,?_⟩
    apply Subtype.ext
    change C.face ⟨i.val,by omega⟩=f.val
    simp only [Fin.eta,i,Equiv.apply_symm_apply])

def patchEquiv : Fin 2 ≃ PatchFace D S := Equiv.ofBijective C.patchFace (by
  constructor
  · intro i j hij
    have h := congrArg Fin.val (C.face.injective (congrArg Subtype.val hij))
    apply Fin.ext
    simpa only [patchFace,Fin.val_mk,Nat.add_right_cancel_iff] using h
  · intro f
    let i := C.face.symm f.val
    have hi : ¬i.val<3 := fun h => f.property (by
      have hh := (C.normal_iff i).mpr h
      simpa only [i,Equiv.apply_symm_apply] using hh)
    refine ⟨⟨i.val-3,by have := i.isLt; omega⟩,?_⟩
    apply Subtype.ext
    change C.face ⟨i.val-3+3,by omega⟩=f.val
    have he : (⟨i.val-3+3,by omega⟩ : Fin 5)=i := Fin.ext (by change i.val-3+3=i.val; omega)
    rw [he]
    exact C.face.apply_symm_apply f.val)

end AdjacentCycle
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
