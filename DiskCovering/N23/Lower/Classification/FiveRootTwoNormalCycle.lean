module

public import DiskCovering.N23.Lower.Classification.EarSevenBudget

@[expose] public section

/-! The actual five-face root star with two normal faces. Rotation and
reflection put the second normal at position one or two. These are
the two incidence patterns NNPPP and NPNPP; no geometric realization
or triangulation is enumerated. All five original faces, all ten
original ports and their physical mates are retained.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

structure FiveRootTwoNormalCycle where
  face : Fin 5≃Face D S
  adjacent : ∀ i,(spokeSystem D S).graph.Adj (face i) (face (finRotate 5 i))
  separated : Bool
  normal_iff : ∀ i,normal D S (face i) ↔ i=0 ∨ i=(if separated then 2 else 1)

namespace FiveRootTwoNormalCycle

private def shift (s : Fin 5) : Fin 5≃Fin 5:=Equiv.ofBijective
  (fun i=>⟨(s.val+i.val)%5,Nat.mod_lt _ (by decide)⟩) (by
    have hinj : Function.Injective
        (fun i : Fin 5=>(⟨(s.val+i.val)%5,Nat.mod_lt _ (by decide)⟩ : Fin 5)) := by
      intro i j he
      apply Fin.ext
      have h:=congrArg Fin.val he
      have hi:=i.isLt
      have hj:=j.isLt
      have hs:=s.isLt
      dsimp only [Fin.val_mk] at h
      omega
    exact ⟨hinj,Finite.surjective_of_injective hinj⟩)

private theorem shift_zero (s : Fin 5) : shift s 0=s := by
  apply Fin.ext
  change (s.val+0)%5=s.val
  rw [Nat.add_zero]
  exact Nat.mod_eq_of_lt s.isLt

private theorem shift_next (s i : Fin 5) :
    shift s (finRotate 5 i)=finRotate 5 (shift s i) := by
  fin_cases s <;> fin_cases i <;> decide

private def reverse : Fin 5≃Fin 5:=Equiv.ofBijective ![0,4,3,2,1] (by
  have hinj : Function.Injective (![0,4,3,2,1] : Fin 5→Fin 5) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at he
  exact ⟨hinj,Finite.surjective_of_injective hinj⟩)

private theorem reverse_zero : reverse 0=0:=by decide
private theorem reverse_one : reverse 1=4:=by decide
private theorem reverse_two : reverse 2=3:=by decide
private theorem reverse_next (i : Fin 5) :
    finRotate 5 (reverse (finRotate 5 i))=reverse i := by
  fin_cases i <;> decide

end FiveRootTwoNormalCycle

open DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.FiveRootTwoNormalCycle

/-- The two normal faces and the cyclic ordering are produced from
the actual star. The final Boolean records only adjacency of those two
original normal faces, not an externally supplied combinatorial model.
-/
theorem fiveRootTwoNormalCycle_exists
    (hn : Fintype.card (NormalFace D S)=2)
    (hp : Fintype.card (PatchFace D S)=3) :
    Nonempty (FiveRootTwoNormalCycle D S) := by
    have hF : Fintype.card (Face D S)=5 := by
      have h:=Fintype.card_congr (faceSplit D S)
      simp only [Fintype.card_sum,hn,hp] at h
      omega
    obtain ⟨xs,hnd,hlen,hfull,hedges⟩:=
      (spokeSystem D S).ordered_faces (spokeSystem_connected D S)
    obtain ⟨C⟩:=enumeration_of_list (spokeSystem D S).graph xs hnd hlen hfull hedges
    rcases C with ⟨n,_,v,hv,he⟩
    have hc:=Fintype.card_congr (Equiv.ofBijective v hv)
    simp only [Fintype.card_fin,hF] at hc
    subst n
    obtain ⟨n₀,_⟩:=Finset.card_pos.mp
      (show 0<(Finset.univ : Finset (NormalFace D S)).card by rw [Finset.card_univ,hn];norm_num)
    obtain ⟨n₁,hn₁⟩:=Finset.card_pos.mp
      (show 0<((Finset.univ : Finset (NormalFace D S)).erase n₀).card by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hn]
        norm_num)
    have hne : n₁≠n₀:=(Finset.mem_erase.mp hn₁).1
    have hset : ({n₀,n₁} : Finset (NormalFace D S))=Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,hn,Finset.card_pair hne.symm]
    have honly (f : NormalFace D S) : f.val=n₀.val ∨ f.val=n₁.val := by
      have hm : f∈({n₀,n₁} : Finset (NormalFace D S)):=by rw [hset];simp
      rcases Finset.mem_insert.mp hm with h|h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h))
    let e₀ : Fin 5≃Face D S:=Equiv.ofBijective v hv
    let e : Fin 5≃Face D S:=(shift (e₀.symm n₀.val)).trans e₀
    have he0 : e 0=n₀.val := by
      simp only [e,Equiv.trans_apply,shift_zero,Equiv.apply_symm_apply]
    have hadj (i : Fin 5) : (spokeSystem D S).graph.Adj (e i) (e (finRotate 5 i)) := by
      change (spokeSystem D S).graph.Adj (v (shift (e₀.symm n₀.val) i))
        (v (shift (e₀.symm n₀.val) (finRotate 5 i)))
      rw [shift_next]
      exact (he _ _).mpr ⟨shift (e₀.symm n₀.val) i,rfl⟩
    let i : Fin 5:=e.symm n₁.val
    have hei : e i=n₁.val:=e.apply_symm_apply n₁.val
    have hi0 : i≠0 := by
      intro hi
      rw [hi] at hei
      exact hne (Subtype.ext (hei.symm.trans he0))
    have hi : i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by
      exact (show ∀ k : Fin 5, k≠0 → k=1 ∨ k=2 ∨ k=3 ∨ k=4 by decide) i hi0
    have make (r : Fin 5≃Face D S) (b : Bool)
        (hr0 : r 0=n₀.val) (hr1 : r (if b then 2 else 1)=n₁.val)
        (hradj : ∀ j,(spokeSystem D S).graph.Adj (r j) (r (finRotate 5 j))) :
        Nonempty (FiveRootTwoNormalCycle D S) := by
      refine ⟨⟨r,hradj,b,?_⟩⟩
      intro j
      constructor
      · intro hj
        rcases honly ⟨r j,hj⟩ with h0|h1
        · exact Or.inl (r.injective (h0.trans hr0.symm))
        · exact Or.inr (r.injective (h1.trans hr1.symm))
      · rintro (h0|h1)
        · rw [h0,hr0]
          exact n₀.property
        · rw [h1,hr1]
          exact n₁.property
    have hreverse (j : Fin 5) :
        (spokeSystem D S).graph.Adj ((reverse.trans e) j)
          ((reverse.trans e) (finRotate 5 j)) := by
      have h:=(hadj (reverse (finRotate 5 j))).symm
      rw [reverse_next] at h
      exact h
    rcases hi with hi|hi|hi|hi
    · exact make e false he0 (by simpa [hi] using hei) hadj
    · exact make e true he0 (by simpa [hi] using hei) hadj
    · apply make (reverse.trans e) true
      · simpa only [Equiv.trans_apply,reverse_zero] using he0
      · simpa [Equiv.trans_apply,reverse_two,hi] using hei
      · exact hreverse
    · apply make (reverse.trans e) false
      · simpa only [Equiv.trans_apply,reverse_zero] using he0
      · simpa [Equiv.trans_apply,reverse_one,hi] using hei
      · exact hreverse

namespace FiveRootTwoNormalCycle
variable {D S} (C : FiveRootTwoNormalCycle D S)

theorem incoming_adjacent (i : Fin 5) :
    (spokeSystem D S).graph.Adj (C.face i) (C.face ((finRotate 5).symm i)) := by
  simpa only [Equiv.apply_symm_apply] using (C.adjacent ((finRotate 5).symm i)).symm

def incoming (i : Fin 5) : Fin 2:=
  Classical.choose ((spokeSystem_adj D S _ _).mp (C.incoming_adjacent i))
def outgoing (i : Fin 5) : Fin 2:=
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
  have hi:=C.face.injective he
  have hn : (finRotate 5).symm i≠finRotate 5 i:=by fin_cases i <;> decide
  exact hn hi

theorem mate_outgoing (i : Fin 5) :
    mate D S (C.face i,C.outgoing i)=(C.face (finRotate 5 i),C.incoming (finRotate 5 i)) := by
  apply Prod.ext (C.outgoing_face i)
  apply mate_face_injective D S (C.face (finRotate 5 i))
  have hm:=congrArg Prod.fst (mate_involutive D S (C.face i,C.outgoing i))
  have he : (C.face (finRotate 5 i),(mate D S (C.face i,C.outgoing i)).2)=
      mate D S (C.face i,C.outgoing i):=Prod.ext (C.outgoing_face i).symm rfl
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

def phase (i : Fin 5) : ℝ:=edgePhase D S (C.face i)
theorem phase_mem (i : Fin 5) : C.phase i∈Set.Icc (0 : ℝ) (1/2):=
  edgePhase_mem D S (C.face i)
theorem phase_sum : (∑ i : Fin 5,C.phase i)≤2 := by
  change (∑ i : Fin 5,edgePhase D S (C.face i))≤2
  rw [Equiv.sum_comp C.face]
  exact edgePhase_budget D S

end FiveRootTwoNormalCycle
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
