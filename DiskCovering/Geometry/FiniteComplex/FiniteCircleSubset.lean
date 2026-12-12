module

public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicList
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

/-! An embedded cycle of length at least three using only edges of a
larger simple cycle contains every vertex of that larger cycle. -/
namespace DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
open Function

theorem cyclic_embedding_surjective {n b : ℕ} (hn : 3≤n)
    (v : Fin n → Fin b) (hinj : Function.Injective v)
    (hedge : ∀ i,finRotate b (v i)=v (finRotate n i) ∨
      finRotate b (v (finRotate n i))=v i) : Function.Surjective v := by
  have hclosed (i : Fin n) : ∃ j,v j=finRotate b (v i) := by
    rcases hedge i with hf|hb
    · exact ⟨finRotate n i,hf.symm⟩
    · let p := (finRotate n).symm i
      have hp : finRotate n p=i := Equiv.apply_symm_apply _ _
      rcases hedge p with hpF|hpB
      · rw [hp] at hpF
        have he : v p=v (finRotate n i) := (finRotate b).injective (hpF.trans hb.symm)
        have hi := congrArg (finRotate n) (hinj he)
        rw [hp] at hi
        exact False.elim (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_twice_ne hn i hi.symm)
      · rw [hp] at hpB
        exact ⟨p,hpB.symm⟩
  let zero : Fin n := ⟨0,by omega⟩
  have hfull := rotate_predicate_complete (fun a : Fin b => ∃ i,v i=a)
    (by intro a ha; obtain ⟨i,rfl⟩ := ha; exact hclosed i)
    (v zero) ⟨zero,rfl⟩
  exact hfull

theorem ordered_full_value {n b : ℕ} (S : Finset (Fin b)) (hc : S.card=n)
    (hfull : S=Finset.univ) (i : Fin n) : (S.orderEmbOfFin hc i).val=i.val := by
  have h := before_orderEmb S hc i
  have he : before S ((S.orderEmbOfFin hc i).val)=(S.orderEmbOfFin hc i).val := by
    change (S.filter (fun j => j.val<(S.orderEmbOfFin hc i).val)).card=_
    have hs : S.filter (fun j => j.val<(S.orderEmbOfFin hc i).val)=
        Finset.Iio (S.orderEmbOfFin hc i) := by
      ext j
      simp only [hfull,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def]
    rw [hs,Fin.card_Iio]
  exact he.symm.trans h

end DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
