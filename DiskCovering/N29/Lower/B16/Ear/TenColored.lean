module

public import DiskCovering.N29.Lower.B16.Ear.TenBondExit
meta import DiskCovering.N29.Lower.B16.Ear.TenBondExit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

structure Painted (H : Observed D Q hb P i R) where
  ink : Fin P.size→Fin 3
  marked : ∀ j,incid H (P.inside j)={ink j}
  singleSlot : ∀ j,slots P (P.inside j)={j}
  multiplicity : ∀ x,(Finset.univ.filter (fun j=>ink j=x)).card=backed H x

attribute [local irreducible] moment in
theorem paint (H : Observed D Q hb P i R) (O : Ordered H) (ten : P.size=10)
    (row : originalRow H O=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow) : Nonempty (Painted H) := by
  let C:=onBlock D.labels.1 Q
  have none (k : Fin 3) : moment (count H) (pureSSS · k)=0:=by
    rcases (show ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 by decide) k with rfl | rfl | rfl
    · have a : (originalRow H O).a=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow.a := congrArg DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Row.a row
      change moment (count H) (pureSSS · (0:Fin 3))=0 at a
      exact a
    · have b : (originalRow H O).b=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow.b := congrArg DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Row.b row
      change moment (count H) (pureSSS · (1:Fin 3))=0 at b
      exact b
    · have c : (originalRow H O).c=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow.c := congrArg DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Row.c row
      change moment (count H) (pureSSS · (2:Fin 3))=0 at c
      exact c
  have nonempty (f) (hf : f∈C) : (incid H f).Nonempty:=by
    by_contra h
    have no:=Finset.not_nonempty_iff_eq_empty.mp h
    let k:=(kind H f).2
    have cnt:=marked H (fun u=>u.1=∅ ∧ u.2=k)
    have zero : Total (count H) (fun u=>u.1=∅ ∧ u.2=k)=0 := by
      simpa only [Total,moment,pureSSS,bit] using none k
    have dead : (C.filter (fun g=>(kind H g).1=∅ ∧ (kind H g).2=k)).card=0 :=
      cnt.symm.trans zero
    have live : f∈C.filter (fun g=>(kind H g).1=∅ ∧ (kind H g).2=k):=Finset.mem_filter.mpr ⟨hf,no,rfl⟩
    exact (Finset.card_pos.mpr ⟨f,live⟩).ne' dead
  have frame : Frame P.size:=by rw [ten];unfold Frame Function.Injective;native_decide
  have source (j : Fin P.size) : ∃ x : Fin 3,incid H (P.inside j)={x} ∧ slots P (P.inside j)={j}:=by
    obtain ⟨x,hx⟩:=nonempty _ (P.inside_mem j)
    have s : j∈slots P (P.inside j):=by simp [slots]
    have lim:=deep_slot H frame _ (P.inside_mem j) hx
    exact ⟨x,lim.2 j s,(Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr s) (by simpa using lim.1)).symm⟩
  choose ink markedAt slotAt using source
  have inject : Function.Injective P.inside:=by
    intro j k eq
    have s : slots P (P.inside j)=slots P (P.inside k):=congrArg (slots P) eq
    rw [slotAt,slotAt] at s;simpa using s
  refine ⟨⟨ink,markedAt,slotAt,?_⟩⟩
  intro x
  let J:=Finset.univ.filter (fun j=>ink j=x)
  let K:=C.filter (fun f=>(kind H f).1={x} ∧ (kind H f).2.val=1)
  have keys (j : Fin P.size) : (kind H (P.inside j)).2.val=1:=by
    change min (slots P (P.inside j)).card 2=1;rw [slotAt,Finset.card_singleton];decide
  have eq : J.image P.inside=K:=by
    ext f;constructor
    · intro m;obtain ⟨j,h,rfl⟩:=Finset.mem_image.mp m
      exact Finset.mem_filter.mpr ⟨P.inside_mem j,(markedAt j).trans (congrArg singleton (Finset.mem_filter.mp h).2),keys j⟩
    · intro m;obtain ⟨_,nm,side⟩:=Finset.mem_filter.mp m
      change min (slots P f).card 2=1 at side
      obtain ⟨j,hj⟩:=Finset.card_pos.mp (show 0<(slots P f).card by omega)
      have same:=(Finset.mem_filter.mp hj).2
      have hit : ink j=x:=Finset.singleton_injective ((markedAt j).symm.trans (same.symm ▸ nm))
      exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩,same⟩
  have cnt:=marked H (fun u=>u.1={x} ∧ u.2.val=1)
  change J.card=backed H x
  rw [←Finset.card_image_of_injective J inject,eq]
  simpa only [backed,Total,moment,paired,bit] using cnt.symm
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
