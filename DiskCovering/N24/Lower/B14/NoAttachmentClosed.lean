module

public import DiskCovering.N24.Lower.B14.CentralEnumeration

@[expose] public section

namespace DiskCovering.N24.B14.NoAttachmentClosed

open NoAttachment PlacedStress CanonicalGuard CentralOrientation CentralEnumeration
open B13.CoreExtension

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

private theorem forward : CentralFamily.ring D C false=standard C.rim.size := by
  rw [standard,dite_eq_left (by have := C.upper; omega)]
  rfl

private theorem backward : CentralFamily.ring D C true=CentralOrientation.flip (CentralFamily.ring D C false) := by
  rw [CentralOrientation.flip,CentralFamily.ring,CentralFamily.ring,Finset.image_image]
  rfl

/-- An attachment-free 14-owner cover gives one real disk above a canonical
support word. The directed-edge extension identifies its central triangles,
and every face used by its integer terminal is pulled back to this cover. -/
theorem excluded (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=24)
    (ha : (outerNonowners C).card=0) (size : C.rim.size=8 ∨ C.rim.size=9) : False := by
  obtain ⟨c,i,noEar,word⟩ := GuardDispatch.remaining hR hb hm ha size
  let P := frame hb c
  let A := labels D C hb hm ha P.O P.S
  let L := CentralFamily.fromAnnulus D C hb hm ha P A
  let F := CentralFamily.family D C L
  let G := CentralOrientation.orient P.rev F
  let H := CentralFamily.realization D C L
  have rimF : rim F=CentralFamily.ring D C P.rev := CentralFamily.annular_rim D C hb hm ha P A
  have rimG : rim G=standard C.rim.size := by
    cases rev : P.rev
    · simpa only [G,CentralOrientation.orient,rev,Bool.false_eq_true,ite_false] using
        rimF.trans (by rw [rev,forward])
    · simp only [G,CentralOrientation.orient,rev,ite_true,rim_flip,rimF,backward,CentralOrientation.flip_flip,forward]
  have count : G.card=18-C.rim.size :=
    (CentralOrientation.card P.rev).trans (CentralFamily.family_card D C L hb hm ha)
  have degree (v : V) (deep : C.rim.size≤v.val) : 4≤(CentralIncidence.incident G v).card := by
    change 4 ≤ (CentralIncidence.incident (CentralOrientation.orient P.rev F) v).card
    rw [CentralOrientation.degree H]
    exact CentralIncidence.annular_degree D C hb hm ha P A v deep
  obtain ⟨j,checked⟩ := all_physical (CentralOrientation.positive H P.rev) _ size rimG count degree
  have identity := (InnerDispatch.bound i).1
  have sk : (InnerDispatch.route i).size=C.rim.size :=
    congrArg Prod.fst (Option.some.inj (identity.symm.trans word))
  let ix : Fin (InnerDispatch.table (InnerDispatch.route i).size).size :=
    j.cast (congrArg (fun k => (InnerDispatch.table k).size) sk).symm
  apply InnerDispatch.excludes hR hb hm ha c i noEar word ix A
  intro f mem
  have atJ : f∈(InnerDispatch.table C.rim.size)[j.val] := by simpa [ix,sk] using mem
  have read := checked f atJ
  let u := ten (f/576-14)
  let v := ten ((f/24)%24-14)
  let w := ten (f%24-14)
  obtain ⟨ok,belongs⟩ := Bool.and_eq_true_iff.mp read
  obtain ⟨uv,uw,vw,val⟩ := of_decide_eq_true ok
  obtain ⟨t,mt,same⟩ := (Finset.checkAny_eq_true _ _).mp belongs
  obtain ⟨g,orig,matching⟩ := CentralOrientation.vertices H P.rev mt
  have sits : g.image Prod.fst={u,v,w} := matching.trans (of_decide_eq_true same)
  rw [val]
  apply CentralIncidence.on_source D C hb hm ha P A u v w uv uw vw g orig <;> rw [sits] <;> simp

end DiskCovering.N24.B14.NoAttachmentClosed
