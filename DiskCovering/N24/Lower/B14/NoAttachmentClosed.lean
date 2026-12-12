module

public import DiskCovering.N24.Lower.B14.CentralEnumeration

@[expose] public section

namespace DiskCovering.N24.Lower.B14.NoAttachmentClosed
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N24.Lower.B14.NoAttachment DiskCovering.N24.Lower.B14.PlacedStress DiskCovering.N24.Lower.B14.CanonicalGuard DiskCovering.N24.Lower.B14.CentralOrientation DiskCovering.N24.Lower.B14.CentralEnumeration
open B13.CoreExtension

variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {C : CentralGeometry D}

private theorem forward : DiskCovering.N24.Lower.B14.CentralFamily.ring D C false=standard C.rim.size := by
  rw [standard,dite_eq_left (by have := C.upper; omega)]
  rfl

private theorem backward : DiskCovering.N24.Lower.B14.CentralFamily.ring D C true=DiskCovering.N24.Lower.B14.CentralOrientation.flip (DiskCovering.N24.Lower.B14.CentralFamily.ring D C false) := by
  rw [DiskCovering.N24.Lower.B14.CentralOrientation.flip,DiskCovering.N24.Lower.B14.CentralFamily.ring,DiskCovering.N24.Lower.B14.CentralFamily.ring,Finset.image_image]
  rfl

/-- An attachment-free 14-owner cover gives one real disk above a canonical
support word. The directed-edge extension identifies its central triangles,
and every face used by its integer terminal is pulled back to this cover. -/
theorem excluded (hR : R≤comparisonRadius) (hb : D.B=14) (hm : D.m=24)
    (ha : (outerNonowners C).card=0) (size : C.rim.size=8 ∨ C.rim.size=9) : False := by
  obtain ⟨c,i,noEar,word⟩ := DiskCovering.N24.Lower.B14.GuardDispatch.remaining hR hb hm ha size
  let P := frame hb c
  let A := labels D C hb hm ha P.O P.S
  let L := DiskCovering.N24.Lower.B14.CentralFamily.fromAnnulus D C hb hm ha P A
  let F := DiskCovering.N24.Lower.B14.CentralFamily.family D C L
  let G := DiskCovering.N24.Lower.B14.CentralOrientation.orient P.rev F
  let H := DiskCovering.N24.Lower.B14.CentralFamily.realization D C L
  have rimF : rim F=DiskCovering.N24.Lower.B14.CentralFamily.ring D C P.rev := DiskCovering.N24.Lower.B14.CentralFamily.annular_rim D C hb hm ha P A
  have rimG : rim G=standard C.rim.size := by
    cases rev : P.rev
    · simpa only [G,DiskCovering.N24.Lower.B14.CentralOrientation.orient,rev,Bool.false_eq_true,ite_false] using
        rimF.trans (by rw [rev,forward])
    · simp only [G,DiskCovering.N24.Lower.B14.CentralOrientation.orient,rev,ite_true,rim_flip,rimF,backward,DiskCovering.N24.Lower.B14.CentralOrientation.flip_flip,forward]
  have count : G.card=18-C.rim.size :=
    (DiskCovering.N24.Lower.B14.CentralOrientation.card P.rev).trans (DiskCovering.N24.Lower.B14.CentralFamily.family_card D C L hb hm ha)
  have degree (v : V) (deep : C.rim.size≤v.val) : 4≤(DiskCovering.N24.Lower.B14.CentralIncidence.incident G v).card := by
    change 4 ≤ (DiskCovering.N24.Lower.B14.CentralIncidence.incident (DiskCovering.N24.Lower.B14.CentralOrientation.orient P.rev F) v).card
    rw [DiskCovering.N24.Lower.B14.CentralOrientation.degree H]
    exact DiskCovering.N24.Lower.B14.CentralIncidence.annular_degree D C hb hm ha P A v deep
  obtain ⟨j,checked⟩ := all_physical (DiskCovering.N24.Lower.B14.CentralOrientation.positive H P.rev) _ size rimG count degree
  have identity := (DiskCovering.N24.Lower.B14.InnerDispatch.bound i).1
  have sk : (DiskCovering.N24.Lower.B14.InnerDispatch.route i).size=C.rim.size :=
    congrArg Prod.fst (Option.some.inj (identity.symm.trans word))
  let ix : Fin (DiskCovering.N24.Lower.B14.InnerDispatch.table (DiskCovering.N24.Lower.B14.InnerDispatch.route i).size).size :=
    j.cast (congrArg (fun k => (DiskCovering.N24.Lower.B14.InnerDispatch.table k).size) sk).symm
  apply DiskCovering.N24.Lower.B14.InnerDispatch.excludes hR hb hm ha c i noEar word ix A
  intro f mem
  have atJ : f∈(DiskCovering.N24.Lower.B14.InnerDispatch.table C.rim.size)[j.val] := by simpa [ix,sk] using mem
  have read := checked f atJ
  let u := ten (f/576-14)
  let v := ten ((f/24)%24-14)
  let w := ten (f%24-14)
  obtain ⟨ok,belongs⟩ := Bool.and_eq_true_iff.mp read
  obtain ⟨uv,uw,vw,val⟩ := of_decide_eq_true ok
  obtain ⟨t,mt,same⟩ := (Finset.checkAny_eq_true _ _).mp belongs
  obtain ⟨g,orig,matching⟩ := DiskCovering.N24.Lower.B14.CentralOrientation.vertices H P.rev mt
  have sits : g.image Prod.fst={u,v,w} := matching.trans (of_decide_eq_true same)
  rw [val]
  apply DiskCovering.N24.Lower.B14.CentralIncidence.on_source D C hb hm ha P A u v w uv uw vw g orig <;> rw [sits] <;> simp

end DiskCovering.N24.Lower.B14.NoAttachmentClosed
