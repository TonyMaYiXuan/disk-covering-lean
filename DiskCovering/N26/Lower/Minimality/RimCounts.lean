module

public import DiskCovering.N26.Lower.Minimality.MacroDomain

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.RimCounts
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality.EightSupport DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=15) (X : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap)))

def rimIndex (i : Fin X.cycle.length) : Fin A.rim.size := (edge_identified D cap hm hb A X i).choose

theorem corners (i : Fin X.cycle.length) :
    A.rim.vertex (rimIndex D A cap hm hb X i)=X.cycle.vertex i ∧
      A.rim.vertex (finRotate A.rim.size (rimIndex D A cap hm hb X i))=
        X.cycle.vertex (finRotate X.cycle.length i) ∧
      A.supportOwner (rimIndex D A cap hm hb X i)=(X.support i).owner :=
  (edge_identified D cap hm hb A X i).choose_spec

theorem rotates (i : Fin X.cycle.length) :
    rimIndex D A cap hm hb X (finRotate X.cycle.length i)=finRotate A.rim.size (rimIndex D A cap hm hb X i) :=
  A.rim.vertex.injective ((corners D A cap hm hb X _).1.trans (corners D A cap hm hb X i).2.1.symm)

theorem onto : Function.Bijective (rimIndex D A cap hm hb X) := by
  constructor
  · intro i j h
    exact X.cycle.vertex_injective ((corners D A cap hm hb X i).1.symm.trans
      ((congrArg A.rim.vertex h).trans (corners D A cap hm hb X j).1))
  · let f := rimIndex D A cap hm hb X
    let b : Fin X.cycle.length := ⟨0,by have := ((shell_cases X hm).2.1 hb).1; omega⟩
    have step (i : Fin X.cycle.length) : f (finRotate X.cycle.length i)=finRotate A.rim.size (f i) :=
      rotates D A cap hm hb X i
    have walk (n : ℕ) : f ((finRotate X.cycle.length)^[n] b)=(finRotate A.rim.size)^[n] (f b) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step,ih]
    intro j
    obtain ⟨a,ha⟩ := (rotateAt_bijective (f b)).surjective j
    exact ⟨(finRotate X.cycle.length)^[a.val] b,(walk a.val).trans ha⟩

variable {D} in
def taken := Finset.univ.image A.supportOwner
variable {D} in
def uniqueAt (o : Fin D.B) : Prop := ∀ i j, A.supportOwner i=o → A.supportOwner j=o → i=j
variable {D} in
def multiple := (taken A).filter fun o => ¬uniqueAt A o

include hm hb

theorem used : usedOwners X=taken A := by
  ext o
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(corners D A cap hm hb X i).2.2⟩
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨i,rfl⟩ := (onto D A cap hm hb X).surjective a
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(corners D A cap hm hb X i).2.2.symm⟩

theorem sole (o : Fin D.B) : soleSupport X o ↔ uniqueAt A o := by
  have bij := onto D A cap hm hb X
  constructor
  · intro h a b ha hh
    obtain ⟨i,rfl⟩ := bij.surjective a
    obtain ⟨j,rfl⟩ := bij.surjective b
    exact congrArg _ (h i j ((corners D A cap hm hb X i).2.2.symm.trans ha)
      ((corners D A cap hm hb X j).2.2.symm.trans hh))
  · intro h i j hi hj
    exact bij.injective (h _ _ ((corners D A cap hm hb X i).2.2.trans hi)
      ((corners D A cap hm hb X j).2.2.trans hj))

theorem repeated : repeatedOwners X=multiple A := by
  unfold repeatedOwners multiple
  rw [used D A cap hm hb X]
  refine @Finset.filter_congr (Fin D.B) (fun x => ¬soleSupport X x) (fun x => ¬uniqueAt A x)
    (fun x => @instDecidableNot _ (Classical.propDecidable (soleSupport X x)))
    (fun x => @instDecidableNot _ (Classical.propDecidable (uniqueAt A x))) (taken A) ?_
  exact fun x _ => (sole D A cap hm hb X x).not

theorem exhaustive :
    X.cycle.length=A.rim.size ∧ supported 15 A.rim.size (taken A).card (multiple A).card=true := by
  let e := Equiv.ofBijective _ (onto D A cap hm hb X)
  have size : X.cycle.length=A.rim.size := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  have ok := actual_supported (D:=atCap D cap) (C:=X)
  change supported D.B X.cycle.length (usedOwners X).card (repeatedOwners X).card=true at ok
  have usedCard : (usedOwners X).card=(taken A).card := congrArg Finset.card (used D A cap hm hb X)
  have repCard : (repeatedOwners X).card=(multiple A).card := congrArg Finset.card (repeated D A cap hm hb X)
  refine ⟨size,?_⟩
  rw [hb,size,usedCard,repCard] at ok
  exact ok

end
end DiskCovering.N26.Lower.Minimality.RimCounts
