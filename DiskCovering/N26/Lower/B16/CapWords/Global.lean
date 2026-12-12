module

public import DiskCovering.N26.Lower.B16.CapWords.Common
meta import DiskCovering.N26.Lower.B16.CapWords.Common

@[expose] public section

namespace DiskCovering.N26.Lower.B16.CapWords.Residual.B16CapWords
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform DiskCovering.N26.Lower.Candidate Ring.Residual.B16Ring Uniform.Residual.B16Uniform
open Caps.Residual.B16Caps.Fans DiskCovering.N26.Lower.Minimality Minimality.FullRim B15.Macro.Residual.B15Macro DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

def named (e : Bare.Residual.B16Bare.Name) := e.1==1 || e.1==2
def namedWords := (Bare.Residual.B16Bare.domain.filter named).map Prod.snd

def early (e : Bare.Residual.B16Bare.Name) : Bool :=
  match e.1 with
  | 0 | 1 | 2 | 3 | 4 => true
  | 5 => !Ring.Residual.B16Ring.Metric.consistent (ringFaces (wordPins e.2))
  | 6 => Bare.Residual.B16Bare.signedFits e.2 || simpleAll e.2
  | _ => false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem checkedEarly : Bare.Residual.B16Bare.domain.all early=true := by native_decide

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (cap : R≤workingUpper)

include hm s8 ten cap in
theorem even_forces (h : word D A hb cut=List.replicate 8 2) : Nonempty (CandidateMap D) := by
  apply Uniform.Residual.B16Uniform.Census.Macro.uniform_support_forces D A hm hb ten s8 _ cap
  intro i
  obtain ⟨k,hk⟩ := (rotateAt_bijective cut).surjective i
  have mem : Ring.Residual.B16Ring.Winding.step D A hb i∈word D A hb cut :=
    List.mem_ofFn.mpr ⟨k,congrArg (Ring.Residual.B16Ring.Winding.step D A hb) hk⟩
  rw [h] at mem
  simpa only [(List.mem_replicate.mp mem).2] using (transport D A hb i)

private theorem total_flags (ds : List Nat) (bounds : ∀v∈ds,v=1∨v=2) :
    ds.sum=ds.length+Minimality.FanRefinements.flags ds := by
  induction ds with
  | nil => simp [Minimality.FanRefinements.flags]
  | cons v ds ih =>
    have head := bounds _ (.head _)
    have tail := ih (fun i hi => bounds i (.tail _ hi))
    rcases head with rfl|rfl <;> simp [Minimality.FanRefinements.flags,List.sum_cons] at tail ⊢ <;> omega

include hm hb full cap in
theorem cap_count : Minimality.FanRefinements.capCount (fan D hb A full cut)=Fintype.card (OwnerFace D.center) := by
  let h := hops D hb A full
  have row (i : Fin A.rim.size) : Ring.Residual.B16Ring.Winding.step D A hb i=A.advance i+Minimality.FanRefinements.flags (h i) := by
    rw [←sum_eq D hb cap hm A full i]
    have both : ∀v∈h i,v=1∨v=2 := by
      intro v hv
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp hv
      exact hj ▸ one_two D hb cap hm A full ⟨i,j⟩
    simpa only [h,hops,List.length_ofFn] using total_flags (h i) both
  have total : (∑ i, Ring.Residual.B16Ring.Winding.step D A hb i)=
      (∑ i,A.advance i)+∑ i,Minimality.FanRefinements.flags (h i) := by simp_rw [row,Finset.sum_add_distrib]
  have rotate := (Equiv.ofBijective (rotateAt cut) (rotateAt_bijective cut)).sum_comp (fun i => Minimality.FanRefinements.flags (h i))
  have same : Minimality.FanRefinements.capCount (fan D hb A full cut)=∑ i,Minimality.FanRefinements.flags (h i) := by
    simpa only [Minimality.FanRefinements.capCount,fan,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
      Equiv.coe_ofBijective,h] using rotate
  have wind := Ring.Residual.B16Ring.Winding.wind_all D A hb cap hm
  have count := A.advance_sum full
  change (∑ i,A.advance i)+Fintype.card (OwnerFace D.center)=D.B at count
  omega

include hm hb s8 ten full cap in
theorem to_named :
    Nonempty (CandidateMap D) ∨ ∃ cut,word D A hb cut∈namedWords := by
  obtain ⟨b,e,member,we⟩ := Bare.Residual.B16Bare.cut_in_domain D A hm hb s8 cap
  have a := List.all_eq_true.mp checkedEarly e member
  have b₀ := Bare.Residual.B16Bare.member_ok member
  have namedHit (h : named e=true) : word D A hb b∈namedWords :=
    List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨member,h⟩,we.symm⟩
  obtain ⟨kind,t⟩ := e
  change word D A hb b=t at we
  subst t
  match kind with
  | 0 => exact Or.inl (even_forces D A hm hb b s8 ten cap (beq_iff_eq.mp b₀))
  | 1 | 2 => exact Or.inr ⟨b,namedHit rfl⟩
  | 3 => exact False.elim ((actual_word_excluded D A hb (by omega) b cap)
      (by simpa only [←pins_eq] using List.contains_iff_mem.mp b₀))
  | 4 => exact False.elim ((Spatial.Residual.B16Spatial.actual_excluded D A hb (by omega) b cap)
      (by simpa only [←pins_eq] using List.contains_iff_mem.mp b₀))
  | 5 =>
    obtain ⟨T⟩ := ring_realized D A hb (by omega) b
    have bad : Ring.Residual.B16Ring.Metric.consistent (ringFaces (positions D A hb b))=false := by simpa [early,pins_eq] using a
    exact False.elim (Bool.noConfusion (bad.symm.trans (Ring.Residual.B16Ring.Metric.actual_consistent T cap)))
  | 6 =>
    rcases Bool.or_eq_true_iff.mp a with signed|priced
    · exact False.elim (Bare.Residual.B16Bare.signed_excluded D A hm hb b s8 ten full cap signed)
    · obtain ⟨T,_⟩ := realization D A hb full b cap hm (by omega)
      exact False.elim (simple_no T (List.all_eq_true.mp priced _ (in_domain D hb cap hm A full b)) cap)
  | _+7 => simp [early] at a

end
end DiskCovering.N26.Lower.B16.CapWords.Residual.B16CapWords
