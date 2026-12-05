module

public import DiskCovering.N26.Lower.Minimality.RimCounts
public import DiskCovering.N26.Lower.B16.Ring.Profile

@[expose] public section

namespace DiskCovering.N26.Minimality.WordDomain
open Classification Classification.ActualCentral Residual B15Macro FiniteDirectedCycles FullRim
open scoped BigOperators

def profile (w : List Nat) := B16Ring.profile (fun i : Fin w.length => pinOf (advanceBefore w i.val))
def admitted (w : List Nat) : Bool :=
  let p := profile w
  supported 15 w.length p.1 p.2 &&
    (List.finRange w.length).all fun i =>
      decide (w[i]≤4 ∧ w[i]+w[finRotate w.length i]≤5)

def domain (k : Nat) := (B16Ring.weakWords k 15).filter admitted

def residual (k : Nat) := (domain k).filter fun w =>
  (List.range k).all fun j => decide ((⟨w.rotate j,0,[]⟩ : Pattern)∉refuted)

noncomputable section
open scoped Classical
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=15) (cap : R≤workingUpper) (hm : D.m=26)

include cap hm in
theorem membership (b : Fin A.rim.size) : NineRings.word D A hb b∈domain A.rim.size := by
  let w := NineRings.word D A hb b
  let n := A.rim.size
  have hlen : w.length=A.rim.size := NineRings.length D A hb b
  have sum : w.sum=15 := NineRings.sum D A hb cap hm b
  have enum := B16Ring.words_complete w
  rw [hlen,sum] at enum
  obtain ⟨X⟩ := original_cycle D cap
  let e := Equiv.ofBijective _ (RimCounts.onto D A cap hm hb X)
  let labels : Fin w.length ≃ Fin A.rim.size := ((finCongr hlen).trans
    (Equiv.ofBijective (rotateAt b) (rotateAt_bijective b))).trans (finRotate _).symm
  let a := arcOf D hb (A.supportOwner (VoronoiAnnulusLink.previous A.rim b))
  let position := fun i : Fin w.length => pinOf (advanceBefore w i.val)
  let support := fun i : Fin X.cycle.length => (X.support i).owner
  have tag (i : Fin w.length) : a (position i)=A.supportOwner (labels i) := by
    rw [show a (position i)=_ from arc_prefix D hb _ (advanceBefore w i.val)]
    exact (support_address D A (EightSteps.step D A hb) (EightSteps.owner_transport D A hb)
      b i.val (hlen ▸ i.isLt.le)).symm
  have corr (i : Fin w.length) : a (position i)=support ((labels.trans e.symm) i) := by
    have key := (RimCounts.corners D A cap hm hb X (e.symm (labels i))).2.2
    change A.supportOwner (e (e.symm (labels i)))=support ((labels.trans e.symm) i) at key
    rw [e.apply_symm_apply] at key
    exact (tag i).trans key
  have he := B16Ring.profile_congr (p:=position) (q:=support) (labels.trans e.symm) a corr
  have nk := (RimCounts.exhaustive D A cap hm hb X).1
  have supportOK : supported 15 w.length (profile w).1 (profile w).2=true := by
    change supported 15 w.length (B16Ring.profile position).1 (B16Ring.profile position).2=true
    rw [he,hlen,←nk]
    exact B16Ring.support_profile X (show (atCap D cap).B=15 from hb)
  refine List.mem_filter.mpr ⟨enum,Bool.and_eq_true_iff.mpr ⟨supportOK,List.all_eq_true.mpr ?_⟩⟩
  intro i _
  apply decide_eq_true
  let j := sector A b i.val
  have val (t : Fin w.length) : w[t]=EightSteps.step D A hb (sector A b t.val) := by
    unfold w NineRings.word supportWord
    exact List.getElem_ofFn _
  have next : sector A b (finRotate w.length i).val=finRotate A.rim.size j := by
    let v := finCongr hlen i
    change rotateAt b (finCongr hlen (finRotate w.length i))=finRotate A.rim.size (rotateAt b v)
    rw [FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next]
  rw [val,val,next]
  exact ⟨MacroDomain.single D A hb cap hm j,MacroDomain.pair D A hb cap hm j⟩

include cap hm in
theorem surviving (b : Fin A.rim.size) : NineRings.word D A hb b∈residual A.rim.size := by
  have ct := D.boundary_add_interior
  change D.B+(TwoLayerBoundaryCount.interiorSites D.center).card=D.m at ct
  have inside := Finset.card_le_card (CentralRootBlock.originalBlock_subset A.root)
  have lt := A.root_off_rim
  have size : A.rim.size≤10 := by omega
  apply List.mem_filter.mpr
  refine ⟨membership D A hb cap hm b,List.all_eq_true.mpr ?_⟩
  intro j _
  apply decide_eq_true
  change (⟨(supportWord A (EightSteps.step D A hb) b).rotate j,0,[]⟩ : Pattern)∉refuted
  rw [rotate_supports]
  exact fun h => NineRings.excludes D A hb size (sector A b j) h cap


end
end DiskCovering.N26.Minimality.WordDomain
