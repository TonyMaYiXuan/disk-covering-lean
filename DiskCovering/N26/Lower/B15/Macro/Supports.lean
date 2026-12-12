module

public import DiskCovering.N26.Lower.B15.Macro.Eight
public import DiskCovering.N26.Lower.Minimality.EightSupport

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

variable {D} in
def supportWord (steps : Fin A.rim.size → Nat) (b : Fin A.rim.size) :=
  List.ofFn (fun j : Fin A.rim.size => steps (sector A b j.val))

def SupportSteps (steps : Fin A.rim.size → Nat) : Prop :=
  ∀ i, A.supportOwner i = D.boundary.next^[steps i]
    (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i))

theorem support_address (steps : Fin A.rim.size → Nat) (h : SupportSteps D A steps)
    (b : Fin A.rim.size) (i : Nat) (hi : i≤A.rim.size) :
    A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (sector A b i)) =
      D.boundary.next^[advanceBefore (supportWord A steps b) i]
        (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)) := by
  induction i with
  | zero => simp [advanceBefore,sector]
  | succ i ih =>
    have lt : i<A.rim.size := by omega
    have nxt : sector A b (i+1)=finRotate A.rim.size (sector A b i) :=
      Function.iterate_succ_apply' _ _ _
    have prv : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (sector A b (i+1))=sector A b i := by
      rw [nxt]; exact (finRotate _).symm_apply_apply _
    rw [prv,h (sector A b i),ih lt.le,advanceBefore]
    simp only [supportWord,List.getElem?_ofFn,lt,↓reduceDIte,Option.getD_some]
    rw [Nat.add_comm,Function.iterate_add_apply]

theorem supports_chart (h8 : A.rim.size=8) (hb : D.B=15) (steps : Fin A.rim.size → Nat)
    (h : SupportSteps D A steps) (b : Fin A.rim.size) : EightChart D A h8 b (supportWord A steps b) := by
  intro z
  let first := A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)
  obtain ⟨T,hT⟩ := labelled_ring_at D A (by omega) hb (supportWord A steps b)
    (by simp [supportWord]) b first z (fun i hi => support_address D A steps h b i hi.le)
  refine ⟨T,fun i => ?_,?_⟩
  · rw [hT]
    exact lab_shell D A hb first b z (by omega) i.val (by omega)
  · rw [hT,lab_deep D A hb first b z h8]

theorem rotate_supports (steps : Fin A.rim.size → Nat) (b : Fin A.rim.size) (j : Nat) :
    (supportWord A steps b).rotate j=supportWord A steps (sector A b j) := by
  apply List.ext_getElem
  · simp [supportWord]
  · intro i h₁ h₂
    rw [List.getElem_rotate]
    simp only [supportWord,List.length_ofFn,List.getElem_ofFn]
    apply congrArg steps
    apply Fin.ext
    simp only [sector,finRotate_iterate_val,Nat.add_mod_mod,Nat.mod_add_mod]
    rw [Nat.add_assoc,Nat.add_comm j i]

/-- Any positively ordered, once-winding ring of eight original support owners
is impossible. Its central patch and outside faces may contain ears or attachments. -/
theorem eight_from_original_supports (hm : D.m=26) (hb : D.B=15) (h8 : A.rim.size=8)
    (steps : Fin A.rim.size → Nat) (h : SupportSteps D A steps) (sum : ∑ i,steps i=15)
    (cap : R≤workingUpper) : False := by
  obtain ⟨X⟩ := original_cycle D cap
  have inj := Minimality.EightSupport.support_injective D cap hm hb A X h8
  have positive (i : Fin A.rim.size) : 0<steps i := by
    by_contra! hz
    have zero : steps i=0 := by omega
    have same : i=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i := inj (by simpa [zero] using h i)
    have eq : finRotate A.rim.size i=i := by
      calc finRotate A.rim.size i = finRotate A.rim.size (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i) := congrArg _ same
           _ = i := (finRotate _).apply_symm_apply _
    exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by omega) i eq
  let b : Fin A.rim.size := ⟨0,by omega⟩
  let w := supportWord A steps b
  have sz : w.length=8 := by simp [w,supportWord,h8]
  have tot : w.sum=15 := by
    change (List.ofFn (fun i : Fin A.rim.size => steps (sector A b i.val))).sum=15
    rw [List.sum_ofFn]
    exact ((Equiv.ofBijective (rotateAt b) (rotateAt_bijective b)).sum_comp steps).trans sum
  have pos : ∀ a∈w,0<a := by
    intro a ha
    obtain ⟨i,eq⟩ : ∃ i : Fin A.rim.size, steps (sector A b i.val)=a := by
      simpa only [w,supportWord,List.mem_ofFn] using ha
    exact eq ▸ positive _
  obtain ⟨j,_,route⟩ := dispatch_eight w sz tot pos
  have spin : w.rotate j=supportWord A steps (sector A b j) := rotate_supports D A steps b j
  rw [spin] at route
  have char := supports_chart D A h8 hb steps h (sector A b j)
  rcases route with k|k
  · rw [k] at char
    exact balanced_from_chart D A hm hb h8 _ char cap
  · obtain ⟨T,_,_⟩ := char (A.rim.vertex b)
    exact refuted_sound T k cap

theorem eight_full_uncapped (hm : D.m=26) (hb : D.B=15) (h8 : A.rim.size=8)
    (full : originalBlock A.root=interiorSites D.center) (ho : IsEmpty (OwnerFace D.center))
    (cap : R≤workingUpper) : False := by
  apply eight_from_original_supports D A hm hb h8 A.advance _ _ cap
  · exact fun i => A.support_advance full ho i
  · simpa only [word,List.sum_ofFn,hb] using word_total A full ho

end
end DiskCovering.N26.Lower.B15.Macro.Residual.B15Macro
