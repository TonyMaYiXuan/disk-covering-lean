module

public import DiskCovering.N23.Lower.Residual.B14ActualUniform
public import DiskCovering.N23.Lower.Geometry.BoundaryClusterBudget
meta import DiskCovering.N23.Lower.Residual.B14ActualUniform
meta import DiskCovering.N23.Lower.Geometry.BoundaryClusterBudget

@[expose] public section

/-! The fourteen previously unsafe cap-free DBM words all have adjacent
three-face fans. Their seven genuine boundary owners lie within 3ρ of the
one original OII witness. The continuous radial cluster budget excludes
them without accepting an unsafe short-arc implication. -/
namespace DiskCovering.N23.Lower.Residual.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (b14_no_radial_seven_cluster boundary_face_witness_radial)
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (capCount centralBoundary fanLength fanOwner fanOwner_first fanOwner_iterate fanOwner_last fanOwners fanOwners_close outsideCentral supportOwner support_face_vertices)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open DiskCovering.Geometry.Basic (length_vsub_swap length_vsub_triangle)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem fanOwner_first_next (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size) :
    D.fanOwner hq (finRotate D.centralBoundary.size i) 0=
      (finRotate D.B)^[D.fanLength i] (D.fanOwner hq i 0) := by
  rw [D.fanOwner_first,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply,
    ←D.fanOwner_last hq i,D.fanOwner_iterate hq hc]
  rfl

private theorem advance_seven_injective (a : Fin 14) :
    Function.Injective (fun k : Fin 7=>(a.val+k.val)%14) := by
  have h : ∀ a : Fin 14,Function.Injective (fun k : Fin 7=>(a.val+k.val)%14) := by
    native_decide
  exact h a

theorem first_seven_owners_injective (hB : D.B=14) (a : Fin D.B) :
    Function.Injective (fun k : Fin 7=>(finRotate D.B)^[k.val] a) := by
  intro i j hij
  have h:=congrArg Fin.val hij
  simp only [finRotate_iterate_val,hB] at h
  exact advance_seven_injective (Fin.cast hB a) h

theorem seven_owners_in_adjacent_three_fans (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size)
    (hi : D.fanLength i=3)
    (hj : D.fanLength (finRotate D.centralBoundary.size i)=3) :
    ∃ K : Finset (Fin D.B),K.card=7 ∧
      K⊆D.fanOwners hq i∪D.fanOwners hq (finRotate D.centralBoundary.size i) := by
  let start:=D.fanOwner hq i 0
  let label : Fin 7→Fin D.B:=fun k=>(finRotate D.B)^[k.val] start
  let K:=Finset.univ.image label
  have hK : K.card=7 := by
    dsimp only [K]
    rw [Finset.card_image_of_injective _ ((first_seven_owners_injective D) hB start),
      Finset.card_univ,Fintype.card_fin]
  refine ⟨K,hK,?_⟩
  intro o ho
  obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp ho
  by_cases hk : k.val≤3
  · apply Finset.mem_union_left
    apply Finset.mem_image.mpr
    refine ⟨⟨k.val,by rw [hi];omega⟩,Finset.mem_univ _,?_⟩
    exact D.fanOwner_iterate hq hc i _
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨⟨k.val-3,by rw [hj];have hlt:=k.isLt;omega⟩,Finset.mem_univ _,?_⟩
    rw [D.fanOwner_iterate hq hc,(fanOwner_first_next D) hq hc]
    rw (config := {occs := .pos [1]}) [hi]
    rw [←Function.iterate_add_apply]
    change (finRotate D.B)^[k.val-3+3] start=(finRotate D.B)^[k.val] start
    rw [Nat.sub_add_cancel (by omega)]

/-- The two original shallow sites and their original supporting owner
share one original face witness. This is the extra geometry missing from
the numerical-only short-arc checker. -/
theorem b14_no_adjacent_three_fans (hB : D.B=14)
    (hq : D.outsideCentral.card=0) (hc : D.capCount=0)
    (i : Fin D.centralBoundary.size)
    (hi : D.fanLength i=3)
    (hj : D.fanLength (finRotate D.centralBoundary.size i)=3) : False := by
  obtain ⟨K,hK,hsub⟩:=(seven_owners_in_adjacent_three_fans D) hB hq hc i hi hj
  let f:=D.centralBoundary.outsideFace i
  have hO : D.boundary.owner (D.supportOwner i)∈f.val := by
    rw [D.support_face_vertices]
    simp
  have hS : D.centralBoundary.vertex i∈f.val := by
    rw [D.support_face_vertices]
    simp
  have hT : D.centralBoundary.vertex (finRotate D.centralBoundary.size i)∈f.val := by
    rw [D.support_face_vertices]
    simp
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b14_no_radial_seven_cluster D) hB K hK (D.witness f)
    ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.boundary_face_witness_radial D) f (D.supportOwner i) hO)
  intro o ho
  rcases Finset.mem_union.mp (hsub ho) with ho | ho
  · have hnear:=D.fanOwners_close hq i o ho
    have hw:=D.witness_rod_length f hS
    have ht:=length_vsub_triangle (D.center (D.boundary.owner o))
      (D.center (D.centralBoundary.vertex i)) (D.witness f)
    rw [length_vsub_swap (D.center (D.centralBoundary.vertex i)) (D.witness f)] at ht
    linarith
  · have hnear:=D.fanOwners_close hq (finRotate D.centralBoundary.size i) o ho
    have hw:=D.witness_rod_length f hT
    have ht:=length_vsub_triangle (D.center (D.boundary.owner o))
      (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i))) (D.witness f)
    rw [length_vsub_swap (D.center (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)))
      (D.witness f)] at ht
    linarith

end
end DiskCovering.N23.Lower.Residual.Classification.StrictVoronoiCover

namespace DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles

/-- This finite gate is just fourteen fixed words under their explicit
dihedral actions. It contains no geometric or numerical certificate. -/
def unsafePairCheck : Bool:=decide (∀ a : Fin 6→Fin 3,
  Admissible (complete a) →
    (selectSymmetry (complete a)).word (complete a)∈unclosedWords →
      ∃ i : Fin 7,complete a i=3 ∧ complete a (finRotate 7 i)=3)

theorem unsafe_pair_checked : unsafePairCheck=true := by native_decide

theorem unsafe_has_three_pair (f : Fan) (hf : Admissible f)
    (h : (selectSymmetry f).word f∈unclosedWords) :
    ∃ i : Fin 7,f i=3 ∧ f (finRotate 7 i)=3 := by
  obtain ⟨a,ha⟩:=complete_of_admissible f hf
  have checked := unsafe_pair_checked
  unfold unsafePairCheck at checked
  have hchecked : ∀ a : Fin 6 → Fin 3, Admissible (complete a) →
      (selectSymmetry (complete a)).word (complete a) ∈ unclosedWords →
        ∃ i : Fin 7, complete a i = 3 ∧ complete a (finRotate 7 i) = 3 :=
    of_decide_eq_true checked
  have hh := hchecked a
  rw [ha] at hh
  exact hh hf h
end DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue

namespace DiskCovering.N23.Lower.Residual.B14ActualAnnulus.Data
open DiskCovering.N23.Lower.Classification DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Residual.Classification.StrictVoronoiCover DiskCovering.N23.Lower.Residual.B14AnnulusCatalogue
open scoped Classical
noncomputable section
variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.B14ActualAnnulus.Data D)

theorem unsafe_word_excludes
    (h : (selectSymmetry P.fan).word P.fan∈unclosedWords) : False := by
  obtain ⟨i,hi,hj⟩:=unsafe_has_three_pair P.fan P.fan_admissible h
  apply (DiskCovering.N23.Lower.Residual.Classification.StrictVoronoiCover.b14_no_adjacent_three_fans D) P.boundary P.outside P.caps (P.rimIndex i)
  · exact hi
  · rw [P.rimIndex_next]
    exact hj

include P in
/-- All cap-free seven-shallow, two-deep B14 covers are excluded, with
the genuine uniform central certificate and the new continuous cluster
argument covering complementary cases. No residual DBM row is assumed. -/
theorem excludes (hz : D.centralDeep.card=2) : False :=
  P.unsafe_word_excludes (P.nonuniform_remaining hz)

end
end DiskCovering.N23.Lower.Residual.B14ActualAnnulus.Data
