module

public import DiskCovering.N26.Lower.Minimality.Fourteen
meta import DiskCovering.N26.Lower.Minimality.Fourteen

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.EightSupport
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Rod (orient orient_cyclic)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical
noncomputable section

private theorem support_check : ∀ k v : Fin 9,
    DiskCovering.N26.Lower.Classification.supported 15 8 k.val v.val=true → k.val=8 ∧ v.val=0 := by native_decide

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (hR : R≤workingUpper) (hm : D.m=26)
  (hb : D.B=15) (A : Frame D.center D.rho D.boundary)
  (X : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (DiskCovering.N26.Lower.Classification.atCap D hR)))

include hm hb

theorem circle_in_block (j : Fin X.cycle.length) : X.cycle.vertex j∈originalBlock A.root :=
  DiskCovering.N26.Lower.Minimality.BlockCycle.actual_subset_mid D hR hm (Or.inr (Or.inl hb)) A X j

omit hb in
/-- Both faces are the original faces on the two sides. The III inside
third is in the central block by the two different original entries. -/
theorem edge_identified_mid (branches : D.B=14 ∨ D.B=15 ∨ D.B=16 ∨ D.B=17) (i : Fin X.cycle.length) :
    ∃ j : Fin A.rim.size,
      A.rim.vertex j=X.cycle.vertex i ∧
      A.rim.vertex (finRotate A.rim.size j)=X.cycle.vertex (finRotate X.cycle.length i) ∧
      A.supportOwner j=(X.support i).owner := by
  let T := X.support i
  let a := X.cycle.vertex i
  let b := X.cycle.vertex (finRotate X.cycle.length i)
  let z := T.innerThird
  let o := D.boundary.owner T.owner
  have aQ : a∈originalBlock A.root := DiskCovering.N26.Lower.Minimality.BlockCycle.actual_subset_mid D hR hm branches A X i
  have bQ : b∈originalBlock A.root := DiskCovering.N26.Lower.Minimality.BlockCycle.actual_subset_mid D hR hm branches A X _
  have ain : a∈T.inside.val := by rw [T.inside_eq]; simp [a]
  have bin : b∈T.inside.val := by rw [T.inside_eq]; simp [b]
  have zin : z∈T.inside.val := by rw [T.inside_eq]; simp [z]
  have zI := mem_interiorSites.mpr (((DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.mem_IIIfaces (DiskCovering.N26.Lower.Classification.atCap D hR)) T.inside).mp T.insideIII z zin)
  have pair := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne T.inside T.inside_eq
  have near {v : Fin D.m} (hz : v≠z) (hv : v∈T.inside.val) : VoronoiAdjacent D.center v z :=
    ⟨hz,T.inside.witness,T.inside.witness_mem D.normalizedCover.no_three_collinear v hv,
      T.inside.witness_mem D.normalizedCover.no_three_collinear z zin⟩
  have zQ := DiskCovering.N26.Lower.Minimality.AttachmentGraph.two_entries A.root ⟨z,zI⟩ ⟨a,originalBlock_subset A.root aQ⟩
    ⟨b,originalBlock_subset A.root bQ⟩ aQ bQ (fun e => T.edge_ne (congrArg Subtype.val e))
    (near pair.2.1 ain) (near pair.2.2 bin)
  have so : o∈unitBoundaryCells D.center := D.boundary.owner_boundary T.owner
  have oQ : o∉originalBlock A.root := fun mem => mem_interiorSites.mp (originalBlock_subset A.root mem) so
  have ing : (a,b)∈directedEdges (positiveTriangle T.inside) :=
    DiskCovering.Geometry.Radial.BoundaryFaceOrientation.directed_edge_of_third_left D.normalizedCover T.inside pair.1 pair.2.1 pair.2.2
      ain bin zin T.inner_side_positive
  have outside : T.outside.val={a,b,o} := T.outside_eq
  have aout : a∈T.outside.val := by rw [outside]; simp
  have bout : b∈T.outside.val := by rw [outside]; simp
  have oout : o∈T.outside.val := by rw [outside]; simp
  have trio := DiskCovering.N26.Lower.Minimality.FullRim.triple_ne T.outside T.outside_eq
  have back : (b,a)∈directedEdges (positiveTriangle T.outside) := by
    apply DiskCovering.Geometry.Radial.BoundaryFaceOrientation.directed_edge_of_third_left D.normalizedCover T.outside trio.1.symm
      trio.2.2 trio.2.1 bout aout oout
    change 0<orient (D.center b) (D.center a) (D.center o)
    rw [orient_swap,←orient_cyclic (D.center a) (D.center b) (D.center o)]
    exact neg_pos.mpr T.owner_side_negative
  have mem : (a,b) ∈ rim D.center (originalBlock A.root) := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_biUnion.mpr
      refine ⟨T.inside,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,ing⟩
      intro v hv
      rw [T.inside_eq] at hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl|rfl <;> assumption
    · intro reverse
      obtain ⟨f,hf,fe⟩ := Finset.mem_biUnion.mp reverse
      have eq := directed_edge_unique D.normalizedCover f T.outside (b,a) fe back
      exact oQ ((Finset.mem_filter.mp hf).2 (eq.symm ▸ oout))
  rw [A.rim.rim_complete] at mem
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp mem
  have j₀ : A.rim.vertex j=a := congrArg Prod.fst hj
  have j₁ : A.rim.vertex (finRotate A.rim.size j)=b := congrArg Prod.snd hj
  have e := A.rim.outside_edge j
  rw [j₀,j₁] at e
  have eq := directed_edge_unique D.normalizedCover (A.rim.outsideFace j) T.outside (b,a) e back
  have os : A.rim.support j∈T.outside.val := eq ▸ (by rw [A.rim.outside_vertices]; simp)
  have oa : A.rim.support j≠a := fun h => mem_interiorSites.mp (originalBlock_subset A.root aQ)
    (h ▸ A.rim.support_outer j)
  have ob : A.rim.support j≠b := fun h => mem_interiorSites.mp (originalBlock_subset A.root bQ)
    (h ▸ A.rim.support_outer j)
  have hsites : A.rim.support j=o := by
    simpa only [outside,Finset.mem_insert,Finset.mem_singleton,oa,ob,false_or] using os
  exact ⟨j,j₀,j₁,D.boundary.owner_injective ((A.supportOwner_eq j).trans hsites)⟩

/-- Both faces are the original faces on the two sides. The III inside
third is in the central block by the two different original entries. -/
theorem edge_identified (i : Fin X.cycle.length) :
    ∃ j : Fin A.rim.size,
      A.rim.vertex j=X.cycle.vertex i ∧
      A.rim.vertex (finRotate A.rim.size j)=X.cycle.vertex (finRotate X.cycle.length i) ∧
      A.supportOwner j=(X.support i).owner := by
  exact edge_identified_mid D hR hm A X (Or.inr (Or.inl hb)) i

include X in
/-- At a true eight-shell B15 rim all eight original supporting owners
are different regardless of the attachments and of the original ear. -/
theorem support_injective (h8 : A.rim.size=8) : Function.Injective A.supportOwner := by
  let id := fun i => (edge_identified D hR hm hb A X i).choose
  have corr (i : Fin X.cycle.length) := (edge_identified D hR hm hb A X i).choose_spec
  have inj : Function.Injective id := by
    intro i j eq
    exact X.cycle.vertex_injective ((corr i).1.symm.trans ((congrArg A.rim.vertex eq).trans (corr j).1))
  have upper := Fintype.card_le_of_injective id inj
  have lo := ((DiskCovering.N26.Lower.Classification.shell_cases X hm).2.1 hb).1
  simp only [Fintype.card_fin] at upper
  have nx : X.cycle.length=8 := by omega
  have on := (Fintype.bijective_iff_injective_and_card id).mpr
    ⟨inj,by simp only [Fintype.card_fin,nx,h8]⟩
  have K := DiskCovering.N26.Lower.Classification.repeat_budget (C:=X)
  have V := Finset.card_le_card (Finset.filter_subset (fun o => ¬soleSupport X o) (usedOwners X))
  change (DiskCovering.N26.Lower.Classification.repeatedOwners (C:=X)).card≤(usedOwners X).card at V
  have all := DiskCovering.N26.Lower.Classification.actual_supported (D:=DiskCovering.N26.Lower.Classification.atCap D hR) (C:=X)
  change DiskCovering.N26.Lower.Classification.supported D.B X.cycle.length (usedOwners X).card
    (DiskCovering.N26.Lower.Classification.repeatedOwners (C:=X)).card=true at all
  rw [hb,nx] at all
  have check := support_check ⟨(usedOwners X).card,by omega⟩ ⟨(DiskCovering.N26.Lower.Classification.repeatedOwners (C:=X)).card,by omega⟩ all
  have none : DiskCovering.N26.Lower.Classification.repeatedOwners (C:=X)=∅ := Finset.card_eq_zero.mp check.2
  have sole (i : Fin X.cycle.length) : soleSupport X (X.support i).owner := by
    by_contra h
    have mem : (X.support i).owner∈DiskCovering.N26.Lower.Classification.repeatedOwners (C:=X) := Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),h⟩
    simp only [none,Finset.notMem_empty] at mem
  intro i j eq
  obtain ⟨a,rfl⟩ := on.surjective i
  obtain ⟨b,rfl⟩ := on.surjective j
  apply congrArg id
  exact sole a a b rfl ((corr b).2.2.symm.trans (eq.symm.trans (corr a).2.2))

include hR in
theorem eight_distinct (h8 : A.rim.size=8) : (Finset.univ.image A.supportOwner).card=8 := by
  obtain ⟨X⟩ := DiskCovering.N26.Lower.Classification.original_cycle D hR
  rw [Finset.card_image_of_injective _ (support_injective D hR hm hb A X h8),Finset.card_univ,Fintype.card_fin,h8]

end
end DiskCovering.N26.Lower.Minimality.EightSupport
