module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Exit

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.LongCap
open Root (radius_lt_upperRadius)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.ShortSeparator Classification.ShortCaps B17.Cuts.CutPrices DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.TwoFiveStars B16.StarFaceGeometry Quad.B18Actual.QuadLedger DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram)

/-- A physical quadrilateral cap on seven or eight consecutive original owner steps
cannot occur, irrespective of the other caps and of the outer ear position. -/
theorem span_le_six (hm : M.diagram.m=30) (hb : M.diagram.B=18) {x y : Fin M.diagram.m}
    (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    {p : Fin 10} (hp : p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P hk x y)) :
    Quad.B18Actual.QuadCut.span M P whole p≤6 := by
  let mix:=(DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
  obtain ⟨C⟩:=Quad.B18Actual.QuadCut.real_cap M P hk whole (Or.inl rfl) hm (Or.inr hb) mix pair edge p hp
  let a:=Quad.B18Actual.QuadCut.span M P whole p
  let U:=capLot D C.cut C.root
  let E:=(Finset.univ : Finset (Fin M.diagram.B))\U.steps
  let W : Lot D:=⟨E,E.image (assigned D),(E.card:ℝ)*(maximumArea+3/20)⟩
  have bound : a≤M.diagram.B:=by have:=C.high;omega
  have ns : U.steps.card=a:=steps_card D _ bound
  have ec : E.card+a=18:=by
    have h:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U.steps)
    simpa only [E,ns,Finset.card_univ,Fintype.card_fin,hb] using h
  have dis : Disjoint U.steps W.steps:=Finset.disjoint_left.mpr (fun _ h h'=> (Finset.mem_sdiff.mp h').2 h)
  have faces : Disjoint U.faces W.faces:=by
    apply Finset.disjoint_left.mpr
    intro f uf wf
    obtain ⟨i,hi,eq⟩:=Finset.mem_image.mp wf
    rcases Finset.mem_insert.mp uf with root|inside
    · have incident : O D i∈(assigned D i).val:=by
        by_cases h : starts D i
        · simpa only [assigned,dite_eq_left h,tag] using (tag D i h).link.endpoints.1
        · simpa only [assigned,dite_eq_right h] using (boundary_labels D i).1
      exact out D i (C.rootInner ((eq.trans root) ▸ incident))
    · have h:=Finset.mem_sdiff.mp (outside D C.cut bound (Finset.mem_sdiff.mp hi).2)
      exact h.2 (eq.symm ▸ inside)
  have closed (i j : Fin M.diagram.B) (same : face D i=face D j) : i∈E ↔ j∈E := by
    have h1:=Classification.ThreeEdge.boundary_face_side D C.cut bound i
    have h2:=Classification.ThreeEdge.boundary_face_side D C.cut bound j
    rw [same] at h1
    have iffStep : i∈U.steps ↔ j∈U.steps:=by dsimp only [U];exact h1.symm.trans h2
    simp only [E,Finset.mem_sdiff,Finset.mem_univ,true_and]
    exact not_congr iffStep
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have pay : Paid D W:=Quad.B18Actual.QuadOuter.remainder D mix M.root hU E closed
  let L : Fin 2→Lot D:=![U,W]
  have paid : ∀i,Paid D (L i):=by intro i;fin_cases i <;> first | exact C.paid | exact pay
  have sd : ∀i j,i≠j → Disjoint (L i).steps (L j).steps:=by
    intro i j h;fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact dis | exact dis.symm
  have fd : ∀i j,i≠j → Disjoint (L i).faces (L j).faces:=by
    intro i j h;fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact faces | exact faces.symm
  have unionS : Finset.univ.biUnion (fun i=>(L i).steps)=Finset.univ:=by
    apply Finset.eq_univ_of_forall
    intro i
    by_cases h : i∈U.steps
    · exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,h⟩
    · exact Finset.mem_biUnion.mpr ⟨1,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
  have unionF : Finset.univ.biUnion (fun i=>(L i).faces)=U.faces∪W.faces:=by
    ext i;simp [L,Fin.exists_fin_succ]
  have bill:=partition D L hU paid sd unionS fd
  dsimp only at bill
  rw [unionF,Fin.sum_univ_two] at bill
  let rest:=(Finset.univ : Finset M.diagram.Face)\(U.faces∪W.faces)
  change 41/5*(2*Real.pi)≤(maximumArea-(Quad.B18Actual.QuadRoot.offset a:ℝ))+
      (E.card:ℝ)*(maximumArea+3/20)+(rest.card:ℝ)*maximumArea at bill
  have all:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U.faces∪W.faces))
  rw [Finset.card_union_of_disjoint faces,Finset.card_univ] at all
  change rest.card+(U.faces.card+W.faces.card)=Fintype.card M.diagram.Face at all
  have many : a+6≤U.faces.card:=by change _≤(insert C.root _ : Finset M.diagram.Face).card;rw [Finset.card_insert_of_notMem C.outerRoot];have:=C.many;omega
  have wc : W.faces.card=E.card:=Finset.card_image_of_injective _ (B17.Cuts.CutPrices.injective D mix M.root)
  have full:=Classification.UnifiedKernels.OriginalNetwork.face_count D
  have rd : rest.card≤16:=by omega
  by_contra! big
  have a7 : 7≤a:=by omega
  have e11 : E.card≤11:=by omega
  have a8 : a≤8 := C.high
  have o : Quad.B18Actual.QuadRoot.offset a=(-326/25:ℚ):=by
    rcases (show a=7 ∨ a=8 by omega) with h|h <;> rw [h] <;> rfl
  rw [o] at bill
  have feePos : 0≤maximumArea+3/20:=by unfold maximumArea;positivity
  have unspent:=mul_le_mul_of_nonneg_right (show (rest.card:ℝ)≤16 by exact_mod_cast rd)
    (show 0≤maximumArea by unfold maximumArea;positivity)
  have covered:=mul_le_mul_of_nonneg_right (show (E.card:ℝ)≤11 by exact_mod_cast e11) feePos
  push_cast at bill
  linarith only [bill,unspent,covered,Classification.OwnerAreaBudget.maximum_upper.le,Real.pi_gt_d6]

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.LongCap
