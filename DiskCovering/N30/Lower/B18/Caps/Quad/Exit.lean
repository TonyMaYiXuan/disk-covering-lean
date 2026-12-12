module

public import DiskCovering.N30.Lower.B18.Caps.Quad.Separate

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadExit
open Root (radius_lt_upperRadius)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.ShortCaps B17.Cuts.CutPrices DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.TwoFiveStars B16.StarFaceGeometry DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadLedger
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {n : Nat} [NeZero n] (hk : P.size=n) (whole : originalBlock M.root=Q M.diagram)

private theorem has_owner (i : Fin M.diagram.B) : O D i∈(assigned D i).val := by
  by_cases h : starts D i
  · dsimp only [assigned]; rw [dite_eq_left h]; exact (tag D i h).link.endpoints.1
  · simpa only [assigned,dite_eq_right h] using (boundary_labels D i).1

/-- Disjoint physical quadrilateral caps with their actual DSS roots. The proof
uses only the shell intervals, original owner flux and original face partition. -/
theorem of_real_caps (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (mix : MixedSpan D) (A : Finset (Fin n)) {p q : Fin n}
    (hp : p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A) (hq : q∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts A)
    (ne : p≠q) (C : DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.RealCap M P hk whole p) (K : DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.RealCap M P hk whole q)
    (short17 : M.diagram.B=17 → 2≤DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole p ∧ 2≤DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole q) : False := by
  let a:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole p
  let b:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole q
  let U:=capLot D C.cut C.root
  let V:=capLot D K.cut K.root
  let E:=(Finset.univ : Finset (Fin M.diagram.B))\(U.steps∪V.steps)
  let W : Lot D:=⟨E,E.image (assigned D),(E.card:ℝ)*(maximumArea+3/20)⟩
  have B9 : 9≤M.diagram.B:=by rcases hb with h|h <;> omega
  have hk1 : a≤M.diagram.B:=by have:=C.high;omega
  have hk2 : b≤M.diagram.B:=by have:=K.high;omega
  have ar : Disjoint U.steps V.steps:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSeparate.arc_disjoint M P hk whole mix size _ hp hq ne
  have au : Disjoint U.steps E:=Finset.disjoint_left.mpr (fun i hi e=>(Finset.mem_sdiff.mp e).2 (Finset.mem_union_left _ hi))
  have av : Disjoint V.steps E:=Finset.disjoint_left.mpr (fun i hi e=>(Finset.mem_sdiff.mp e).2 (Finset.mem_union_right _ hi))
  have faceApart:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSeparate.cap_disjoint M P hk whole mix size _ hp hq ne C K B9
  have roots:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSeparate.roots_distinct M P hk whole size _ hp hq ne C K
  have fu : Disjoint U.faces V.faces:=by
    apply Finset.disjoint_left.mpr
    intro f hC hK
    rcases Finset.mem_insert.mp hC with eq|inC <;> rcases Finset.mem_insert.mp hK with eq'|inK
    · exact roots (eq.symm.trans eq')
    · exact DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSeparate.never_other_root M P hk whole C K (eq ▸ inK)
    · exact DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSeparate.never_other_root M P hk whole K C (eq' ▸ inC)
    · exact Finset.disjoint_left.mp faceApart inC inK
  have strip {r : Fin n} (T : DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.RealCap M P hk whole r) (kbound : DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole r≤M.diagram.B)
      (away : Disjoint (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSeparate.arc M P whole r) E) : Disjoint (capLot D T.cut T.root).faces W.faces := by
    apply Finset.disjoint_left.mpr
    intro f hf ew
    obtain ⟨i,ei,eq⟩:=Finset.mem_image.mp ew
    rcases Finset.mem_insert.mp hf with atRoot|inside
    · exact out D i (T.rootInner ((eq.trans atRoot) ▸ has_owner M i))
    · have off:=Finset.mem_sdiff.mp (outside D T.cut kbound (fun mem=>Finset.disjoint_left.mp away mem ei))
      exact off.2 (eq.symm ▸ inside)
  have fwu:=strip C hk1 au
  have fwv:=strip K hk2 av
  have cover : U.steps∪V.steps∪W.steps=Finset.univ:=by
    apply Finset.eq_univ_of_forall
    intro j
    by_cases present : j∈U.steps∪V.steps
    · exact Finset.mem_union_left _ present
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,present⟩)
  have closed (i j : Fin M.diagram.B) (eq : face D i=face D j) : i∈E ↔ j∈E := by
    have side {r : Fin n} (T : DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.RealCap M P hk whole r) (kbound : DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole r≤M.diagram.B) :
        i∈Classification.ShortCaps.steps D (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.start M P whole r) (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole r) ↔
        j∈Classification.ShortCaps.steps D (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.start M P whole r) (DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole r) := by
      rw [←Classification.ThreeEdge.boundary_face_side D T.cut kbound i,eq,Classification.ThreeEdge.boundary_face_side D T.cut kbound j]
    simp only [E,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union]
    exact not_congr (or_congr (side C hk1) (side K hk2))
  have hU:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have rest : Paid D W:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadOuter.remainder D mix M.root hU E closed
  let L : Fin 3→Lot D:=![U,V,W]
  have prices : ∀ i,Paid D (L i):=by
    intro i
    fin_cases i <;> dsimp [L]
    · exact C.paid
    · exact K.paid
    · exact rest
  have stepsD : ∀ i j,i≠j → Disjoint (L i).steps (L j).steps:=by
    intro i j neq
    fin_cases i <;> fin_cases j <;> dsimp [L]
    · exact (neq rfl).elim
    · exact ar
    · exact au
    · exact ar.symm
    · exact (neq rfl).elim
    · exact av
    · exact au.symm
    · exact av.symm
    · exact (neq rfl).elim
  have facesD : ∀ i j,i≠j → Disjoint (L i).faces (L j).faces:=by
    intro i j neq
    fin_cases i <;> fin_cases j <;> dsimp [L]
    · exact (neq rfl).elim
    · exact fu
    · exact fwu
    · exact fu.symm
    · exact (neq rfl).elim
    · exact fwv
    · exact fwu.symm
    · exact fwv.symm
    · exact (neq rfl).elim
  have l0 : L 0 = U := rfl; have l1 : L 1 = V := rfl; have l2 : L 2 = W := rfl
  have unionSteps : (Finset.univ : Finset (Fin 3)).biUnion (fun i=>(L i).steps)=U.steps∪V.steps∪W.steps:=by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
      Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, l0, l1, l2, ← Finset.union_assoc]
  have unionFaces : (Finset.univ : Finset (Fin 3)).biUnion (fun i=>(L i).faces)=U.faces∪V.faces∪W.faces:=by
    rw [show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide,
      Finset.biUnion_insert, Finset.biUnion_insert, Finset.singleton_biUnion, l0, l1, l2, ← Finset.union_assoc]
  have final:=partition D L hU prices stepsD (unionSteps.trans cover) facesD
  dsimp only at final
  rw [unionFaces,Fin.sum_univ_three] at final
  let unspent:=(Finset.univ : Finset M.diagram.Face)\(U.faces∪V.faces∪W.faces)
  change 41/5*(2*Real.pi)≤(maximumArea-(DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.offset a:ℝ))+(maximumArea-(DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot.offset b:ℝ))+
    (E.card:ℝ)*(maximumArea+3/20)+(unspent.card:ℝ)*maximumArea at final
  have outer := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U.steps∪V.steps))
  rw [Finset.card_union_of_disjoint ar,Finset.card_univ,Fintype.card_fin] at outer
  have ns1 : U.steps.card=a:=steps_card D _ hk1
  have ns2 : V.steps.card=b:=steps_card D _ hk2
  change E.card+(U.steps.card+V.steps.card)=M.diagram.B at outer
  rw [ns1,ns2] at outer
  have fi:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U.faces∪V.faces∪W.faces))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨fwu,fwv⟩),Finset.card_union_of_disjoint fu,Finset.card_univ] at fi
  change unspent.card+(U.faces.card+V.faces.card+W.faces.card)=Fintype.card M.diagram.Face at fi
  have n1 : a+6≤U.faces.card:=by
    rw [show U.faces=insert C.root (Classification.ThreeEdge.capFaces D C.cut) from rfl,Finset.card_insert_of_notMem C.outerRoot]
    have:=C.many;omega
  have n2 : b+6≤V.faces.card:=by
    rw [show V.faces=insert K.root (Classification.ThreeEdge.capFaces D K.cut) from rfl,Finset.card_insert_of_notMem K.outerRoot]
    have:=K.many;omega
  have n3 : W.faces.card=E.card:=Finset.card_image_of_injective _ (B17.Cuts.CutPrices.injective D mix M.root)
  have count:=Classification.UnifiedKernels.OriginalNetwork.face_count D
  have rem : unspent.card+E.card+2≤48-M.diagram.B-a-b:=by omega
  have charge := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rem : ((unspent.card+E.card+2:Nat):ℝ)≤((48-M.diagram.B-a-b:Nat):ℝ))
    (show 0≤maximumArea by unfold maximumArea;positivity)
  have ec : M.diagram.B-a-b=E.card:=by omega
  have main := DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCollar.incompatible (b:=M.diagram.B) (e:=0) (m:=a) (n:=b) hb (by decide)
    (fun _=>by decide) (fun h _=>short17 h) ⟨C.low,C.high⟩ ⟨K.low,K.high⟩ (by omega)
  apply main
  simp only [Nat.mul_zero,Nat.sub_zero,Nat.cast_zero,zero_mul,sub_zero,ec]
  push_cast at charge
  linarith only [final,charge]

/-- Two genuine quadrilateral gaps on the same original deep fan cannot occur
for B18. The version for B17 consumes a two-step lower bound on its cap spans. -/
theorem two_caps (size : n=10 ∨ n=11) (hm : M.diagram.m=30) (hb : M.diagram.B=17 ∨ M.diagram.B=18)
    (mix : MixedSpan D) {x y : Fin M.diagram.m} (pair : deepSites M.diagram.center={x,y})
    (edge : VoronoiAdjacent M.diagram.center x y) {p q : Fin n}
    (hp : p∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P hk x y))
    (hq : q∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P hk x y)) (ne : p≠q)
    (short17 : M.diagram.B=17 → 2≤DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole p ∧ 2≤DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.span M P whole q) : False := by
  obtain ⟨C⟩:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.real_cap M P hk whole size hm hb mix pair edge p hp
  obtain ⟨K⟩:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadCut.real_cap M P hk whole size hm hb mix pair edge q hq
  exact of_real_caps M P hk whole size hm hb mix _ hp hq ne C K short17

include whole in
/-- The entire two-quadrilateral domain of an actual 18-owner strict model is excluded,
including all diagonal choices, both original deep orders and every ear offset. -/
theorem eighteen (hk : P.size=10) (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    {x y : Fin M.diagram.m} (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (many : 2≤(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P hk x y)).card) : False := by
  obtain ⟨p,hp,q,hq,ne⟩:=Finset.one_lt_card.mp (by omega : 1<(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCombinatorics.doubleStarts (Planar.B18Actual.ActiveCycle.labels M P hk x y)).card)
  exact two_caps M P hk whole (Or.inl rfl) hm (Or.inr hb) (DiskCovering.N30.Lower.B18.OriginalEars.independent_only M hm hb).1
    pair edge hp hq ne (by intro h;omega)

end
end DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadExit
