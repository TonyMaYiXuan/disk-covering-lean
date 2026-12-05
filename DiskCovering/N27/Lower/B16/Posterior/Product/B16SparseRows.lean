module

public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.RowSound
public import DiskCovering.N27.Lower.B16.Posterior.Product.B16SparsePhysical
public import DiskCovering.N27.Lower.Posterior.Product.Direct

@[expose] public section

namespace DiskCovering.N27.Posterior.Product.B16Sparse

open PhaseClosure Classification.B16AreaEight Residual.SourceGraphTransport
open Area.Hermitian

def vertices : Recipe 27 → List (Fin 27)
  | .point a => [a]
  | .pair a b => [a,b]
  | .face a b c => [a,b,c]

def layout (n : Nat) (faces : List (Recipe 27)) (mask : Nat) : Layout :=
  let anchorRods := (List.finRange 16).flatMap fun i =>
    [(site i.val,site (16+i.val)),(site i.val,site (16+(successor i).val))]
  let faceRods := faces.zipIdx.flatMap fun t =>
    (vertices t.1).map fun a => (site (16+n+t.2),site (16+a.val))
  ⟨n,faces,anchorRods++faceRods,mask⟩

def takeRows (g : Area.HermitianRows.Block) : Area.HermitianRows.Block :=
  ⟨g.val.filter (fun r => decide (1000≤r.1 ∧ r.1<1213)),by
    intro r hr
    exact g.property r (List.mem_filter.mp hr).1⟩

def binds (g : Area.HermitianRows.Block) (rs : List (Nat × Layout)) : Bool :=
  decide (g.val.length=rs.length) && (g.val.zip rs).all (fun t =>
    decide (t.1.1=t.2.1 ∧ CheapRods t.2.2.rods t.1.2) && t.2.2.allConnected)

def checkedLayouts (g : Area.HermitianRows.Block) (rs : List (Nat × Layout))
    (ok : binds g rs=true) : List (FiniteExitBank.Entry 15) := by
  refine rs.attach.map (fun r => ⟨r.val.2.mask,?_⟩)
  obtain ⟨hl,checks⟩ := Bool.and_eq_true_iff.mp ok
  have eqLen : g.val.length=rs.length := of_decide_eq_true hl
  obtain ⟨i,hi,ir⟩ := List.mem_iff_getElem.mp r.property
  have hi' : i<g.val.length := eqLen ▸ hi
  have hm : (g.val[i],rs[i]) ∈ g.val.zip rs := by
    apply List.mem_iff_getElem.mpr
    exact ⟨i,by simp [eqLen,hi],by simp⟩
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks _ hm)
  rw [ir] at h
  have cheap : CheapRods r.val.2.rods g.val[i].2 := (of_decide_eq_true h.1).2
  have geom := rods_exclude _ _ (g.property _ (List.getElem_mem hi')) cheap
  change FiniteDispatch.Excluded r.val.2.graph
  exact physical r.val.2 h.2 geom

open Classification UnitDiskVoronoi PhaseClosure.ActualFiniteNetwork PhaseClosure.ProductNetwork
open PhaseClosure.ProductCertificate

def chosen {count I : Nat} (hs : 16+I=27) (cores : Fin count → Fin I → Fin I → Bool)
    (w : List Nat) (key : Fin count) (qs : Fin w.length → Nat) (hq : validOptions w qs=true) :=
  ProductGraphBounds.full (context hs cores w).domain.toDomain (choice hs cores w key qs hq)

def Paid (es : List (FiniteExitBank.Entry 15)) (mask : Nat) : Prop :=
  ∃ e ∈ es, subsetBits e.mask mask=true

theorem chosen_excludes {R : ℝ} {C : ActualCompetitor R} {I count : Nat}
    (P : ActualCanonicalParent.Data C) (hc : C.ownerCycle.count=16) (hs : 16+I=27) (flip : Bool)
    (cores : Fin count → Fin I → Fin I → Bool) (hcores : coreCheck hs cores=true)
    (key : Fin count) (qs : Fin P.word.length → Nat) (hq : validOptions P.word qs=true)
    (hcore : ∀ a b, cores key a b=true ↔ VoronoiAdjacent C.centers
      (ActualFiniteNetwork.physical P flip (innerLabel hs a)) (ActualFiniteNetwork.physical P flip (innerLabel hs b)))
    (houter : ActualCanonicalOuter.mapFaces (ActualFiniteNetwork.physical P flip) (outerFaces 16 P.word qs) =
      (ActualOuterData.outerFaces C P.D P.L).image Subtype.val)
    (es : List (FiniteExitBank.Entry 15)) (paid : Paid es (chosen hs cores P.word key qs hq)) : False := by
  obtain ⟨e,_,he⟩ := paid
  have owners : ownerLabel hs=(fun i : Fin 16 => CanonicalOII.label i.val) := funext (ownerLabel_canonical hs)
  apply ActualFiniteDispatch.mask_excludes P hc hs flip (cores key) (outerFaces 16 P.word qs)
    hcore houter (chosen hs cores P.word key qs hq)
  · exact full_mask_binding hs (by simpa only [hc] using P.hcount) cores hcores P.word key qs hq
  · rw [owners]
    intro R' C' hc' l actual outer reverse mapping realization
    have included : FiniteDispatch.Included (FiniteExitBank.target 15 e.mask)
        (GraphBitset.target (fun i : Fin 16 => CanonicalOII.label i.val)
          (chosen hs cores P.word key qs hq)) :=
      ⟨rfl,fun a b hab => subsetBits_edge he a b hab⟩
    exact FiniteDispatch.mono included e.excluded
      (R := R') C' hc' actual outer reverse mapping realization

end DiskCovering.N27.Posterior.Product.B16Sparse
