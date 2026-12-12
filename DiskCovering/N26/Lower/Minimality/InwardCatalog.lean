module

public import DiskCovering.N26.Lower.Minimality.PhysicalInward
meta import DiskCovering.N26.Lower.Minimality.PhysicalInward

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.InwardCatalog
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N26.Lower.Minimality.PhysicalFans DiskCovering.N26.Lower.Minimality.PhysicalChart DiskCovering.N26.Lower.Minimality.PhysicalInward DiskCovering.N26.Lower.Residual Residual.FanTopology
open scoped Classical
noncomputable section

private theorem count : 24=(B15.Physical.Residual.B15Physical.rows B15.Physical.Blocks.Residual.B15Physical.Block015.code).length := by native_decide

/-- The four decoded rows sharing the same original inner-edge argument. -/
def packet (id : Fin 4) : B15.Physical.Residual.B15Physical.PriceRow :=
  (B15.Physical.Residual.B15Physical.rows B15.Physical.Blocks.Residual.B15Physical.Block015.code)[3+id.val]'(by rw [←count]; omega)

def anchors (id : Fin 4) : List (Fin 9) := if id.val=0 then [7] else [0,2,4,6]
def outer (id : Fin 4) : Faces := (packet id).faces.take ((packet id).faces.length-(anchors id).length)
def ends (id : Fin 4) (i : Fin (anchors id).length) : ℕ×ℕ :=
  let a := (anchors id)[i]
  (15+a.val,15+(finRotate 9 a).val)

private theorem requested : ∀ id : Fin 4, (packet id).faces=extend (outer id) 24 (ends id) ∧
    ∀ t∈outer id,(t.a<24 ∧ t.b<24 ∧ t.c<24) ∧ (t.a<15 ∨ t.b<15 ∨ t.c<15) := by native_decide

def slot (o : Fin 9) (rev : Bool) (i : Fin 9) : Fin 9 :=
  ⟨(if rev then o.val+9-i.val else o.val+i.val)%9,by omega⟩

def start (id : Fin 4) (o : Fin 9) (rev : Bool) (i : Fin (anchors id).length) : Fin 9 :=
  let a := (anchors id)[i]
  slot o rev (if rev then finRotate 9 a else a)

private theorem order : ∀ (o : Fin 9) (rev : Bool) (a : Fin 9),
    orientPair rev (slot o rev a,slot o rev (finRotate 9 a))=
      (slot o rev (if rev then finRotate 9 a else a),
        finRotate 9 (slot o rev (if rev then finRotate 9 a else a))) := by native_decide

private theorem separate : ∀ (id : Fin 4) (o : Fin 9) (rev : Bool) (i j : Fin (anchors id).length),
    i≠j → Disjoint ({start id o rev i,finRotate 9 (start id o rev i)} : Finset _)
      {start id o rev j,finRotate 9 (start id o rev j)} := by native_decide

private theorem relabel : ∀ (o : Fin 9) (s : Fin 15) (rev : Bool) (i : Fin 9),
    (⟨s,o.val,rev⟩ : Placement).rename 9 (15+i.val)=15+(slot o rev i).val := by native_decide

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

/-- For each retained price only the actual outside fan must match.
The one or four genuinely distinct inward faces are supplied here. -/
theorem excludes (hm : D.m=26) (hb : D.B=15) (hR : R≤workingUpper)
    (full : originalBlock A.root=interiorSites D.center) (h9 : A.rim.size=9)
    (id : Fin 4) (o : Fin 9) (s : Fin 15) (rev : Bool)
    (fit : fits A.rim.size ⟨s,o.val,rev⟩ (DiskCovering.N26.Lower.Minimality.PhysicalFans.rows D A hb full) (outer id)=true) : False := by
  let p : Placement := ⟨s,o.val,rev⟩
  let T := DiskCovering.N26.Lower.Minimality.PhysicalChart.chart D A hb full hR p (outer id) fit
  let rot := finCongr h9.symm
  let edge := fun j => rot (start id o rev j)
  have labels := DiskCovering.N26.Lower.Minimality.PhysicalChart.chart_labels D A hb full hR p (outer id) fit
  have next (i : Fin 9) : rot (finRotate 9 i)=finRotate A.rim.size (rot i) :=
    DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate h9.symm i
  have eq (i : Fin 9) : T.site (15+i.val)=A.rim.vertex (rot (slot o rev i)) := by
    change (DiskCovering.N26.Lower.Minimality.PhysicalChart.chart D A hb full hR p _ fit).site _=_
    have key : p.rename A.rim.size (15+i.val)=15+(rot (slot o rev i)).val := by
      change p.rename A.rim.size (15+i.val)=15+(slot o rev i).val
      rw [h9]
      exact relabel o s rev i
    rw [labels.2,Function.comp_apply,key,place_shell]
  have addr (j : Fin (anchors id).length) :
      orientPair T.reverse (T.site (ends id j).1,T.site (ends id j).2)=
      (A.rim.vertex (edge j),A.rim.vertex (finRotate A.rim.size (edge j))) := by
    let a := (anchors id)[j]
    change orientPair T.reverse (T.site (15+a.val),T.site (15+(finRotate 9 a).val))=_
    have h := order o rev a
    change _=(A.rim.vertex (rot (start id o rev j)),A.rim.vertex (finRotate A.rim.size (rot (start id o rev j))))
    rw [show T.reverse=rev from labels.1,eq,eq,←next]
    have mapped := congrArg (fun x : Fin 9×Fin 9 => (A.rim.vertex (rot x.1),A.rim.vertex (rot x.2))) h
    cases rev <;> exact mapped
  have far (i j : Fin (anchors id).length) (neq : i≠j) :
      Disjoint (edgeSites D A (edge i)) (edgeSites D A (edge j)) := by
    have dis := separate id o rev i j neq
    apply Finset.disjoint_left.mpr
    intro z zi zj
    obtain ⟨v,rfl⟩ := rot.surjective z
    apply (Finset.disjoint_left.mp dis) (a:=v)
    · simpa only [edgeSites,edge,←next,Finset.mem_insert,Finset.mem_singleton,rot.injective.eq_iff] using zi
    · simpa only [edgeSites,edge,←next,Finset.mem_insert,Finset.mem_singleton,rot.injective.eq_iff] using zj
  have inc := DiskCovering.N26.Lower.Minimality.PhysicalInward.chart D A T 24 (ends id) edge (by decide)
    (fun t ht => ((requested id).2 t ht).1) (fun t ht => ((requested id).2 t ht).2)
    (by intro j; dsimp [ends]; have a := ((anchors id)[j]).isLt; have b := (finRotate 9 ((anchors id)[j])).isLt; omega) addr far
  have certified := B15.Physical.Residual.B15Physical.row_pass B15.Physical.Blocks.Residual.B15Physical.Block015.checked
    (List.getElem_mem (l:=B15.Physical.Residual.B15Physical.rows B15.Physical.Blocks.Residual.B15Physical.Block015.code) (n:=3+id.val) (by rw [←count]; omega))
  exact B15.Physical.Residual.B15Physical.excludes (packet id) certified ((requested id).1.symm ▸ inc) hm hb hR

end
end DiskCovering.N26.Lower.Minimality.InwardCatalog
