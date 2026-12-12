module

public import DiskCovering.N26.Lower.B15.Priced.Placement
public import DiskCovering.N26.Lower.Minimality.OriginalAreaLedger

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Residual (orientPair)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length)
open Macro.Residual.B15Macro DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Minimality Minimality.OriginalAreaLedger
open Minimality.FullRim DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.N26.Lower.Candidate Energy.Schur.Exact.HermitianSchur DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section

private theorem range_as_fn (k : Nat) : List.range k=List.ofFn (fun i : Fin k => i.val) := by
  apply List.ext_getElem <;> simp

private theorem eval_cycle {k : Nat} (z : V → Point) (f : Fin k → V) :
    eval z (formArea (List.ofFn f)) =
      ∑ i : Fin k,cross (z (f i)) (z (f (finRotate k i)))/2 := by
  rw [formArea,DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.cycle_sound,edges_of_fn]
  simp only [DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.area,List.map_ofFn,List.sum_ofFn,Function.comp_apply]

private theorem eval_flat (z : V → Point) (w : Nat → Terms 58) (is : List Nat) :
    eval z (is.flatMap w)=(is.map (fun i => eval z (w i))).sum := by
  induction is with
  | nil => rfl
  | cons i t ih => rw [List.flatMap_cons,DiskCovering.N26.Lower.Exact.Kernels.Schur.eval_append,ih,List.map_cons,List.sum_cons]

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {s : Pattern}

/-- The actual owner area uses the given chart's cyclic owner equivalence. -/
theorem owner_form (T : Realization D s) (ref : Point) :
    eval (points T ref) (formArea owners)=ownerArea D := by
  rw [owners,←List.ofFn_eq_map,eval_cycle]
  simp only [mapped_site,T.outer,T.forward]
  rw [ownerArea,DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image (fun i _ j _ eq => D.boundary.owner_injective (congrArg Prod.fst eq))]
  exact T.arc.sum_comp (fun i => cross (D.center (D.boundary.owner i)) (D.center (D.boundary.owner (D.boundary.next i)))/2)

variable (A : Frame D.center D.rho D.boundary) (hb : D.B=15) (b : Fin A.rim.size) (z : Fin D.m)
  (kMax : A.rim.size≤10) (w : List Nat) (same : w=Minimality.NineRings.word D A hb b)
  (T : Realization D ⟨w,0,[]⟩)
  (actual : T.label=labels D A hb (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)) b z)

include same actual kMax in
theorem shell_form (ref : Point) :
    eval (points T ref) (formArea (shellList w))=rimArea D A := by
  have length : w.length=A.rim.size := by rw [same]; exact Minimality.NineRings.length D A hb b
  let f := fun j : Fin A.rim.size => site (centerOf (15+j.val))
  have keys : shellList w=List.ofFn f := by rw [shellList,length,range_as_fn,List.map_ofFn]; rfl
  let p := fun j : Fin A.rim.size => D.center (A.rim.vertex j)
  have coord (i : Fin A.rim.size) : points T ref (f i)=p (rotateAt b i) := by
    dsimp only [f,p]
    rw [mapped_site,actual]
    exact congrArg D.center (lab_shell D A hb _ b z kMax i.val i.isLt)
  rw [keys,eval_cycle]
  simp_rw [coord,rotateAt_next]
  exact (Equiv.ofBijective (rotateAt b) (rotateAt_bijective b)).sum_comp
    (fun i => cross (p i) (p (finRotate A.rim.size i))/2)

theorem outside_wedges (i : Fin A.rim.size) :
    let o := D.center (D.boundary.owner (A.supportOwner i))
    let j := D.center (A.rim.vertex i)
    let k := D.center (A.rim.vertex (finRotate A.rim.size i))
    cross o k/2+cross k j/2+cross j o/2=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace i) := by
  let f := A.rim.outsideFace i
  let o := D.boundary.owner (A.supportOwner i)
  let j := A.rim.vertex i
  let k := A.rim.vertex (finRotate A.rim.size i)
  have frame := join_triangle A i
  change f.val={o,k,j} ∧ (k,j)∈directedEdges (positiveTriangle f) at frame
  have outsider (t : Fin A.rim.size) : A.rim.vertex t≠o := fun e =>
    (mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem t)).1))
      (by rw [e]; exact D.boundary.owner_boundary _)
  have distinct : k≠j := A.rim.vertex.injective.ne (DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := A.seven; omega) i)
  let labels : Nat → Fin D.m := fun n => if n=0 then k else if n=1 then j else o
  have ko : k≠o := outsider (finRotate A.rim.size i)
  have jo : j≠o := outsider i
  have ordered := DiskCovering.N26.Lower.Residual.FanTopology.oriented_of_edge D.normalizedCover false labels ⟨0,1,2⟩ f
    (by simpa [labels] using distinct) (by simpa [labels] using ko)
    (by simpa [labels] using jo) (by simp [labels,frame.1]) (by simpa [labels,orientPair] using frame.2)
  change [(k,j),(j,o),(o,k)].Perm (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members (directedEdges (positiveTriangle f))) at ordered
  let cost := fun e : Fin D.m × Fin D.m => cross (D.center e.1) (D.center e.2)
  have integral := (ordered.map cost).sum_eq
  rw [←List.sum_toFinset _ (DiskCovering.N26.Lower.Combinatorics.FiniteLabels.nodup_members _),DiskCovering.N26.Lower.Combinatorics.FiniteLabels.members_toFinset] at integral
  simp only [cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at integral
  change cross (D.center o) (D.center k)/2+cross (D.center k) (D.center j)/2+
    cross (D.center j) (D.center o)/2=(∑ e∈directedEdges (positiveTriangle f),cross (D.center e.1) (D.center e.2))/2
  linarith only [integral]

include same actual kMax in
theorem exterior_form (ref : Point) :
    eval (points T ref) (exterior w)=exteriorArea D A := by
  let first := A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim b)
  have length : w.length=A.rim.size := by rw [same]; exact Minimality.NineRings.length D A hb b
  let prev := fun j => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (rotateAt b j)
  have row (i : Fin A.rim.size) :
      eval (points T ref) (formArea [site (centerOf ((advanceBefore w i.val)%15)),
        site (centerOf (15+i.val)),site (centerOf (15+(i.val+w.length-1)%w.length))]) =
        DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace (prev i)) := by
    let j := (i.val+A.rim.size-1)%A.rim.size
    have bound : j<A.rim.size := Nat.mod_lt _ (by have := A.seven; omega)
    have addr : A.supportOwner (prev i)=D.boundary.next^[advanceBefore w i.val] first := by
      rw [same]
      exact support_address D A (Minimality.EightSteps.step D A hb) (Minimality.EightSteps.owner_transport D A hb) b i.val i.isLt.le
    have previous : prev i=sector A b j := Macro.Residual.B15Macro.previous_sector D A b i.val
    have next : finRotate A.rim.size (prev i)=sector A b i.val := (finRotate A.rim.size).apply_symm_apply _
    have shellAt (t : Nat) (ht : t<A.rim.size) :
        points T ref (site (centerOf (15+t)))=D.center (A.rim.vertex (sector A b t)) := by
      rw [mapped_site,actual]
      exact congrArg D.center (lab_shell D A hb first b z kMax t ht)
    have outer : points T ref (site (centerOf ((advanceBefore w i.val)%15)))=
        D.center (D.boundary.owner (A.supportOwner (prev i))) := by
      rw [mapped_site,actual]
      change D.center (labels D A hb first b z (centerOf ((advanceBefore w i.val)%15)))=_
      rw [lab_owner,arc_prefix,←addr]
    have current := shellAt i.val i.isLt
    rw [←next] at current
    have prior := shellAt j bound
    rw [←previous] at prior
    dsimp only [j] at prior
    rw [circle_value]
    change cross _ _/2+(cross _ _/2+(cross _ _/2+0))=_
    rw [outer,length,current,prior,add_zero]
    simpa only [add_assoc] using outside_wedges A (prev i)
  rw [exterior,eval_flat,length,range_as_fn,List.map_ofFn,List.sum_ofFn]
  have total : (∑ i : Fin A.rim.size,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace (prev i)))=exteriorArea D A :=
    ((Equiv.ofBijective (rotateAt b) (rotateAt_bijective b)).sum_comp
      (fun i => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)))).trans
      ((finRotate A.rim.size).symm.sum_comp (fun i => DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea.area (A.rim.outsideFace i)))
  apply Eq.trans _ total
  apply Finset.sum_congr rfl
  intro i _
  simpa only [length,Function.comp_apply] using row i

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
