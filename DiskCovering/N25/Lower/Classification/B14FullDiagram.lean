module

public import DiskCovering.N25.Lower.Classification.BoundarySteps
public import DiskCovering.N25.Lower.Classification.B14AnnularWord
public import DiskCovering.N25.Lower.Classification.GeneralCentralCoreCodeTransport
public import DiskCovering.Geometry.FiniteComplex.FiniteBoundaryShift

@[expose] public section

/-! One genuine positively numbered full diagram. The shell boundary uses
its original orientation, both deep labels enumerate the original sites, and
a cyclic startSum of a word is an actual owner index, including the seam. -/

namespace DiskCovering.N25.Lower.Classification.B14FullDiagram
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.Classification.B14AnnularWord
open B15.K9.Exterior.SupportOrder.NineExterior DiskCovering.N25.Lower.Classification.GeneralCentralCore DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual
open scoped BigOperators

abbrev I := Fin 14
variable {k d : Nat} [NeZero k]
def rim (j : Nat) : Fin k := ⟨j%k,Nat.mod_lt _ (NeZero.pos k)⟩

def startSum (g : Fin k → Nat) : Nat → Nat
  | 0 => 0
  | j+1 => startSum g j+g (rim j)

def outer (i : Nat) : I := ⟨i%14,by omega⟩
def firstAt (g : Fin k → Nat) (j : Fin k) (h : Nat) : I := outer (startSum g j.val+h)

structure Actual {ρ : ℝ} (C : Prepared25 ρ) (k d : Nat) [NeZero k] where
  g : Fin k → Nat
  total : (∑ i,g i)=14
  small : ∀ i,g i≤3
  index : I ≃ Fin C.boundary.count
  next : ∀ i,index (i+1)=C.boundary.next (index i)
  core : Fin (k+d) ↪ Fin C.m
  interior : ∀ i,core i∈DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.center
  graph : Fin (k+d) → Fin (k+d) → Bool
  adj : ∀ a b,graph a b=true ↔ VoronoiAdjacent C.center (core a) (core b)
  degrees : ∀ i : Fin d,4≤(Finset.univ.filter (fun v=>graph (deepVertex i) v=true)).card
  counts : ∀ a b,graph a b=true →
    (Finset.univ.filter (fun v=>graph a v=true ∧ graph b v=true)).card=
      if rimEdge k a b then 1 else 2
  boundary : ∀a b,rimEdge k a b → graph a b=true
  fan : ∀ j t,t<g j →
    let a := C.boundary.owner (index (firstAt g j t))
    let b := C.boundary.owner (index (firstAt g j (t+1)))
    let s := core (shellVertex j)
    ({a,b,s}:Finset (Fin C.m))∈voronoiFaces C.center ∧ 0<orient (C.center a) (C.center b) (C.center s)
  guard : ∀ j,
    let a := core (shellVertex j)
    let b := C.boundary.owner (index (firstAt g j (g j)))
    let c := core (shellVertex (finRotate k j))
    ({a,b,c}:Finset (Fin C.m))∈voronoiFaces C.center ∧ 0<orient (C.center a) (C.center b) (C.center c)

noncomputable section
open scoped Classical

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
  (P : Parameters C k d) (hB : C.boundary.count=14) [NeZero D.size]

private def edge (j : Fin k) : Fin D.size := Fin.cast (boundary_size C D P).symm j

omit [NeZero k] [NeZero D.size] in
private theorem edge_next (j : Fin k) :
    edge C D P (finRotate k j)=finRotate D.size (edge C D P j) := by
  apply Fin.ext
  simp only [edge,Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,boundary_size C D P]

omit [NeZero k] [NeZero D.size] in
private theorem edge_prev (j : Fin k) :
    edge C D P ((finRotate k).symm j)=(finRotate D.size).symm (edge C D P j) := by
  apply (finRotate D.size).injective
  rw [←edge_next,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

private def start (j : Fin k) := C.centralSupporter D (edge C D P ((finRotate k).symm j))

private def g (L : Lifted C D) (j : Fin k) :=
  L.increment (edge C D P ((finRotate k).symm j))

omit [NeZero k] in
private theorem index_step (L : Lifted C D) (hL : Physical C D L) (j : Fin k) :
    B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (start C D P j) (g C D P L j)=C.centralSupporter D (edge C D P j) := by
  have h := gap C D L (edge C D P ((finRotate k).symm j))
  simp only [first,last,hL.positive_order,Bool.false_eq_true,ite_false,←edge_next,
    Equiv.apply_symm_apply] at h
  change B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (C.centralSupporter D (edge C D P ((finRotate k).symm j))) (L.increment _)=_
  rw [h,B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_position]

private theorem rim_succ (n : Nat) : rim (k:=k) (n+1)=finRotate k (rim n) := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  simp only [rim,Fin.val_mk,Nat.mod_add_mod]

private theorem prefix_index (L : Lifted C D) (hL : Physical C D L) (j : Nat) :
    B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (start C D P 0) (startSum (g C D P L) j)=start C D P (rim j) := by
  induction j with
  | zero =>
    rw [startSum,B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_zero]
    congr 1
  | succ n ih =>
    rw [startSum]
    have compose (a : Fin C.boundary.count) (i j : Nat) : B15.K9.Exterior.SupportOrder.NineExterior.Arc.point a (i+j)=B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (B15.K9.Exterior.SupportOrder.NineExterior.Arc.point a i) j := by
      apply Fin.ext
      simp only [B15.K9.Exterior.SupportOrder.NineExterior.Arc.point,Fin.val_mk,Nat.mod_add_mod,Nat.add_assoc]
    rw [compose,ih,index_step C D P L hL,rim_succ]
    simp only [start,Equiv.symm_apply_apply]

private def indexing : I ≃ Fin C.boundary.count :=
  let a := start C D P 0
  let e : I ≃ I :=
    Equiv.ofBijective (fun i:I=>B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (Fin.cast hB a) i.val)
      ⟨B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_injective _,Finite.surjective_of_injective (B15.K9.Exterior.SupportOrder.NineExterior.Arc.point_injective _)⟩
  e.trans (finCongr hB.symm)

omit [NeZero D.size] in
private theorem indexing_val (i : I) :
    indexing C D P hB i=B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (start C D P 0) i.val := by
  apply Fin.ext
  change ((start C D P 0).val+i.val)%14=((start C D P 0).val+i.val)%C.boundary.count
  exact congrArg (fun n : Nat => ((start C D P 0).val+i.val)%n) hB.symm

private theorem label_at (L : Lifted C D) (hL : Physical C D L) (j : Fin k) (t : Nat) :
    indexing C D P hB (firstAt (g C D P L) j t)=B15.K9.Exterior.SupportOrder.NineExterior.Arc.point (start C D P j) t := by
  rw [indexing_val]
  have he := prefix_index C D P L hL j.val
  have hj : rim j.val=j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [hj] at he
  rw [←he]
  apply Fin.ext
  simp only [B15.K9.Exterior.SupportOrder.NineExterior.Arc.point,firstAt,outer,Fin.val_mk,hB,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

@[no_expose] def build (L : Lifted C D) (hL : Physical C D L) : Actual C k d where
  g := g C D P L
  total := by
    let e : Fin k ≃ Fin D.size := (finRotate k).symm.trans (finCongr (boundary_size C D P).symm)
    exact (Equiv.sum_comp e L.increment).trans hL.total
  small := fun j=>hL.small _
  index := indexing C D P hB
  next := by
    intro i
    rw [indexing_val,indexing_val,C.boundary_next_eq_rotate]
    apply Fin.ext
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change ((start C D P 0).val+((i.val+1)%14))%C.boundary.count=
      (((start C D P 0).val+i.val)%C.boundary.count+1)%C.boundary.count
    simp only [hB,Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
  core := label C D P
  interior := fun i=>C.centralCutData.interior (label_mem C D P i)
  graph := fun a b=>decide (DiskCovering.N25.Lower.Classification.GeneralCentralCoreActual.graph C D P a b)
  adj := fun _ _=>by simp only [decide_eq_true_eq]; rfl
  degrees := fun i => by simpa only [decide_eq_true_eq] using graph_deep_degree C D P i
  counts := fun a b h => by simpa only [decide_eq_true_eq] using graph_face_incidence C D P a b (of_decide_eq_true h)
  boundary := fun a b h => decide_eq_true_eq.mpr (graph_rim C D P a b h)
  fan := by
    intro j t ht
    have h := hL.face (edge C D P ((finRotate k).symm j)) t ht
    rw [←edge_next,Equiv.apply_symm_apply] at h
    simpa only [label_at C D P hB L hL,label_shell,shellLabel,start,edge] using h
  guard := by
    intro j
    have e := label_at C D P hB L hL j (g C D P L j)
    rw [index_step C D P L hL j] at e
    have rot : Fin.cast (boundary_size C D P).symm (finRotate k j)=
        finRotate D.size (Fin.cast (boundary_size C D P).symm j) := edge_next C D P j
    simpa only [e,C.centralSupporter_owner,label_shell,shellLabel,edge,rot] using hL.support_face (edge C D P j)

end
end DiskCovering.N25.Lower.Classification.B14FullDiagram
