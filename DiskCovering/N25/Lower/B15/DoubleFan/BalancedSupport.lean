module

public import DiskCovering.N25.Lower.B15.DoubleFan.BalancedNeighbors
public import DiskCovering.N25.Lower.Classification.Annulus.ShortFan

@[expose] public section

/-! The two endpoint adjacencies of every balanced fan come directly from
its original exterior face. Only the intermediate owner of a double step
requires a further incidence. -/

namespace DiskCovering.N25.Lower.B15.DoubleFan.Balanced

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
noncomputable section
open scoped Classical

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) (hd : (deepSites C.center).card=2)

def shellEdge (b i : Shell) : Fin C.centralBoundary.size :=
  Fin.cast (Classification.GeneralCentralCoreActual.boundary_size C C.centralBoundary (DiskCovering.N25.Lower.B15.DoubleFan.Central.parameters C hB hd)).symm (b+i)

theorem shellEdge_vertex (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b i : Shell) :
    siteRaw C hB hd m b true (shell i)=C.centralBoundary.vertex (shellEdge C hB hd b i) := by
  rw [site_shell]
  exact Classification.GeneralCentralCoreActual.label_shell C C.centralBoundary (DiskCovering.N25.Lower.B15.DoubleFan.Central.parameters C hB hd) (b+i)

theorem shellEdge_next (b i : Shell) :
    shellEdge C hB hd b (i+1)=finRotate C.centralBoundary.size (shellEdge C hB hd b i) := by
  apply Fin.ext
  have size := Classification.GeneralCentralCoreActual.boundary_size C C.centralBoundary (DiskCovering.N25.Lower.B15.DoubleFan.Central.parameters C hB hd)
  change (b+(i+1)).val= (finRotate C.centralBoundary.size (shellEdge C hB hd b i)).val
  rw [show b+(i+1)=b+i+1 by abel,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  simp only [shellEdge,Fin.val_cast,size]
  rfl

def EndOwners (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) : Prop :=
  ∀ i, siteRaw C hB hd m b true (outer (ownerStart i+fanSize i)) =
    C.centralBoundary.support (shellEdge C hB hd b i)

def MiddleOwners (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) : Prop :=
  ∀ i : Shell, fanSize i=2 →
    VoronoiAdjacent C.center (siteRaw C hB hd m b true (outer (ownerStart i+1)))
      (C.centralBoundary.vertex (shellEdge C hB hd b i))

theorem from_supporters (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell)
    (ends : EndOwners C hB hd m b) (middle : MiddleOwners C hB hd m b) : FanNeighbors C hB hd m b := by
  constructor
  · intro i
    dsimp only [Adjacent]
    rw [ends i,shellEdge_vertex,shellEdge_vertex,shellEdge_next]
    exact ⟨C.central_support_left_adj _ _, C.central_support_right_adj _ _⟩
  · intro i hi
    dsimp only [Adjacent]
    rw [shellEdge_vertex]
    exact middle i hi

theorem support_impossible (hn : ¬DiskCovering.N25.Lower.B15.DoubleFan.Central.Chord C hB hd) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (b : Shell) (ends : EndOwners C hB hd m b) (middle : MiddleOwners C hB hd m b) : False :=
  neighbors_impossible C hB hd hn m b (from_supporters C hB hd m b ends middle)

def slot (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (n : Nat) : Fin C.boundary.count :=
  Fin.cast hB.symm (ownerCode m ⟨n%15,by omega⟩)

theorem at_slot (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell) (n : Nat) :
    siteRaw C hB hd m b true (outer n)=C.boundary.owner (slot C hB m n) := by
  have h : n % 15 < 15 := Nat.mod_lt _ (by decide)
  dsimp only [siteRaw, outer, slot]
  exact dite_eq_left h

theorem shellEdge_prev (b i : Shell) : shellEdge C hB hd b (i-1) =
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.centralBoundary (shellEdge C hB hd b i) := by
  apply (finRotate C.centralBoundary.size).injective
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous,←shellEdge_next,sub_add_cancel]

private theorem slot_order (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (n : Nat) :
    let a := slot C hB m n
    let b := slot C hB m (n+2)
    let t := slot C hB m (n+1)
    (0<Classification.Annulus.coordinate a t ∧ Classification.Annulus.coordinate a t<Classification.Annulus.coordinate a b) ∨
    (0<Classification.Annulus.coordinate b t ∧ Classification.Annulus.coordinate b t<Classification.Annulus.coordinate b a) := by
  have hco1 : ∀ x : Anchor, Classification.Annulus.coordinate x (x + 1) = 1 := by decide +kernel
  have hco2 : ∀ x : Anchor, Classification.Annulus.coordinate x (x + 2) = 2 := by decide +kernel
  have hm := m.shift.isLt
  let u := n % 15
  have hu : u < 15 := Nat.mod_lt _ (by decide)
  have h1 : (n + 1) % 15 = (u + 1) % 15 := by rw [Nat.mod_add_mod]
  have h2 : (n + 2) % 15 = (u + 2) % 15 := by rw [Nat.mod_add_mod]
  let x0 := ownerCode m ⟨n % 15, by omega⟩
  let x1 := ownerCode m ⟨(n + 1) % 15, by omega⟩
  let x2 := ownerCode m ⟨(n + 2) % 15, by omega⟩
  cases hr : m.reversed
  · have e1 : x1 = x0 + 1 := Fin.ext (by
      simp only [x1, x0, ownerCode, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr, Bool.false_eq_true,
        ite_false, Fin.val_add, Fin.val_mk, h1]
      omega)
    have e2 : x2 = x0 + 2 := Fin.ext (by
      simp only [x2, x0, ownerCode, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr, Bool.false_eq_true,
        ite_false, Fin.val_add, Fin.val_mk, h2]
      omega)
    left
    change 0 < Classification.Annulus.coordinate (Fin.cast hB.symm x0) (Fin.cast hB.symm x1) ∧
      Classification.Annulus.coordinate (Fin.cast hB.symm x0) (Fin.cast hB.symm x1) <
      Classification.Annulus.coordinate (Fin.cast hB.symm x0) (Fin.cast hB.symm x2)
    rw [Classification.Annulus.coordinate_cast hB.symm, Classification.Annulus.coordinate_cast hB.symm, e1, e2, hco1, hco2]
    omega
  · have e1 : x1 = x2 + 1 := Fin.ext (by
      simp only [x1, x2, ownerCode, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr, ite_true, Fin.val_add,
        Fin.val_mk, h1, h2]
      omega)
    have e0 : x0 = x2 + 2 := Fin.ext (by
      simp only [x0, x2, ownerCode, DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index, hr, ite_true, Fin.val_add,
        Fin.val_mk, h2]
      omega)
    right
    change 0 < Classification.Annulus.coordinate (Fin.cast hB.symm x2) (Fin.cast hB.symm x1) ∧
      Classification.Annulus.coordinate (Fin.cast hB.symm x2) (Fin.cast hB.symm x1) <
      Classification.Annulus.coordinate (Fin.cast hB.symm x2) (Fin.cast hB.symm x0)
    rw [Classification.Annulus.coordinate_cast hB.symm, Classification.Annulus.coordinate_cast hB.symm, e1, e0, hco1, hco2]
    omega

theorem middle_of_single_steps (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (b : Shell)
    (ends : EndOwners C hB hd m b) (simple : Classification.Annulus.SingleSteps C) : MiddleOwners C hB hd m b := by
  intro i hi
  let d := shellEdge C hB hd b i
  let a := slot C hB m (ownerStart i)
  let e := slot C hB m (ownerStart i+2)
  let t := slot C hB m (ownerStart i+1)
  have left := ends (i-1)
  rw [previous_end,at_slot,shellEdge_prev] at left
  have right := ends i
  rw [hi,at_slot] at right
  have ep : Classification.Annulus.Endpoints C C.centralBoundary d a e := by
    apply Or.inl
    constructor
    · apply C.boundary.owner_injective
      simpa only [C.centralSupporter_owner] using left
    · apply C.boundary.owner_injective
      simpa only [C.centralSupporter_owner] using right
  rw [at_slot]
  exact Classification.Annulus.intermediate_either C C.centralBoundary d (C.b15_two_deep_full hB hd).2.1
    (by omega) (by omega) ep (slot_order C hB m (ownerStart i)) simple

theorem unmarked_impossible (hn : ¬DiskCovering.N25.Lower.B15.DoubleFan.Central.Chord C hB hd) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (b : Shell) (ends : EndOwners C hB hd m b) (simple : Classification.Annulus.SingleSteps C) : False :=
  support_impossible C hB hd hn m b ends (middle_of_single_steps C hB hd m b ends simple)

end
end DiskCovering.N25.Lower.B15.DoubleFan.Balanced
