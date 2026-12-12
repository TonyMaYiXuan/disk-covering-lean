module

public import DiskCovering.N18.Lower.Classification.PhysicalCapsCycle

@[expose] public section

/-!
Actual BB chord to complete bounded cap.

The cap is obtained by filling the chord and its shorter original owner
path.  Its full triangle table is read from the unique actual filling and
then proved to be a polygon dissection with two, three, or four vertices.
There is no independently chosen cap triangulation.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Root (fourRodCap)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

variable {R : ℝ} (P : StrictInput R)

def ownerRing (z : ℤ) (d : Nat) (hd : 2≤d) (hspan : d+1≤P.boundary.count)
    (hchord : (graph P).Adj
      (P.boundary.owner (P.ownerIndex z))
      (P.boundary.owner (P.ownerIndex (z+(d : ℤ))))) : ActualRing P where
  length := d+1
  three_le := by omega
  vertex := fun i => P.boundary.owner (P.ownerBlock z (d+1) i)
  injective := P.boundary.owner_injective.comp (P.ownerBlock_injective z (d+1) hspan)
  adjacent := by
    intro i
    by_cases hi : i.val<d
    · have hnext : (finRotate (d+1) i).val=i.val+1 := by
        rw [finRotate_val,Nat.mod_eq_of_lt (by omega)]
      have hactual := boundary_step_adj P (P.ownerIndex (z+(i.val : ℤ)))
      change (graph P).Adj (P.boundary.owner (P.ownerIndex (z+(i.val : ℤ))))
        (P.boundary.owner (P.ownerIndex (z+((finRotate (d+1) i).val : ℤ))))
      rw [hnext]
      have hindex : z+((i.val+1 : Nat) : ℤ)=(z+(i.val : ℤ))+1 := by push_cast; ring
      rw [hindex,P.ownerIndex_succ]
      exact hactual
    · have hilast : i.val=d := by have := i.isLt; omega
      have hnext : (finRotate (d+1) i).val=0 := by
        rw [finRotate_val,hilast,Nat.mod_self]
      change (graph P).Adj (P.boundary.owner (P.ownerIndex (z+(i.val : ℤ))))
        (P.boundary.owner (P.ownerIndex (z+((finRotate (d+1) i).val : ℤ))))
      simpa only [hilast,hnext,Nat.cast_zero,add_zero] using hchord.symm

theorem ownerRing_vertices_outer (z : ℤ) (d : Nat) (hd : 2≤d)
    (hspan : d+1≤P.boundary.count) (hchord) :
    (ownerRing P z d hd hspan hchord).vertices P ⊆
      P.diagram.toPreparedCover.boundaryOwners := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
  exact (P.boundary.owner_range _).2 ⟨P.ownerBlock z (d+1) i,rfl⟩

theorem ownerRing_anchor_block (z : ℤ) (d : Nat) (hd : 2≤d)
    (hspan : d+1≤P.boundary.count) (hchord) :
    ∀ a∈(ownerRing P z d hd hspan hchord).vertices P,
      ∃ t, P.ownerTurn z≤t ∧ t≤P.ownerTurn (z+((d+1 : Nat) : ℤ)) ∧
        VoronoiCell P.diagram.center a (boundaryPoint t) := by
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  have hi : i.val < d+1 := i.isLt
  have hstart := (P.ownerTurn_span_bounds z i.val).1
  have hend := (P.ownerTurn_span_bounds (z+(i.val : ℤ)) (d+1-i.val)).1
  have hcast : ((d+1-i.val : Nat) : ℤ)=((d+1 : Nat) : ℤ)-(i.val : ℤ) :=
    Nat.cast_sub (by have := i.isLt; omega)
  have hindex : (z+(i.val : ℤ))+((d+1-i.val : Nat) : ℤ)=z+((d+1 : Nat) : ℤ) := by
    rw [hcast]
    ring
  rw [hindex] at hend
  exact ⟨P.ownerTurn (z+(i.val : ℤ)),by linarith,by linarith,
    P.ownerTurn_start_cell (z+(i.val : ℤ))⟩

/-- The actual chord is bounded before any cap is chosen.  Both extreme
responsibility anchors, including the last owner's endpoint, are used.
-/
theorem actual_BB_short_chord_bound (z : ℤ) (d : Nat) (hd : 2≤d)
    (hB : P.boundary.count≤13) (hshort : 2*d≤P.boundary.count)
    (hchord : (graph P).Adj (P.boundary.owner (P.ownerIndex z))
      (P.boundary.owner (P.ownerIndex (z+(d : ℤ))))) :
    P.ownerTurn (z+((d+1 : Nat) : ℤ))-P.ownerTurn z < (fourRodCap : ℝ) ∧
      d≤P.boundary.count-10 := by
  have hspan : d+1≤P.boundary.count := by omega
  obtain ⟨f,hf0,hf1⟩ := edge_faces_nonempty P hchord
  apply P.bb_short_span_bound f (P.ownerIndex z) (P.ownerIndex (z+(d : ℤ)))
    (by simpa only [vertices_eq] using hf0)
    (by simpa only [vertices_eq] using hf1)
    d (P.ownerBlockSet z (d+1)) hB hshort
    (P.ownerBlockSet_card z (d+1) hspan)
    (P.ownerTurn_start_cell z) (P.ownerTurn_cap_end_cell z d)
    (P.ownerTurn_span_sum_set z (d+1) hspan)

/-- All data of a nontrivial rooted cap, with the original faces still
available for the eventual full-face bijection. -/
structure OwnerChordCap (z : ℤ) (d : Nat) (hd : 2≤d)
    (hspan : d+1≤P.boundary.count)
    (hchord : (graph P).Adj (P.boundary.owner (P.ownerIndex z))
      (P.boundary.owner (P.ownerIndex (z+(d : ℤ))))) where
  coeff : Face P → ZMod 2
  fill : (∑ f, coeff f • faceBoundary P f)=(ownerRing P z d hd hspan hchord).chain P
  onlyBBB : ∀ f, coeff f≠0 → BBB P f
  step_bound : d≤P.boundary.count-10
  dissection : DiskCovering.N18.Lower.Classification.Census.PolygonDissection (List.range (d+1))
    (DiskCovering.N18.Lower.Classification.Census.finFaceTable ((ownerRing P z d hd hspan hchord).codedFaces P coeff))

def OwnerChordCap.cap {z : ℤ} {d : Nat} {hd hspan hchord}
    (C : OwnerChordCap P z d hd hspan hchord) : DiskCovering.N18.Lower.Classification.Census.Cap :=
  ⟨d-1,DiskCovering.N18.Lower.Classification.Census.finFaceTable ((ownerRing P z d hd hspan hchord).codedFaces P C.coeff)⟩

theorem OwnerChordCap.admissible {z : ℤ} {d : Nat} {hd hspan hchord}
    (C : OwnerChordCap P z d hd hspan hchord) :
    DiskCovering.N18.Lower.Classification.Census.CapDissection (P.boundary.count-11) (C.cap P) := by
  constructor
  · have h := C.step_bound
    change d-1≤P.boundary.count-11
    omega
  · have hsize : d-1+2=d+1 := by omega
    simpa only [OwnerChordCap.cap,hsize] using C.dissection

/-- The producer takes a real BB chord and returns its complete actual
BBB cap.  Connectedness is supplied by the proved inner disk, not by an
assumed cap decomposition. -/
theorem actual_owner_chord_cap (L : RawInnerLabeling P)
    (z : ℤ) (d : Nat) (hd : 2≤d)
    (hshort : 2*d≤P.boundary.count)
    (hchord : (graph P).Adj (P.boundary.owner (P.ownerIndex z))
      (P.boundary.owner (P.ownerIndex (z+(d : ℤ))))) :
    Nonempty (OwnerChordCap P z d hd (by omega) hchord) := by
  have hB : P.boundary.count≤13 := by
    have hb := L.branch_mem
    have hbc := L.boundary_count
    simp only [DiskCovering.N18.Lower.Classification.Census.branches,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb | hb | hb | hb | hb <;>
      rw [hb] at hbc <;> simp only at hbc <;> omega
  have hspan : d+1≤P.boundary.count := by omega
  let ring := ownerRing P z d hd hspan hchord
  obtain ⟨coeff,hfill,_⟩ := existsUnique_cycle_filling P (ring.chain P) (ring.chain_closed P)
  have hshort' := actual_BB_short_chord_bound P z d hd hB hshort hchord
  have hBBB : ∀ f, coeff f≠0 → BBB P f := by
    apply short_bb_filling_only_BBB P coeff (ring.chain P) hfill
      (ring.vertices P) (ring.chain_supportedOn P)
      (ownerRing_vertices_outer P z d hd hspan hchord) L.connected hshort'.1
      (ownerRing_anchor_block P z d hd hspan hchord)
  have hvertices := ring.BBB_filling_supported_vertices P coeff hfill hBBB
  have hdissection := ring.small_filling_dissection P coeff hfill hvertices
    (by change d+1≤4; omega)
  exact ⟨⟨coeff,hfill,hBBB,hshort'.2,hdissection⟩⟩

end
end DiskCovering.N18.Lower.Classification.ActualDisk
