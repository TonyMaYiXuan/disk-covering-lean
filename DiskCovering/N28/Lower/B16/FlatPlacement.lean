module

public import DiskCovering.N28.Lower.Classification.FlatNetwork
public import DiskCovering.Geometry.Basic.OrderedBoundaryAnchors
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
public import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import DiskCovering.N28.Lower.Classification.OwnerWindow
meta import DiskCovering.N28.Lower.Classification.FlatNetwork
meta import DiskCovering.Geometry.Basic.OrderedBoundaryAnchors
meta import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
meta import DiskCovering.Energy.SupportCapacity.BoundaryArcResource
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
meta import DiskCovering.N28.Lower.Classification.OwnerWindow

@[expose] public section

namespace DiskCovering.N28.Lower.B16.FlatPlacement
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le)

open Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.FlatNetwork Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase DiskCovering.Energy.Simplex.SignedCircleCertificate
open scoped Classical BigOperators

abbrev Faces := Fin 38 → Fin 3 → Fin 28

def anchor (i : Fin 16) : Fin 82 := i.castLE (by decide)
def center (i : Fin 28) : Fin 82 := ⟨16+i.val,by omega⟩
def witness (i : Fin 38) : Fin 82 := ⟨44+i.val,by omega⟩
def rim (i : Fin 16) : Fin 28 := i.castLE (by decide)

def edge (corners : Faces) (e : Fin 146) : Fin 82 × Fin 82 :=
  if e.val<32 then
    let i := Fin.ofNat 16 (e.val/2)
    (anchor i,center (rim (if e.val%2=0 then i else finRotate 16 i)))
  else
    let i := Fin.ofNat 38 ((e.val-32)/3)
    let j := Fin.ofNat 3 ((e.val-32)%3)
    (witness i,center (corners i j))

def pairs := (List.finRange 16).flatMap fun i =>
  ((List.finRange 16).filter fun j => i < j).map fun j => (i,j)

def pairTable := pairs.toArray

def network (corners : Faces) (weights : Fin 146 → ℕ) : Network 82 16 120 146 :=
  ⟨0,anchor,fun j => pairTable.getD j.val (0,0),edge corners,weights⟩

structure Placement {d : Fin 28 → Point} (C : BoundaryCycle d) (corners : Faces) where
  count : C.count=16
  label : Fin 28 → Fin 28
  cycle : CyclicMap 16
  ends : ∀ i : Fin 16, let j : Fin C.count := ⟨cycle.index i.val,count.symm ▸ cycle.index_lt i.val⟩
    ({label (rim i),label (rim (finRotate 16 i))} : Finset (Fin 28)) = {C.owner j,C.owner (C.next j)}
  triangle : ∀ f : Fin 38, let v := fun j => label (corners f j)
    VoronoiAdjacent d (v 0) (v 1) ∧ VoronoiAdjacent d (v 1) (v 2) ∧ VoronoiAdjacent d (v 2) (v 0)

def index (m : CyclicMap 16) (i : Fin 16) : Fin 16 := ⟨m.index i.val,m.index_lt i.val⟩

def rotateTo {n : ℕ} (a : Fin n) (m : CyclicMap 16) : CyclicMap 16 :=
  ⟨Fin.ofNat 16 (a.val+m.shift.val),m.reversed⟩

/-- Rebase a finite rotation or reflection on the original oriented owner
cycle. For reversed labels the indices still name the same boundary edges. -/
theorem rebased_owner {d : Fin 28 → Point} {C : BoundaryCycle d} (h16 : C.count=16)
    (owner : Fin 16 ≃ Fin C.count) (owner_next : ∀ i,owner (i+1)=C.next (owner i))
    (m : CyclicMap 16) (i : Fin 16) :
    owner (index m i) = ⟨(rotateTo (owner 0) m).index i.val,
      lt_of_lt_of_le ((rotateTo (owner 0) m).index_lt i.val) (le_of_eq h16.symm)⟩ := by
  have pos (j : Fin 16) : (owner j).val=((owner 0).val+j.val)%16 := by
    have hs : Function.Semiconj owner (finRotate 16) (finRotate C.count) := fun j => by
      rw [finRotate_apply,owner_next]
      exact Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val _).symm
    have hz : (finRotate 16)^[j.val] 0=j := Fin.ext (by
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_zero,Nat.zero_add,Nat.mod_eq_of_lt j.isLt])
    have hm := congrArg Fin.val (hs.iterate_right j.val 0)
    rw [hz,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val] at hm
    exact hm.trans (congrArg (fun n => ((owner 0).val+j.val)%n) h16)
  apply Fin.ext
  rw [pos]
  let s := m.shift.val
  let a := (owner 0).val
  have ha : a<16 := lt_of_lt_of_le (owner 0).isLt (le_of_eq h16)
  have hs : s<16 := m.shift.isLt
  have hi := i.isLt
  change (a+(if m.reversed then (s+16-i.val)%16 else (s+i.val)%16))%16 =
    (if m.reversed then ((a+s)%16+16-i.val)%16 else ((a+s)%16+i.val)%16)
  cases h : m.reversed <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> omega

noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {corners : Faces} (T : Placement C corners)

namespace Placement

def port (i : Fin 16) : Fin C.count := ⟨T.cycle.index i.val,T.count.symm ▸ T.cycle.index_lt i.val⟩
def turns (i : ℕ) := T.cycle.turn (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) i
def gap (i : Fin 16) := T.turns (i.val+1)-T.turns i.val
def motion (x : Point) := T.cycle.frame (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C) x)

theorem face_exists {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (i : Fin 38) :
    ∃ f : VoronoiFace d, ∀ j : Fin 3,T.label (corners i j) ∈ f.val := by
  obtain ⟨f,hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face hn hp
    (T.triangle i).1 (T.triangle i).2.1 (T.triangle i).2.2
  refine ⟨f,?_⟩
  intro j
  rw [hf]
  fin_cases j <;> simp

def points {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (v : Fin 82) : Point :=
  T.motion (if h : v.val<16 then C.switch (T.port ⟨v.val,h⟩)
    else if k : v.val<44 then d (T.label ⟨v.val-16,by omega⟩)
    else (T.face_exists hn hp ⟨v.val-44,by omega⟩).choose.witness)

private theorem at_anchor {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (i : Fin 16) : T.points hn hp (anchor i)=T.motion (C.switch (T.port i)) := by
  simp [points,anchor,i.isLt]

private theorem at_center {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (i : Fin 28) : T.points hn hp (center i)=T.motion (d (T.label i)) := by
  simp [points,center,show ¬16+i.val<16 by omega,show 16+i.val<44 by omega]

private theorem at_witness {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (i : Fin 38) : T.points hn hp (witness i)=T.motion (T.face_exists hn hp i).choose.witness := by
  simp [points,witness,show ¬44+i.val<16 by omega,show ¬44+i.val<44 by omega]

private theorem distance (x y : Point) : sqDist (T.motion x) (T.motion y) = sqDist x y := by
  simp only [motion,T.cycle.frame_sqDist,(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist C)]

private theorem rods {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (hU : NormalizedCover d upperRadius) (e : Fin 146) :
    sqDist (T.points hn hp (edge corners e).1) (T.points hn hp (edge corners e).2) ≤ upperRadius^2 := by
  by_cases h : e.val<32
  · let i := Fin.ofNat 16 (e.val/2)
    let j := T.port i
    let k := if e.val%2=0 then i else finRotate 16 i
    have hm : T.label (rim k) ∈ ({C.owner j,C.owner (C.next j)} : Finset (Fin 28)) := by
      have ends : ({T.label (rim i),T.label (rim (finRotate 16 i))} : Finset _) =
          {C.owner j,C.owner (C.next j)} := T.ends i
      rw [← ends]
      dsimp only [k]
      split <;> simp
    have hc : VoronoiCell d (T.label (rim k)) (C.switch j) := by
      rcases Finset.mem_insert.mp hm with h1|h2
      · rw [h1]
        exact (C.switch_cells j).1
      · rw [Finset.mem_singleton.mp h2]
        exact (C.switch_cells j).2
    simp only [edge,h,ite_true,at_anchor,at_center,distance]
    exact cell_distance_le hU.covering hc
  · let i := Fin.ofNat 38 ((e.val-32)/3)
    let j := Fin.ofNat 3 ((e.val-32)%3)
    let f := (T.face_exists hn hp i).choose
    have hc := f.witness_mem hn.no_three_collinear _ ((T.face_exists hn hp i).choose_spec j)
    simp only [edge,h,ite_false,at_center,at_witness,distance]
    exact cell_distance_le hU.covering hc

private theorem physical_cap :
    Real.arcsin upperRadius / Real.pi ≤ (Classification.FlatNetwork.gapCap : ℝ) := by
  have hs : Exact.Interval.RationalTrig50.checkSmallSinPi Classification.FlatNetwork.gapCap
      ⟨22572499143/10^11,22572499144/10^11⟩ = true := by native_decide
  have h := Classification.OwnerWindow.asin_lt_phase (x := upperRadius)
    (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [Classification.FlatNetwork.gapCap]) hs
    (by norm_num [upperRadius,upperRadiusQ])
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)

private theorem ordered (hU : NormalizedCover d upperRadius)
    (weights : Fin 146 → ℕ) (row : Response 82) :
    CappedTurns ((network corners weights).circle row) T.gap (fun i => T.turns i.val) := by
  have hper : (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) 16=(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) 0+1 := by
    rw [(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C) (by have := T.count; omega),(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_zero C),zero_add]
  have step (i : Fin 16) : T.gap i = (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C) (C.next
      ⟨T.cycle.gapIndex i,T.count.symm ▸ T.cycle.gapIndex_lt i⟩) := by
    let k : Fin C.count := ⟨T.cycle.gapIndex i,T.count.symm ▸ T.cycle.gapIndex_lt i⟩
    have h : (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) (k.val+1)-(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) k.val=(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C) k := by
      unfold Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap
      split_ifs with hh
      · rfl
      · rw [(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C) (by omega)]
    change T.cycle.turn (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) (i.val+1)-T.cycle.turn (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) i.val=_
    rw [T.cycle.turn_step (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) hper]
    exact h.trans ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq C) k)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [step]
    exact ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos C) _).le
  · intro i
    rw [step]
    exact ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) hU (by norm_num [upperRadius,upperRadiusQ]) hU.covering _).2.trans physical_cap
  · have sum_gap : (∑ i,T.gap i) = ∑ j ∈ Finset.range 16, (T.turns (j+1)-T.turns j) :=
      Fin.sum_univ_eq_sum_range (fun j => T.turns (j+1)-T.turns j) 16
    rw [sum_gap,Finset.sum_range_sub]
    change T.cycle.turn (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) 16-T.cycle.turn (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) 0=1
    rw [T.cycle.turn_period]
    ring
  · intro i
    have ht := Geometry.Radial.BoundaryPhase.prefix_gap 16 T.turns i.val i.isLt.le
    have hz : T.turns 0=0 := T.cycle.turn_zero (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C)
    rw [prefixSet,Finset.sum_filter]
    simpa only [gap,Geometry.Radial.BoundaryPhase.gap,hz,sub_zero] using ht.symm

include T in
theorem excluded {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (hU : NormalizedCover d upperRadius) (weights : Fin 146 → ℕ) (row : Response 82)
    (checked : (network corners weights).check row=true) : False := by
  apply (network corners weights).exclude row checked (T.points hn hp) T.gap (fun i => T.turns i.val) 0
    (T.ordered hU weights row)
  · intro i
    change T.points hn hp (anchor i)=_
    rw [T.at_anchor,zero_add]
    change T.cycle.frame (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C) (C.switch (T.port i)))=_
    rw [(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch C)]
    exact T.cycle.frame_point (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) i.val
  · exact T.rods hn hp hU

end Placement

end
end DiskCovering.N28.Lower.B16.FlatPlacement
