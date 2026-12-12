module

public import DiskCovering.N28.Lower.B16.K10.Core.Energy
meta import DiskCovering.N28.Lower.B16.K10.Core.Energy

@[expose] public section

namespace DiskCovering.N28.Lower.B16.K10.Core.FlatPlacement
open DiskCovering.N28.Lower.B16.FlatPlacement (Faces Placement anchor center edge rim witness)
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell cell_distance_le)
open Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase DiskCovering.Energy.Simplex.SignedCircleCertificate
open scoped Classical BigOperators

noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d} {corners : Faces} (T : Placement C corners)

namespace Placement
open DiskCovering.N28.Lower.B16.FlatPlacement.Placement (count cycle ends label motion port triangle turns)

private theorem ten_face {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (i : Fin 38) :
    ∃ f : VoronoiFace d, ∀ j : Fin 3,T.label (corners i j) ∈ f.val := by
  obtain ⟨f,hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face hn hp
    (T.triangle i).1 (T.triangle i).2.1 (T.triangle i).2.2
  refine ⟨f,?_⟩
  intro j
  rw [hf]
  fin_cases j <;> simp

private def ten_point {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ) (v : Fin 82) : Point :=
  T.motion (if h : v.val<16 then C.switch (T.port ⟨v.val,h⟩)
    else if k : v.val<44 then d (T.label ⟨v.val-16,by omega⟩)
    else ((ten_face T) hn hp ⟨v.val-44,by omega⟩).choose.witness)

private theorem ten_anchor {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (i : Fin 16) : (ten_point T) hn hp (anchor i)=T.motion (C.switch (T.port i)) := by
  simp [ten_point,anchor,i.isLt]

private theorem ten_center {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (i : Fin 28) : (ten_point T) hn hp (center i)=T.motion (d (T.label i)) := by
  simp [ten_point,center,show ¬16+i.val<16 by omega,show 16+i.val<44 by omega]

private theorem ten_witness {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (i : Fin 38) : (ten_point T) hn hp (witness i)=T.motion ((ten_face T) hn hp i).choose.witness := by
  simp [ten_point,witness,show ¬44+i.val<16 by omega,show ¬44+i.val<44 by omega]

private theorem ten_distance (x y : Point) : sqDist (T.motion x) (T.motion y) = sqDist x y := by
  simp only [motion,T.cycle.frame_sqDist,(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist C)]

private theorem ten_rods {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (hU : NormalizedCover d upperRadius) (e : Fin 146) :
    sqDist ((ten_point T) hn hp (edge corners e).1) ((ten_point T) hn hp (edge corners e).2) ≤ upperRadius^2 := by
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
    simp only [edge,h,ite_true,ten_anchor,ten_center,ten_distance]
    exact cell_distance_le hU.covering hc
  · let i := Fin.ofNat 38 ((e.val-32)/3)
    let j := Fin.ofNat 3 ((e.val-32)%3)
    let f := ((ten_face T) hn hp i).choose
    have hc := f.witness_mem hn.no_three_collinear _ (((ten_face T) hn hp i).choose_spec j)
    simp only [edge,h,ite_false,ten_center,ten_witness,ten_distance]
    exact cell_distance_le hU.covering hc

private theorem ten_cap :
    Real.arcsin upperRadius / Real.pi ≤ (Classification.FlatNetwork.gapCap : ℝ) := by
  have hs : Exact.Interval.RationalTrig50.checkSmallSinPi Classification.FlatNetwork.gapCap
      ⟨22572499143/10^11,22572499144/10^11⟩ = true := by native_decide
  have h := Classification.OwnerWindow.asin_lt_phase (x := upperRadius)
    (by norm_num [upperRadius,upperRadiusQ]) (by norm_num [Classification.FlatNetwork.gapCap]) hs
    (by norm_num [upperRadius,upperRadiusQ])
  exact (div_le_iff₀ Real.pi_pos).mpr (by linarith)

private theorem ten_ordered (hU : NormalizedCover d upperRadius)
    (w : TenCore.Energy.Witness) :
    CappedTurns (TenCore.Energy.circle w) T.gap (fun i => T.turns i.val) := by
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
    exact ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C) hU (by norm_num [upperRadius,upperRadiusQ]) hU.covering _).2.trans ten_cap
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
    simpa only [DiskCovering.N28.Lower.B16.FlatPlacement.Placement.gap,Geometry.Radial.BoundaryPhase.gap,hz,sub_zero] using ht.symm

theorem excludes_ten {d : Fin 28 → Point} {C : BoundaryCycle d}
    {w : TenCore.Energy.Witness} (G : Placement C (TenCore.Energy.corners w))
    {σ : ℝ} (hn : NormalizedCover d σ) (hp : PrivateWitnesses d σ)
    (hU : NormalizedCover d upperRadius) (checked : TenCore.Energy.acceptsRow w=true) : False := by
  apply TenCore.Energy.excludes_points checked ((ten_point G) hn hp) G.gap (fun i => G.turns i.val) 0
    ((ten_ordered G) hU w)
  · intro i
    rw [(ten_anchor G),zero_add]
    change G.cycle.frame (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C) (C.switch (G.port i)))=_
    rw [(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch C)]
    exact G.cycle.frame_point (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) i.val
  · exact (ten_rods G) hn hp hU

end Placement
end
end DiskCovering.N28.Lower.B16.K10.Core.FlatPlacement
