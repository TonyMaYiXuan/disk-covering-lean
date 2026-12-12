module

public import DiskCovering.N14.Lower.Classification.BoundaryIncidence
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
public import DiskCovering.Geometry.FiniteComplex.FiniteRodArc

@[expose] public section

/-! Four genuine rods rule out a middle-length outer chord.  The two
endpoints are the first owner's left endpoint and the last owner's right
endpoint.  The lifted arc and its complement are both controlled by all
the actual responsibility gaps, including the cut in the cyclic order. -/
namespace DiskCovering.N14.Lower.Classification
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.Geometry.FiniteComplex.FiniteRodArc
noncomputable section

namespace ActualBoundaryData
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
variable {ρ : ℝ} (D : ActualBoundaryData ρ)

def cyclicIndex (start : Fin D.boundaryCount) (k : ℕ) : Fin D.boundaryCount :=
  ⟨(start.val+k)%D.boundaryCount,Nat.mod_lt _ D.cycle.count_pos⟩

def cyclicMap (start : Fin D.boundaryCount) : CyclicMap D.boundaryCount :=
  ⟨start,false⟩

def cyclicTurn (start : Fin D.boundaryCount) (k : ℕ) : ℝ :=
  (D.cyclicMap start).turn D.liftedTurn k

theorem cyclicIndex_zero (start : Fin D.boundaryCount) :
    D.cyclicIndex start 0=start := by
  apply Fin.ext
  simp [cyclicIndex,Nat.mod_eq_of_lt start.isLt]

theorem cyclicIndex_next (start : Fin D.boundaryCount) (k : ℕ) :
    D.cyclicIndex start (k+1)=D.cycle.next (D.cyclicIndex start k) := by
  apply Fin.ext
  change (start.val+(k+1))%D.boundaryCount =
    ((start.val+k)%D.boundaryCount+1)%D.boundaryCount
  rw [Nat.mod_add_mod]
  congr 1

theorem cyclicTurn_zero (start : Fin D.boundaryCount) : D.cyclicTurn start 0=0 :=
  (D.cyclicMap start).turn_zero D.liftedTurn

theorem cyclicTurn_period (start : Fin D.boundaryCount) :
    D.cyclicTurn start D.boundaryCount=1 := by
  have h := (D.cyclicMap start).turn_period D.liftedTurn
  rw [(D.cyclicMap start).turn_zero,zero_add] at h
  exact h

theorem cyclicTurn_gap (start : Fin D.boundaryCount) (i : Fin D.boundaryCount) :
    D.cyclicTurn start (i.val+1)-D.cyclicTurn start i.val =
      D.responsibility (D.cyclicIndex start i.val) := by
  rw [cyclicTurn,cyclicTurn,(D.cyclicMap start).turn_step D.liftedTurn D.liftedTurn_period]
  exact D.liftedTurn_gap (D.cyclicIndex start i.val)

theorem cyclicTurn_bounds (hρ : ρ<radiusMajorant)
    (start : Fin D.boundaryCount) (k : ℕ) (hk : k≤D.boundaryCount) :
    0≤D.cyclicTurn start k ∧ D.cyclicTurn start k≤1 ∧
    D.cyclicTurn start k≤(k : ℝ)*responsibilityCap ∧
    1-D.cyclicTurn start k≤((D.boundaryCount-k : ℕ) : ℝ)*responsibilityCap := by
  have hgap (j : ℕ) (hj : j<D.boundaryCount) :
      D.cyclicTurn start (j+1)-D.cyclicTurn start j≤responsibilityCap := by
    rw [D.cyclicTurn_gap start ⟨j,hj⟩]
    exact (D.responsibility_lt_cap hρ _).le
  have hneg (j : ℕ) (hj : j<D.boundaryCount) :
      -D.cyclicTurn start (j+1)-(-D.cyclicTurn start j)≤0 := by
    have hp := D.responsibility_pos (D.cyclicIndex start j)
    rw [← D.cyclicTurn_gap start ⟨j,hj⟩] at hp
    linarith
  have hfirst := gap_chain_upper (D.cyclicTurn start) D.boundaryCount
    responsibilityCap hgap 0 k (Nat.zero_le _) hk
  have hlast := gap_chain_upper (D.cyclicTurn start) D.boundaryCount
    responsibilityCap hgap k D.boundaryCount hk le_rfl
  have hlo := gap_chain_upper (fun j => -D.cyclicTurn start j) D.boundaryCount
    0 hneg 0 k (Nat.zero_le _) hk
  have hhi := gap_chain_upper (fun j => -D.cyclicTurn start j) D.boundaryCount
    0 hneg k D.boundaryCount hk le_rfl
  simp only [D.cyclicTurn_zero,D.cyclicTurn_period,Nat.sub_zero,mul_zero,
    neg_zero,sub_zero] at hfirst hlast hlo hhi
  exact ⟨by linarith,by linarith,hfirst,hlast⟩

theorem cyclic_anchor (start : Fin D.boundaryCount) (k : ℕ) :
    (D.cyclicMap start).frame D.liftedTurn
      (boundaryPoint (D.cycle.turns (D.cyclicIndex start k).castSucc)) =
      boundaryPoint (D.cyclicTurn start k) := by
  have h := (D.cyclicMap start).frame_point D.liftedTurn k
  change (D.cyclicMap start).frame D.liftedTurn
    (boundaryPoint (D.liftedTurn (D.cyclicIndex start k).castSucc.val)) = _ at h
  rw [D.liftedTurn_at] at h
  exact h

/-- The two site-to-witness rods come from this actual adjacent pair;
the other two are the actual closed boundary-arc endpoint rods. -/
theorem pair_four_rods (start : Fin D.boundaryCount) (n : ℕ) (hn : 0<n)
    (hedge : VoronoiAdjacent D.prepared.center (D.cycle.owner start)
      (D.cycle.owner (D.cyclicIndex start (n-1)))) :
    length (vsub (boundaryPoint 0) (boundaryPoint (D.cyclicTurn start n)))≤4*ρ := by
  let last := D.cyclicIndex start (n-1)
  let a := boundaryPoint (D.cycle.turns start.castSucc)
  let b := boundaryPoint (D.cycle.turns (D.cyclicIndex start n).castSucc)
  obtain ⟨w,hwi,hwj⟩ := hedge.2
  have ha : length (vsub a (D.prepared.center (D.cycle.owner start)))≤ρ :=
    length_le_of_sq_le D.prepared.cover.1
    (cell_distance_le D.prepared.cover (D.cycle.arc_endpoints start).1)
  have hwi' : length (vsub w (D.prepared.center (D.cycle.owner start)))≤ρ :=
    length_le_of_sq_le D.prepared.cover.1 (cell_distance_le D.prepared.cover hwi)
  have hwj' : length (vsub w (D.prepared.center (D.cycle.owner last)))≤ρ :=
    length_le_of_sq_le D.prepared.cover.1 (cell_distance_le D.prepared.cover hwj)
  have hnext : D.cyclicIndex start n=D.cycle.next last := by
    have he : n-1+1=n := by omega
    simpa only [he,last] using D.cyclicIndex_next start (n-1)
  have hb : b=D.cycle.switch last := by
    dsimp only [b]
    rw [hnext,D.cycle.switch_eq_next_start]
  have hb' : length (vsub (D.cycle.switch last)
      (D.prepared.center (D.cycle.owner last)))≤ρ :=
    length_le_of_sq_le D.prepared.cover.1
    (cell_distance_le D.prepared.cover (D.cycle.switch_cells last).1)
  rw [← hb] at hb'
  have h1 := length_vsub_triangle a (D.prepared.center (D.cycle.owner start)) w
  have h2 := length_vsub_triangle w (D.prepared.center (D.cycle.owner last)) b
  have h3 := length_vsub_triangle a w b
  rw [length_vsub_swap (D.prepared.center (D.cycle.owner start)) w] at h1
  rw [length_vsub_swap (D.prepared.center (D.cycle.owner last)) b] at h2
  have hab : length (vsub a b)≤4*ρ := by
    change length (vsub a (D.prepared.center (D.cycle.owner start)))≤ρ at ha
    change length (vsub w (D.prepared.center (D.cycle.owner last)))≤ρ at hwj'
    linarith
  have hframe := (D.cyclicMap start).frame_length D.liftedTurn a b
  have haFrame : (D.cyclicMap start).frame D.liftedTurn a=boundaryPoint 0 := by
    have h := D.cyclic_anchor start 0
    simpa only [D.cyclicIndex_zero,D.cyclicTurn_zero,a] using h
  have hbFrame : (D.cyclicMap start).frame D.liftedTurn b=
      boundaryPoint (D.cyclicTurn start n) := D.cyclic_anchor start n
  rw [haFrame,hbFrame] at hframe
  exact hframe.le.trans hab

theorem no_middle_boundary_pair (hρ : ρ<radiusMajorant)
    (start : Fin D.boundaryCount) (n : ℕ)
    (hn : 0<n) (hnB : n≤D.boundaryCount) (hn7 : n≤7)
    (hrest7 : D.boundaryCount-n≤7) :
    ¬VoronoiAdjacent D.prepared.center (D.cycle.owner start)
      (D.cycle.owner (D.cyclicIndex start (n-1))) := by
  intro hedge
  let δ := D.cyclicTurn start n
  have hb := D.cyclicTurn_bounds hρ start n hnB
  have hfirst : δ≤7*responsibilityCap := by
    exact hb.2.2.1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn7)
      responsibilityCap_pos.le)
  have hlast : 1-δ≤7*responsibilityCap := by
    exact hb.2.2.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hrest7)
      responsibilityCap_pos.le)
  have hbranch : δ<1-fourRodCap := by linarith [short_cap_budget.1]
  have hbranch' : 1-δ<1-fourRodCap := by linarith [short_cap_budget.1]
  have hc0 : 0≤fourRodCap := by norm_num [fourRodCap,fourRodCapRat]
  have hc2 : fourRodCap≤1/2 := by norm_num [fourRodCap,fourRodCapRat]
  have hmargin : (4 : ℝ)*radiusMajorant<2*Real.sin (Real.pi*fourRodCap) := by
    linarith [two_radiusMajorant_lt_sin_fourRodCap]
  have hrod := D.pair_four_rods start n hn hedge
  have hshort := shortArc_of_rod_length 4 radiusMajorant fourRodCap ρ 0 δ
    hc0 hc2 hρ.le (by simpa using hb.1) (by simpa using hb.2.1)
    (by simpa using hbranch) (by simpa only [sub_zero,Nat.cast_ofNat] using hrod) hmargin
  have hrod' : length (vsub (boundaryPoint δ) (boundaryPoint 1))≤4*ρ := by
    rw [show (1 : ℝ)=0+1 by ring,boundaryPoint_period_one,length_vsub_swap]
    exact hrod
  have hshort' := shortArc_of_rod_length 4 radiusMajorant fourRodCap ρ δ 1
    hc0 hc2 hρ.le (by linarith [hb.2.1]) (by linarith [hb.1])
    hbranch' hrod' hmargin
  have hc := short_cap_budget.2.1
  simp only [sub_zero] at hshort
  linarith

def forwardDistance (i j : Fin D.boundaryCount) : ℕ :=
  (j.val+D.boundaryCount-i.val)%D.boundaryCount

theorem forwardDistance_lt (i j : Fin D.boundaryCount) :
    D.forwardDistance i j<D.boundaryCount := Nat.mod_lt _ D.cycle.count_pos

theorem forwardDistance_eq (i j : Fin D.boundaryCount) :
    D.forwardDistance i j =
      if i.val≤j.val then j.val-i.val else j.val+D.boundaryCount-i.val := by
  have hi := i.isLt
  have hj := j.isLt
  unfold forwardDistance
  split_ifs with h
  · rw [show j.val+D.boundaryCount-i.val = (j.val-i.val)+D.boundaryCount by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

theorem cyclicIndex_forwardDistance (i j : Fin D.boundaryCount) :
    D.cyclicIndex i (D.forwardDistance i j)=j := by
  apply Fin.ext
  change (i.val+D.forwardDistance i j)%D.boundaryCount=j.val
  rw [D.forwardDistance_eq]
  split_ifs with h
  · rw [show i.val+(j.val-i.val)=j.val by omega,Nat.mod_eq_of_lt j.isLt]
  · rw [show i.val+(j.val+D.boundaryCount-i.val)=j.val+D.boundaryCount by
      have := i.isLt; omega,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]

theorem forwardDistance_pos {i j : Fin D.boundaryCount} (hij : i≠j) :
    0<D.forwardDistance i j := by
  have h := D.cyclicIndex_forwardDistance i j
  by_contra hn
  have hz : D.forwardDistance i j=0 := by omega
  rw [hz,D.cyclicIndex_zero] at h
  exact hij h

theorem forwardDistance_reverse {i j : Fin D.boundaryCount} (hij : i≠j) :
    D.forwardDistance i j+D.forwardDistance j i=D.boundaryCount := by
  have hi := i.isLt
  have hj := j.isLt
  have hv : i.val≠j.val := fun he => hij (Fin.ext he)
  rw [D.forwardDistance_eq,D.forwardDistance_eq]
  split_ifs <;> omega

theorem boundary_pair_span_ten (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=10)
    {i j : Fin D.boundaryCount}
    (hedge : VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner j)) :
    D.forwardDistance i j=1 ∨ D.forwardDistance i j=9 := by
  have hij : i≠j := fun he => hedge.1 (congrArg D.cycle.owner he)
  have hd0 := D.forwardDistance_pos hij
  have hdB := D.forwardDistance_lt i j
  by_contra hn
  push Not at hn
  by_cases hd : D.forwardDistance i j≤6
  · apply D.no_middle_boundary_pair hρ i (D.forwardDistance i j+1)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel,D.cyclicIndex_forwardDistance] using hedge
  · have hr := D.forwardDistance_reverse hij
    have hd' := D.forwardDistance_pos hij.symm
    apply D.no_middle_boundary_pair hρ j (D.forwardDistance j i+1)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel,D.cyclicIndex_forwardDistance] using
      (show VoronoiAdjacent D.prepared.center (D.cycle.owner j) (D.cycle.owner i) from
        ⟨hedge.1.symm,by obtain ⟨p,hp,hq⟩ := hedge.2; exact ⟨p,hq,hp⟩⟩)

theorem boundary_pair_span_eleven (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    {i j : Fin D.boundaryCount}
    (hedge : VoronoiAdjacent D.prepared.center (D.cycle.owner i) (D.cycle.owner j)) :
    D.forwardDistance i j=1 ∨ D.forwardDistance i j=2 ∨
      D.forwardDistance i j=9 ∨ D.forwardDistance i j=10 := by
  have hij : i≠j := fun he => hedge.1 (congrArg D.cycle.owner he)
  have hd0 := D.forwardDistance_pos hij
  have hdB := D.forwardDistance_lt i j
  by_contra hn
  push Not at hn
  by_cases hd : D.forwardDistance i j≤6
  · apply D.no_middle_boundary_pair hρ i (D.forwardDistance i j+1)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel,D.cyclicIndex_forwardDistance] using hedge
  · have hr := D.forwardDistance_reverse hij
    have hd' := D.forwardDistance_pos hij.symm
    apply D.no_middle_boundary_pair hρ j (D.forwardDistance j i+1)
      (by omega) (by omega) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel,D.cyclicIndex_forwardDistance] using
      (show VoronoiAdjacent D.prepared.center (D.cycle.owner j) (D.cycle.owner i) from
        ⟨hedge.1.symm,by obtain ⟨p,hp,hq⟩ := hedge.2; exact ⟨p,hq,hp⟩⟩)

end ActualBoundaryData
end
end DiskCovering.N14.Lower.Classification
