module

public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
public import DiskCovering.N16.Lower.Classification.Grid
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! N16 short-contact arcs and boundary-owner walks. Pure unit-circle tie
and sorted-cut geometry is provided by Geometry.UnitDiskVoronoi.Boundary. -/

namespace DiskCovering.N16.Lower.Classification
open Root (radius)
open Geometry.Circle (CircularCap)
open Geometry.Basic (BoundaryCircumcenter length sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (PrivateWitnesses VoronoiCell closest_cell_exists unitBoundaryCells)

open DiskCovering.N16.Root
set_option maxHeartbeats 0

noncomputable abbrev boundaryCellParamSet {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) : Set ℝ :=
  Geometry.UnitDiskVoronoi.boundaryCellParamSet (n := n) (centers := centers) (i := i)

noncomputable abbrev boundaryCellContactTurns {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) : Set ℝ :=
  Geometry.UnitDiskVoronoi.boundaryCellContactTurns (n := n) (centers := centers) (i := i)

noncomputable def boundaryCellLiftedTurns {n : ℕ} (centers : Fin n → Point)
    (i : Fin n) (anchor : ℝ) : Set ℝ :=
  Set.Icc (anchor-(boundaryArcTurns : ℝ)) (anchor+(boundaryArcTurns : ℝ)) ∩
    boundaryCellParamSet centers i

theorem exists_boundary_turn_param {p : Point} (hp : sqNorm p = 1) :
    ∃ u, u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u = p := by
  exact Geometry.UnitDiskVoronoi.exists_boundary_turn_param
     (p := p) (hp := hp)

theorem boundaryCellParamSet_isClosed {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) :
    IsClosed (boundaryCellParamSet centers i) := by
  exact Geometry.UnitDiskVoronoi.boundaryCellParamSet_isClosed
     (n := n) (centers := centers) (i := i)

theorem boundaryCellContactTurns_isClosed {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) :
    IsClosed (boundaryCellContactTurns centers i) := by
  exact Geometry.UnitDiskVoronoi.boundaryCellContactTurns_isClosed
     (n := n) (centers := centers) (i := i)

theorem boundaryCellContactTurns_isCompact {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) :
    IsCompact (boundaryCellContactTurns centers i) := by
  exact Geometry.UnitDiskVoronoi.boundaryCellContactTurns_isCompact
     (n := n) (centers := centers) (i := i)

theorem boundaryCellLiftedTurns_isCompact {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (anchor : ℝ) :
    IsCompact (boundaryCellLiftedTurns centers i anchor) := by
  unfold boundaryCellLiftedTurns
  apply IsCompact.of_isClosed_subset isCompact_Icc
  · exact isClosed_Icc.inter (boundaryCellParamSet_isClosed centers i)
  · intro u hu
    have hu' : u ∈ Set.Icc (anchor-(boundaryArcTurns : ℝ))
        (anchor+(boundaryArcTurns : ℝ)) ∧
        u ∈ boundaryCellParamSet centers i := by
      simpa only [Set.mem_inter_iff] using hu
    exact hu'.1

theorem boundaryCellLiftedTurns_is_interval {n : ℕ}
    (centers : Fin n → Point) (i : Fin n) (anchor : ℝ)
    (hnoReturn : ∀ a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (hanchor : VoronoiCell centers i (boundaryPoint anchor)) :
    ∃ lo hi, lo ≤ hi ∧ hi-lo < 1/2 ∧
      boundaryCellLiftedTurns centers i anchor = Set.Icc lo hi := by
  have hc0 : 0 ≤ (boundaryArcTurns : ℝ) := by norm_num [boundaryArcTurns]
  have hc2 : 2*(boundaryArcTurns : ℝ) < 1/2 := by
    norm_num [boundaryArcTurns]
  let S := boundaryCellLiftedTurns centers i anchor
  have hSne : S.Nonempty := by
    refine ⟨anchor, ?_⟩
    change anchor ∈
      Set.Icc (anchor-(boundaryArcTurns : ℝ))
        (anchor+(boundaryArcTurns : ℝ)) ∩ boundaryCellParamSet centers i
    constructor
    · constructor <;> linarith [hc0]
    · simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hanchor
  have hScompact : IsCompact S := boundaryCellLiftedTurns_isCompact centers i anchor
  have hId : ContinuousOn (fun x : ℝ => x) S := continuousOn_id
  obtain ⟨lo, hloMem, hloMin⟩ := hScompact.exists_isMinOn hSne hId
  obtain ⟨hi, hhiMem, hhiMax⟩ := hScompact.exists_isMaxOn hSne hId
  have hloMin' : ∀ x ∈ S, lo ≤ x := by
    simpa only [isMinOn_iff] using hloMin
  have hhiMax' : ∀ x ∈ S, x ≤ hi := by
    simpa only [isMaxOn_iff] using hhiMax
  have hloMem' : lo ∈ boundaryCellLiftedTurns centers i anchor := by
    simpa [S, boundaryCellLiftedTurns] using hloMem
  have hhiMem' : hi ∈ boundaryCellLiftedTurns centers i anchor := by
    simpa [S, boundaryCellLiftedTurns] using hhiMem
  have hloPair : lo ∈ Set.Icc (anchor-(boundaryArcTurns : ℝ))
      (anchor+(boundaryArcTurns : ℝ)) ∧
      lo ∈ boundaryCellParamSet centers i := by
    simpa only [boundaryCellLiftedTurns, Set.mem_inter_iff] using hloMem'
  have hhiPair : hi ∈ Set.Icc (anchor-(boundaryArcTurns : ℝ))
      (anchor+(boundaryArcTurns : ℝ)) ∧
      hi ∈ boundaryCellParamSet centers i := by
    simpa only [boundaryCellLiftedTurns, Set.mem_inter_iff] using hhiMem'
  have hloBand : anchor-(boundaryArcTurns : ℝ) ≤ lo ∧
      lo ≤ anchor+(boundaryArcTurns : ℝ) := hloPair.1
  have hhiBand : anchor-(boundaryArcTurns : ℝ) ≤ hi ∧
      hi ≤ anchor+(boundaryArcTurns : ℝ) := hhiPair.1
  have hloCell : VoronoiCell centers i (boundaryPoint lo) := by
    simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hloPair.2
  have hhiCell : VoronoiCell centers i (boundaryPoint hi) := by
    simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hhiPair.2
  have hlohi : lo ≤ hi := hloMin' hi hhiMem
  have hspan : hi-lo < 1/2 := by
    have hle : hi-lo ≤ 2*(boundaryArcTurns : ℝ) := by
      nlinarith [hloBand.1, hhiBand.2]
    exact hle.trans_lt hc2
  have hsubset : S ⊆ Set.Icc lo hi := by
    intro x hx
    exact ⟨hloMin' x hx, hhiMax' x hx⟩
  have hreverse : Set.Icc lo hi ⊆ S := by
    intro x hx
    have hcap := boundaryPoint_short_arc_cap hx.1 hx.2 (by linarith [hspan])
    have hxCell := hnoReturn (boundaryPoint lo) (boundaryPoint hi)
      (boundaryPoint_sqNorm lo) (boundaryPoint_sqNorm hi)
      hloCell hhiCell (boundaryPoint x) hcap
    have hxBand : x ∈ Set.Icc (anchor-(boundaryArcTurns : ℝ))
        (anchor+(boundaryArcTurns : ℝ)) := by
      constructor <;> linarith [hx.1, hx.2, hloBand.1, hhiBand.2]
    change x ∈ boundaryCellLiftedTurns centers i anchor
    exact (Set.mem_inter_iff x _ _).2 ⟨hxBand,
      by simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hxCell⟩
  exact ⟨lo, hi, hlohi, hspan, Set.Subset.antisymm hsubset hreverse⟩

theorem boundaryCellContactTurns_has_lifted_representative {n : ℕ}
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) (i : Fin n)
    (u0 u : ℝ) (hu0 : 0 ≤ u0 ∧ u0 ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (h0Cell : VoronoiCell centers i (boundaryPoint u0))
    (hCell : VoronoiCell centers i (boundaryPoint u)) :
    ∃ v, v ∈ boundaryCellLiftedTurns centers i u0 ∧
      (v = u ∨ v = u+1 ∨ v+1 = u) := by
  have hdiam := boundary_voronoi_cell_turn_diameter_lt hcover hr i u0 u hu0 hu h0Cell hCell
  let d : ℝ := |u0-u|
  have hd0 : 0 ≤ d := by positivity
  have hd1 : d ≤ 1 := by
    dsimp [d]
    rw [abs_le]
    constructor <;> linarith [hu0.1, hu0.2, hu.1, hu.2]
  have hcap : (boundaryArcTurns : ℝ) > 0 := by norm_num [boundaryArcTurns]
  have makeMem {v : ℝ} (habs : |v-u0| ≤ (boundaryArcTurns : ℝ))
      (hvCell : VoronoiCell centers i (boundaryPoint v)) :
      v ∈ boundaryCellLiftedTurns centers i u0 := by
    change v ∈ Set.Icc (u0-(boundaryArcTurns : ℝ))
      (u0+(boundaryArcTurns : ℝ)) ∩ boundaryCellParamSet centers i
    have hband := abs_le.mp habs
    exact (Set.mem_inter_iff v _ _).2
      ⟨by constructor <;> linarith [hband.1, hband.2],
        by simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hvCell⟩
  by_cases hnear : d ≤ 1-d
  · have hmin : min d (1-d) = d := min_eq_left hnear
    rw [hmin] at hdiam
    have hdCap : d ≤ (boundaryArcTurns : ℝ) := le_of_lt hdiam
    refine ⟨u, makeMem ?_ hCell, Or.inl rfl⟩
    simpa [d, abs_sub_comm] using hdCap
  · have hmin : min d (1-d) = 1-d := min_eq_right (le_of_not_ge hnear)
    rw [hmin] at hdiam
    have hwrap : 1-d < (boundaryArcTurns : ℝ) := hdiam
    have hdhalf : 1/2 < d := by linarith
    by_cases h0u : u0 ≤ u
    · have hdEq : d = u-u0 := by
        dsimp [d]
        rw [abs_of_nonpos (sub_nonpos.mpr h0u)]
        ring
      let v : ℝ := u-1
      have hdist : |v-u0| = 1-d := by
        have harg : v-u0 = -(1-d) := by dsimp [v]; rw [hdEq]; ring
        rw [harg, abs_neg, abs_of_nonneg (by linarith [hd1])]
      have hperiod : boundaryPoint v = boundaryPoint u := by
        dsimp [v]
        calc
          boundaryPoint (u-1) = boundaryPoint ((u-1)+1) :=
            (boundaryPoint_period_one (u-1)).symm
          _ = boundaryPoint u := by congr 1; ring
      refine ⟨v, makeMem (by rw [hdist]; exact le_of_lt hwrap) ?_, Or.inr (Or.inr ?_)⟩
      · rw [hperiod]
        exact hCell
      · dsimp [v]
        ring
    · have huBelow : u < u0 := lt_of_not_ge h0u
      have hdEq : d = u0-u := by
        dsimp [d]
        rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt huBelow))]
      let v : ℝ := u+1
      have hdist : |v-u0| = 1-d := by
        have harg : v-u0 = 1-d := by dsimp [v]; rw [hdEq]; ring
        rw [harg, abs_of_nonneg (by linarith [hd1])]
      have hperiod : boundaryPoint v = boundaryPoint u := by
        dsimp [v]
        exact boundaryPoint_period_one u
      refine ⟨v, makeMem (by rw [hdist]; exact le_of_lt hwrap) ?_, Or.inr (Or.inl ?_)⟩
      · rw [hperiod]
        exact hCell
      · dsimp [v]

/- A short lifted interval can be moved into the canonical turn range without
changing the circle points. The four cases distinguish an interval crossing
turn 0 or turn 1 from one translated wholly across either endpoint. -/
private theorem canonical_turn_distance_of_short_lift {a b : ℝ}
    (hab : a ≤ b) (hspan : b-a < 1/2)
    (ha : -(1/10 : ℝ) ≤ a) (hb : b ≤ 11/10) :
    ∃ u v, (0 ≤ u ∧ u ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) ∧
      boundaryPoint u = boundaryPoint a ∧
      boundaryPoint v = boundaryPoint b ∧
      min |u-v| (1-|u-v|) = b-a := by
  have hs : 0 ≤ b-a := sub_nonneg.mpr hab
  by_cases haNeg : a < 0
  · by_cases hbNonpos : b ≤ 0
    · let u := a+1
      let v := b+1
      have hu : 0 ≤ u ∧ u ≤ 1 := by
        constructor <;> dsimp [u] <;> linarith [ha, haNeg]
      have hv : 0 ≤ v ∧ v ≤ 1 := by
        constructor <;> dsimp [v] <;> linarith [ha, hab, hbNonpos]
      have hdist : |u-v| = b-a := by
        have harg : u-v = a-b := by dsimp [u,v]; ring
        rw [harg, abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      refine ⟨u,v,hu,hv,?_,?_,?_⟩
      · dsimp [u]
        exact boundaryPoint_period_one a
      · dsimp [v]
        exact boundaryPoint_period_one b
      · rw [hdist]
        exact min_eq_left (by linarith [hspan])
    · have hbPos : 0 < b := lt_of_not_ge hbNonpos
      let u := a+1
      let v := b
      have hbHalf : b < 1/2 := by linarith [hspan, haNeg]
      have hu : 0 ≤ u ∧ u ≤ 1 := by
        constructor <;> dsimp [u] <;> linarith [ha, haNeg]
      have hv : 0 ≤ v ∧ v ≤ 1 := by
        constructor
        · dsimp [v]
          exact hbPos.le
        · dsimp [v]
          linarith [hbHalf]
      have hdist : |u-v| = 1-(b-a) := by
        have harg : u-v = 1-(b-a) := by dsimp [u,v]; ring
        rw [harg, abs_of_nonneg (by linarith [hspan])]
      refine ⟨u,v,hu,hv,?_,rfl,?_⟩
      · dsimp [u]
        exact boundaryPoint_period_one a
      · calc
          min |u-v| (1-|u-v|) =
              min (1-(b-a)) (1-(1-(b-a))) := by rw [hdist]
          _ = b-a := by
            rw [show 1-(1-(b-a))=b-a by ring]
            exact min_eq_right (by linarith [hspan])
  · have haNonneg : 0 ≤ a := le_of_not_gt haNeg
    by_cases hbLe : b ≤ 1
    · let u := a
      let v := b
      have hu : 0 ≤ u ∧ u ≤ 1 := ⟨haNonneg,by dsimp [u]; linarith⟩
      have hv : 0 ≤ v ∧ v ≤ 1 := by
        constructor <;> dsimp [v] <;> linarith [hab]
      have hdist : |u-v| = b-a := by
        have harg : u-v = a-b := by dsimp [u,v]
        rw [harg, abs_of_nonpos (sub_nonpos.mpr hab)]
        ring
      refine ⟨u,v,hu,hv,rfl,rfl,?_⟩
      rw [hdist]
      exact min_eq_left (by linarith [hspan])
    · have hbGt : 1 < b := lt_of_not_ge hbLe
      by_cases haGt : 1 < a
      · let u := a-1
        let v := b-1
        have hu : 0 ≤ u ∧ u ≤ 1 := by
          constructor <;> dsimp [u] <;> linarith [hab, hb]
        have hv : 0 ≤ v ∧ v ≤ 1 := by
          constructor <;> dsimp [v] <;> linarith [hb]
        have hdist : |u-v| = b-a := by
          have harg : u-v = a-b := by dsimp [u,v]; ring
          rw [harg, abs_of_nonpos (sub_nonpos.mpr hab)]
          ring
        refine ⟨u,v,hu,hv,?_,?_,?_⟩
        · dsimp [u]
          calc
            boundaryPoint (a-1) = boundaryPoint ((a-1)+1) :=
              (boundaryPoint_period_one (a-1)).symm
            _ = boundaryPoint a := by congr 1; ring
        · dsimp [v]
          calc
            boundaryPoint (b-1) = boundaryPoint ((b-1)+1) :=
              (boundaryPoint_period_one (b-1)).symm
            _ = boundaryPoint b := by congr 1; ring
        · rw [hdist]
          exact min_eq_left (by linarith [hspan])
      · have haLe : a ≤ 1 := le_of_not_gt haGt
        let u := a
        let v := b-1
        have hu : 0 ≤ u ∧ u ≤ 1 := ⟨haNonneg,haLe⟩
        have hv : 0 ≤ v ∧ v ≤ 1 := by
          constructor <;> dsimp [v] <;> linarith [hb]
        have hdist : |u-v| = 1-(b-a) := by
          have harg : u-v = 1-(b-a) := by dsimp [u,v]; ring
          rw [harg, abs_of_nonneg (by linarith [hspan])]
        refine ⟨u,v,hu,hv,rfl,?_,?_⟩
        · dsimp [v]
          calc
            boundaryPoint (b-1) = boundaryPoint ((b-1)+1) :=
              (boundaryPoint_period_one (b-1)).symm
            _ = boundaryPoint b := by congr 1; ring
        · calc
            min |u-v| (1-|u-v|) =
                min (1-(b-a)) (1-(1-(b-a))) := by rw [hdist]
            _ = b-a := by
              rw [show 1-(1-(b-a))=b-a by ring]
              exact min_eq_right (by linarith [hspan])

theorem boundaryCellContactTurns_is_single_cyclic_arc {n : ℕ}
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius) (i : Fin n)
    (hnoReturn : ∀ a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    (anchor : ℝ) (hanchorBounds : 0 ≤ anchor ∧ anchor ≤ 1)
    (hanchor : VoronoiCell centers i (boundaryPoint anchor)) :
    ∃ lo hi, lo ≤ hi ∧
      (-(1/10 : ℝ) ≤ lo ∧ hi ≤ 11/10) ∧
      hi-lo < (boundaryArcTurns : ℝ) ∧
      ∀ u, (0 ≤ u ∧ u ≤ 1) →
        (VoronoiCell centers i (boundaryPoint u) ↔
          ∃ v ∈ Set.Icc lo hi, v = u ∨ v = u+1 ∨ v+1 = u) := by
  obtain ⟨lo, hi, hlohi, hspan, hlifted⟩ :=
    boundaryCellLiftedTurns_is_interval centers i anchor hnoReturn hanchor
  have hloMem : lo ∈ boundaryCellLiftedTurns centers i anchor := by
    rw [hlifted]
    exact ⟨le_rfl,hlohi⟩
  have hhiMem : hi ∈ boundaryCellLiftedTurns centers i anchor := by
    rw [hlifted]
    exact ⟨hlohi,le_rfl⟩
  have hloParts : lo ∈ Set.Icc (anchor-(boundaryArcTurns : ℝ))
      (anchor+(boundaryArcTurns : ℝ)) ∧
      lo ∈ boundaryCellParamSet centers i := by
    simpa only [boundaryCellLiftedTurns, Set.mem_inter_iff] using hloMem
  have hhiParts : hi ∈ Set.Icc (anchor-(boundaryArcTurns : ℝ))
      (anchor+(boundaryArcTurns : ℝ)) ∧
      hi ∈ boundaryCellParamSet centers i := by
    simpa only [boundaryCellLiftedTurns, Set.mem_inter_iff] using hhiMem
  have hloLower : -(1/10 : ℝ) ≤ lo := by
    have hcap : (boundaryArcTurns : ℝ) ≤ 1/10 := by
      norm_num [boundaryArcTurns]
    have hband := hloParts.1.1
    nlinarith [hanchorBounds.1,hcap]
  have hhiUpper : hi ≤ 11/10 := by
    have hcap : (boundaryArcTurns : ℝ) ≤ 1/10 := by
      norm_num [boundaryArcTurns]
    have hband := hhiParts.1.2
    nlinarith [hanchorBounds.2,hcap]
  have hcellLo : VoronoiCell centers i (boundaryPoint lo) := by
    simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hloParts.2
  have hcellHi : VoronoiCell centers i (boundaryPoint hi) := by
    simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hhiParts.2
  obtain ⟨u,v,hu,hv,hpointU,hpointV,hdistance⟩ :=
    canonical_turn_distance_of_short_lift hlohi hspan hloLower hhiUpper
  have hcellU : VoronoiCell centers i (boundaryPoint u) := by
    rw [hpointU]
    exact hcellLo
  have hcellV : VoronoiCell centers i (boundaryPoint v) := by
    rw [hpointV]
    exact hcellHi
  have hdiam := boundary_voronoi_cell_turn_diameter_lt hcover hr i u v hu hv
    hcellU hcellV
  rw [hdistance] at hdiam
  refine ⟨lo, hi, hlohi, ⟨hloLower,hhiUpper⟩, hdiam, ?_⟩
  intro u hu
  constructor
  · intro huCell
    obtain ⟨v, hvLifted, hshift⟩ :=
      boundaryCellContactTurns_has_lifted_representative centers hcover hr i
        anchor u hanchorBounds hu hanchor huCell
    have hvIcc : v ∈ Set.Icc lo hi := by
      rw [← hlifted]
      exact hvLifted
    exact ⟨v, hvIcc, hshift⟩
  · rintro ⟨v, hvIcc, hshift⟩
    have hvLifted : v ∈ boundaryCellLiftedTurns centers i anchor := by
      rw [hlifted]
      exact hvIcc
    have hvParts : v ∈ Set.Icc (anchor-(boundaryArcTurns : ℝ))
        (anchor+(boundaryArcTurns : ℝ)) ∧
        v ∈ boundaryCellParamSet centers i := by
      simpa only [boundaryCellLiftedTurns, Set.mem_inter_iff] using hvLifted
    have hvCell : VoronoiCell centers i (boundaryPoint v) := by
      simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hvParts.2
    have hpoint : boundaryPoint v = boundaryPoint u := by
      rcases hshift with h | h | h
      · subst v
        rfl
      · rw [h]
        exact boundaryPoint_period_one u
      · rw [← h]
        exact (boundaryPoint_period_one v).symm
    rw [hpoint] at hvCell
    exact hvCell

theorem every_boundary_cell_has_cyclic_contact_arc {n : ℕ}
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius)
    (hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell centers i a → VoronoiCell centers i b →
      ∀ x, CircularCap a b x → VoronoiCell centers i x)
    {i : Fin n} (hi : i ∈ unitBoundaryCells centers) :
    ∃ lo hi, lo ≤ hi ∧
      (-(1/10 : ℝ) ≤ lo ∧ hi ≤ 11/10) ∧
      hi-lo < (boundaryArcTurns : ℝ) ∧
      ∀ u, (0 ≤ u ∧ u ≤ 1) →
        (VoronoiCell centers i (boundaryPoint u) ↔
          ∃ v ∈ Set.Icc lo hi, v = u ∨ v = u+1 ∨ v+1 = u) := by
  classical
  simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  obtain ⟨p, hp, hcell⟩ := hi
  obtain ⟨anchor, hanchorBounds, hpoint⟩ := exists_boundary_turn_param hp
  have hanchor : VoronoiCell centers i (boundaryPoint anchor) := by
    rw [hpoint]
    exact hcell
  exact boundaryCellContactTurns_is_single_cyclic_arc centers hcover hr i
    (hnoReturn i) anchor hanchorBounds hanchor

theorem boundaryCells_cover_circle {n : ℕ} [NeZero n]
    (centers : Fin n → Point) :
    ∀ u, u ∈ Set.Icc (0 : ℝ) 1 →
      ∃ i ∈ unitBoundaryCells centers,
        VoronoiCell centers i (boundaryPoint u) := by
  classical
  intro u hu
  have hunit : inUnitDisk (boundaryPoint u) := by
    apply (unitDisk_iff _).2
    rw [boundaryPoint_sqNorm]
  obtain ⟨i, hi⟩ := closest_cell_exists centers (boundaryPoint u) hunit
  have hiBoundary : i ∈ unitBoundaryCells centers := by
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨boundaryPoint u, boundaryPoint_sqNorm u, hi⟩
  exact ⟨i, hiBoundary, hi⟩

theorem small_cover_reduces_to_cyclic_arc_cover
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧
      (∀ i, inUnitDisk (d i)) ∧ Function.Injective d ∧
      11 ≤ (unitBoundaryCells d).card ∧
      (unitBoundaryCells d).card ≤ 15 ∧
      (∀ u, u ∈ Set.Icc (0 : ℝ) 1 →
        ∃ i ∈ unitBoundaryCells d, VoronoiCell d i (boundaryPoint u)) ∧
      (∀ i ∈ unitBoundaryCells d,
        ∃ lo hi, lo ≤ hi ∧
          (-(1/10 : ℝ) ≤ lo ∧ hi ≤ 11/10) ∧
          hi-lo < (boundaryArcTurns : ℝ) ∧
          ∀ u, (0 ≤ u ∧ u ≤ 1) →
            (VoronoiCell d i (boundaryPoint u) ↔
              ∃ v ∈ Set.Icc lo hi, v = u ∨ v = u+1 ∨ v+1 = u)) := by
  obtain ⟨m, hm, hmn, d, hd, hprivate, hunit, hinj,
      hBLower, hBUpper, hnoReturn⟩ :=
    small_cover_reduces_with_11_to_15_boundary_cells hcover hradius
  have hnz : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hcircle := @boundaryCells_cover_circle m hnz d
  have harcs : ∀ i ∈ unitBoundaryCells d,
      ∃ lo hi, lo ≤ hi ∧
        (-(1/10 : ℝ) ≤ lo ∧ hi ≤ 11/10) ∧
        hi-lo < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0 ≤ u ∧ u ≤ 1) →
          (VoronoiCell d i (boundaryPoint u) ↔
            ∃ v ∈ Set.Icc lo hi, v = u ∨ v = u+1 ∨ v+1 = u) := by
    intro i hi
    exact every_boundary_cell_has_cyclic_contact_arc d hd hradius hnoReturn
      (i := i) hi
  exact ⟨m, hm, hmn, d, hd, hprivate, hunit, hinj,
    hBLower, hBUpper, hcircle, harcs⟩

/-- The overlap graph of boundary-touching Voronoi cells is connected:
every nontrivial split of the touching cells has a boundary contact shared
across the split. This retains ties at multi-cell contacts. -/
theorem boundary_contact_overlap_connected {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (S : Finset (Fin n))
    (hsub : S ⊆ unitBoundaryCells centers)
    (hS : S.Nonempty)
    (hother : (unitBoundaryCells centers \ S).Nonempty) :
    ∃ i ∈ S, ∃ j ∈ unitBoundaryCells centers \ S,
      ∃ u ∈ Set.Icc (0 : ℝ) 1,
        VoronoiCell centers i (boundaryPoint u) ∧
        VoronoiCell centers j (boundaryPoint u) := by
  classical
  let A : Set ℝ := Set.Icc (0 : ℝ) 1 ∩
    ⋃ i ∈ S, boundaryCellParamSet centers i
  let D : Set ℝ := Set.Icc (0 : ℝ) 1 ∩
    ⋃ i ∈ unitBoundaryCells centers \ S, boundaryCellParamSet centers i
  have hAclosed : IsClosed A := by
    dsimp [A]
    exact isClosed_Icc.inter (isClosed_biUnion_finset fun i hi =>
      boundaryCellParamSet_isClosed centers i)
  have hDclosed : IsClosed D := by
    dsimp [D]
    exact isClosed_Icc.inter (isClosed_biUnion_finset fun i hi =>
      boundaryCellParamSet_isClosed centers i)
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ A ∪ D := by
    intro u hu
    obtain ⟨i, hi, hcell⟩ := boundaryCells_cover_circle centers u hu
    by_cases his : i ∈ S
    · left
      change u ∈ Set.Icc (0 : ℝ) 1 ∩
        (⋃ i ∈ S, boundaryCellParamSet centers i)
      refine ⟨hu, ?_⟩
      simp only [Set.mem_iUnion]
      exact ⟨i, his, by simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hcell⟩
    · right
      change u ∈ Set.Icc (0 : ℝ) 1 ∩
        (⋃ i ∈ unitBoundaryCells centers \ S,
          boundaryCellParamSet centers i)
      refine ⟨hu, ?_⟩
      simp only [Set.mem_iUnion]
      exact ⟨i, Finset.mem_sdiff.mpr ⟨hi, his⟩,
        by simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hcell⟩
  have hAne : (Set.Icc (0 : ℝ) 1 ∩ A).Nonempty := by
    obtain ⟨i, his⟩ := hS
    have hiB := hsub his
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ,
      true_and] at hiB
    obtain ⟨p, hp, hcell⟩ := hiB
    obtain ⟨u, hu, hpoint⟩ := exists_boundary_turn_param hp
    refine ⟨u, hu, ?_⟩
    change u ∈ Set.Icc (0 : ℝ) 1 ∩ ⋃ i ∈ S,
      boundaryCellParamSet centers i
    refine ⟨hu, ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨i, his, by simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet, hpoint] using hcell⟩
  have hDne : (Set.Icc (0 : ℝ) 1 ∩ D).Nonempty := by
    obtain ⟨i, his⟩ := hother
    have hiB := (Finset.mem_sdiff.mp his).1
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ,
      true_and] at hiB
    obtain ⟨p, hp, hcell⟩ := hiB
    obtain ⟨u, hu, hpoint⟩ := exists_boundary_turn_param hp
    refine ⟨u, hu, ?_⟩
    change u ∈ Set.Icc (0 : ℝ) 1 ∩
      ⋃ i ∈ unitBoundaryCells centers \ S, boundaryCellParamSet centers i
    refine ⟨hu, ?_⟩
    simp only [Set.mem_iUnion]
    exact ⟨i, his, by simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet, hpoint] using hcell⟩
  obtain ⟨u, hu, huAD⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) A D hAclosed hDclosed
      hcover hAne hDne
  rcases huAD with ⟨huA, huD⟩
  change u ∈ Set.Icc (0 : ℝ) 1 ∩ ⋃ i ∈ S,
    boundaryCellParamSet centers i at huA
  change u ∈ Set.Icc (0 : ℝ) 1 ∩
    ⋃ i ∈ unitBoundaryCells centers \ S, boundaryCellParamSet centers i at huD
  rcases huA with ⟨hu, hiUnion⟩
  rcases huD with ⟨_, hjUnion⟩
  simp only [Set.mem_iUnion] at hiUnion hjUnion
  obtain ⟨i, his, hiCell⟩ := hiUnion
  obtain ⟨j, hjs, hjCell⟩ := hjUnion
  refine ⟨i, his, j, hjs, u, hu, ?_, ?_⟩
  · simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hiCell
  · simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hjCell

/-- Two distinct centers can share at most two points of the unit boundary.
The conclusion counts geometric points, so it includes all ties in a
multi-cell contact without choosing a pairwise tie-breaking order. -/
theorem boundary_contact_pair_at_most_two {n : ℕ}
    (centers : Fin n → Point) {i j : Fin n}
    (hcenters : centers i ≠ centers j)
    {p q r : Point}
    (hp : sqNorm p = 1) (hq : sqNorm q = 1) (hr : sqNorm r = 1)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p)
    (hqi : VoronoiCell centers i q) (hqj : VoronoiCell centers j q)
    (hri : VoronoiCell centers i r) (hrj : VoronoiCell centers j r) : False := by
  exact Geometry.UnitDiskVoronoi.boundary_contact_pair_at_most_two
     (n := n) (centers := centers) (i := i) (j := j) (hcenters := hcenters) (p := p) (q := q)
     (r := r) (hp := hp) (hq := hq) (hr := hr) (hpq := hpq) (hpr := hpr) (hqr := hqr)
     (hpi := hpi) (hpj := hpj) (hqi := hqi) (hqj := hqj) (hri := hri) (hrj := hrj)

noncomputable abbrev boundaryPairTiePoints {n : ℕ} (centers : Fin n → Point)
    (i j : Fin n) : Set Point :=
  Geometry.UnitDiskVoronoi.boundaryPairTiePoints (n := n) (centers := centers) (i := i) (j := j)

noncomputable abbrev boundaryTiePoints {n : ℕ} (centers : Fin n → Point) : Set Point :=
  Geometry.UnitDiskVoronoi.boundaryTiePoints (n := n) (centers := centers)

/-- With distinct centers, the set of all pairwise boundary ties is finite;
its points include all multi-cell ties. -/
theorem boundaryTiePoints_finite {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    (boundaryTiePoints centers).Finite := by
  exact Geometry.UnitDiskVoronoi.boundaryTiePoints_finite
     (n := n) (centers := centers) (hcenters := hcenters)

/-- Each fixed pair of distinct centers contributes at most two geometric
boundary tie points. -/
theorem boundaryPairTiePoints_ncard_le_two {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers)
    (i j : Fin n) :
    (boundaryPairTiePoints centers i j).ncard ≤ 2 := by
  exact Geometry.UnitDiskVoronoi.boundaryPairTiePoints_ncard_le_two
     (n := n) (centers := centers) (hcenters := hcenters) (i := i) (j := j)

/-- For an injective set of `n` centers, at most `2 n²` boundary-turn
geometric tie events occur before identifying duplicate pair descriptions. -/
theorem boundaryTiePoints_ncard_le_two_mul_sq {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    (boundaryTiePoints centers).ncard ≤ 2*n^2 := by
  exact Geometry.UnitDiskVoronoi.boundaryTiePoints_ncard_le_two_mul_sq
     (n := n) (centers := centers) (hcenters := hcenters)

/-- Away from the finite pairwise-tie set, a boundary point belongs to a
unique Voronoi cell. -/
theorem boundary_cell_unique_off_ties {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {p : Point} (hp : sqNorm p=1)
    (hnot : p ∉ boundaryTiePoints centers) :
    ∃! i, VoronoiCell centers i p := by
  exact Geometry.UnitDiskVoronoi.boundary_cell_unique_off_ties
     (n := n) (centers := centers) (p := p) (hp := hp) (hnot := hnot)

/-- On any lifted boundary-turn interval containing no pairwise contact, its
unique Voronoi owner is constant, including intervals that cross turn 0/1. -/
theorem boundary_owner_constant_on_tie_free_interval {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {a b : ℝ} (hab : a ≤ b)
    (i : Fin n)
    (hnot : ∀ u, u ∈ Set.Icc a b →
      boundaryPoint u ∉ boundaryTiePoints centers)
    (hstart : VoronoiCell centers i (boundaryPoint a)) :
    ∀ u, u ∈ Set.Icc a b → VoronoiCell centers i (boundaryPoint u) := by
  exact Geometry.UnitDiskVoronoi.boundary_owner_constant_on_tie_free_interval
     (n := n) (centers := centers) (a := a) (b := b) (hab := hab) (i := i)
     (hnot := hnot) (hstart := hstart)

/-- A strict smaller 16-cover therefore has a normalized boundary model with
finitely many contact events and a unique owning cell away from those events. -/
theorem small_cover_reduces_to_finite_boundary_partition
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧
      (∀ i, inUnitDisk (d i)) ∧ Function.Injective d ∧
      11 ≤ (unitBoundaryCells d).card ∧
      (unitBoundaryCells d).card ≤ 15 ∧
      (∀ u, u ∈ Set.Icc (0 : ℝ) 1 →
        ∃ i ∈ unitBoundaryCells d, VoronoiCell d i (boundaryPoint u)) ∧
      (∀ i ∈ unitBoundaryCells d,
        ∃ lo hi, lo ≤ hi ∧ hi-lo < (boundaryArcTurns : ℝ) ∧
          ∀ u, (0 ≤ u ∧ u ≤ 1) →
            (VoronoiCell d i (boundaryPoint u) ↔
              ∃ v ∈ Set.Icc lo hi, v = u ∨ v = u+1 ∨ v+1 = u)) ∧
      (boundaryTiePoints d).Finite ∧
      (∀ p, sqNorm p=1 → p ∉ boundaryTiePoints d →
        ∃! i, VoronoiCell d i p) := by
  obtain ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    hcircle,harcs⟩ := small_cover_reduces_to_cyclic_arc_cover hcover hradius
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have harcsWithoutBand : ∀ i∈unitBoundaryCells d,
      ∃ lo hi, lo ≤ hi ∧ hi-lo < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0 ≤ u ∧ u ≤ 1) →
          (VoronoiCell d i (boundaryPoint u) ↔
            ∃ v∈Set.Icc lo hi, v=u ∨ v=u+1 ∨ v+1=u) := by
    intro i hi
    obtain ⟨lo,hi,hlohi,_hband,hspan,hchar⟩ := harcs i hi
    exact ⟨lo,hi,hlohi,hspan,hchar⟩
  have hfinite := boundaryTiePoints_finite d hinj
  have hunique : ∀ p, sqNorm p=1 → p ∉ boundaryTiePoints d →
      ∃! i, VoronoiCell d i p := by
    intro p hp hnot
    exact boundary_cell_unique_off_ties d hp hnot
  exact ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    hcircle,harcsWithoutBand,hfinite,hunique⟩

/-- On turns in `[0,1]`, the parametrization of the unit circle is one-to-one
except for the identified endpoints 0 and 1. -/
theorem boundaryPoint_eq_turn_period {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (heq : boundaryPoint u = boundaryPoint v) :
    u=v ∨ (u=0 ∧ v=1) ∨ (u=1 ∧ v=0) := by
  exact Geometry.UnitDiskVoronoi.boundaryPoint_eq_turn_period
     (u := u) (v := v) (hu := hu) (hv := hv) (heq := heq)

/-- The 4,000-point mesh has no duplicated circle points; it omits turn 1. -/
theorem boundaryGridPoint_injective : Function.Injective boundaryGridPoint := by
  intro k l h
  have hk := boundaryGridTurn_mem_unit_interval k
  have hl := boundaryGridTurn_mem_unit_interval l
  have hturn :
      boundaryPoint ((k.val : ℝ)/boundaryGridSize) =
        boundaryPoint ((l.val : ℝ)/boundaryGridSize) := by
    simpa [boundaryGridPoint] using h
  rcases boundaryPoint_eq_turn_period hk hl hturn with heq | hends | hends
  · apply Fin.ext
    have hval : (k.val : ℝ) = l.val := by
      have h' : (k.val : ℝ)/4000 = (l.val : ℝ)/4000 := by
        simpa [boundaryGridSize] using heq
      have hmul := congrArg (fun x : ℝ => x*4000) h'
      field_simp at hmul
      linarith
    exact_mod_cast hval
  · rcases hends with ⟨hk0,hl1⟩
    have hlBelow : (l.val : ℝ)/boundaryGridSize < 1 := by
      apply (div_lt_one (by norm_num [boundaryGridSize] :
        (0 : ℝ) < boundaryGridSize)).2
      exact_mod_cast l.isLt
    have : (l.val : ℝ)/boundaryGridSize = 1 := by simp [hl1]
    linarith
  · rcases hends with ⟨hk1,hl0⟩
    have hkBelow : (k.val : ℝ)/boundaryGridSize < 1 := by
      apply (div_lt_one (by norm_num [boundaryGridSize] :
        (0 : ℝ) < boundaryGridSize)).2
      exact_mod_cast k.isLt
    have : (k.val : ℝ)/boundaryGridSize = 1 := by simp [hk1]
    linarith

theorem boundaryPoint_eq_of_turn_shift {u v : ℝ}
    (h : v=u ∨ v=u+1 ∨ v+1=u) :
    boundaryPoint v = boundaryPoint u := by
  rcases h with h | h | h
  · rw [h]
  · rw [h]
    exact boundaryPoint_period_one u
  · rw [← h]
    exact (boundaryPoint_period_one v).symm

private theorem boundaryTurn_shift_right {u v δ : ℝ}
    (h : v=u ∨ v=u+1 ∨ v+1=u) :
    v+δ=u+δ ∨ v+δ=(u+δ)+1 ∨ (v+δ)+1=u+δ := by
  rcases h with h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h]; ring))
  · exact Or.inr (Or.inr (by rw [← h]; ring))

private theorem boundaryTurn_shift_left {u v δ : ℝ}
    (h : v=u ∨ v=u+1 ∨ v+1=u) :
    v-δ=u-δ ∨ v-δ=(u-δ)+1 ∨ (v-δ)+1=u-δ := by
  rcases h with h | h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (Or.inl (by rw [h]; ring))
  · exact Or.inr (Or.inr (by rw [← h]; ring))

theorem boundaryPoint_ne_of_turns_lt {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (huv : u < v) (hnot : ¬(u=0 ∧ v=1)) :
    boundaryPoint u ≠ boundaryPoint v := by
  intro heq
  rcases boundaryPoint_eq_turn_period hu hv heq with h | h | h
  · exact (ne_of_lt huv) h
  · exact hnot h
  · rcases h with ⟨hu1,hv0⟩
    have : (1 : ℝ) < 0 := by rw [← hu1, ← hv0]; exact huv
    norm_num at this

/-- If two distinct boundary cells meet, the common contact is an endpoint of
at least one of their cyclic contact arcs. Otherwise their arc interiors share
three distinct circle points, contradicting the exact two-point line-circle
bound. -/
theorem boundary_pair_contact_is_arc_endpoint {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers)
    (lo hi : Fin n → ℝ)
    (harc : ∀ i, i ∈ unitBoundaryCells centers →
      lo i ≤ hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0 ≤ u ∧ u ≤ 1) →
          (VoronoiCell centers i (boundaryPoint u) ↔
            ∃ v ∈ Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u))
    {i j : Fin n} (hij : i ≠ j)
    (hib : i ∈ unitBoundaryCells centers) (hjb : j ∈ unitBoundaryCells centers)
    {p : Point} (hp : sqNorm p=1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p) :
    p=boundaryPoint (lo i) ∨ p=boundaryPoint (hi i) ∨
    p=boundaryPoint (lo j) ∨ p=boundaryPoint (hi j) := by
  obtain ⟨u,hu,hpoint⟩ := exists_boundary_turn_param hp
  have hcellI0 : VoronoiCell centers i (boundaryPoint u) := by
    rw [hpoint]
    exact hpi
  have hcellJ0 : VoronoiCell centers j (boundaryPoint u) := by
    rw [hpoint]
    exact hpj
  have hcharI := (harc i hib).2.2
  have hcharJ := (harc j hjb).2.2
  obtain ⟨vi,hvi,hshiftI⟩ := (hcharI u hu).1 hcellI0
  obtain ⟨vj,hvj,hshiftJ⟩ := (hcharJ u hu).1 hcellJ0
  have hpointI : boundaryPoint vi = p :=
    (boundaryPoint_eq_of_turn_shift hshiftI).trans hpoint
  have hpointJ : boundaryPoint vj = p :=
    (boundaryPoint_eq_of_turn_shift hshiftJ).trans hpoint
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnotILo,hnotIHi,hnotJLo,hnotJHi⟩
  have hviLo : lo i < vi := by
    rcases hvi with ⟨hlo,hhi⟩
    by_contra hnotlt
    have heq : vi=lo i := le_antisymm (le_of_not_gt hnotlt) hlo
    apply hnotILo
    calc
      p = boundaryPoint vi := hpointI.symm
      _ = boundaryPoint (lo i) := congrArg boundaryPoint heq
  have hviHi : vi < hi i := by
    rcases hvi with ⟨hlo,hhi⟩
    by_contra hnotlt
    have heq : hi i=vi := le_antisymm (le_of_not_gt hnotlt) hhi
    apply hnotIHi
    calc
      p = boundaryPoint vi := hpointI.symm
      _ = boundaryPoint (hi i) := congrArg boundaryPoint heq.symm
  have hvjLo : lo j < vj := by
    rcases hvj with ⟨hlo,hhi⟩
    by_contra hnotlt
    have heq : vj=lo j := le_antisymm (le_of_not_gt hnotlt) hlo
    apply hnotJLo
    calc
      p = boundaryPoint vj := hpointJ.symm
      _ = boundaryPoint (lo j) := congrArg boundaryPoint heq
  have hvjHi : vj < hi j := by
    rcases hvj with ⟨hlo,hhi⟩
    by_contra hnotlt
    have heq : hi j=vj := le_antisymm (le_of_not_gt hnotlt) hhi
    apply hnotJHi
    calc
      p = boundaryPoint vj := hpointJ.symm
      _ = boundaryPoint (hi j) := congrArg boundaryPoint heq.symm
  have hmarginIleft : 0 < vi-lo i := sub_pos.mpr hviLo
  have hmarginIright : 0 < hi i-vi := sub_pos.mpr hviHi
  have hmarginJleft : 0 < vj-lo j := sub_pos.mpr hvjLo
  have hmarginJright : 0 < hi j-vj := sub_pos.mpr hvjHi
  have hcenterNe : centers i ≠ centers j := by
    intro heq
    exact hij (hcenters heq)
  by_cases huTop : u < 1
  · let δ := min (min (hi i-vi) (hi j-vj)) (1-u) / 3
    have hmargins : 0 < min (hi i-vi) (hi j-vj) :=
      lt_min_iff.mpr ⟨hmarginIright,hmarginJright⟩
    have hminpos : 0 < min (min (hi i-vi) (hi j-vj)) (1-u) :=
      lt_min_iff.mpr ⟨hmargins,sub_pos.mpr huTop⟩
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδ3I : 3*δ ≤ hi i-vi := by
      dsimp [δ]
      have h1 := min_le_left (min (hi i-vi) (hi j-vj)) (1-u)
      have h2 := min_le_left (hi i-vi) (hi j-vj)
      nlinarith
    have hδ3J : 3*δ ≤ hi j-vj := by
      dsimp [δ]
      have h1 := min_le_left (min (hi i-vi) (hi j-vj)) (1-u)
      have h2 := min_le_right (hi i-vi) (hi j-vj)
      nlinarith
    have hδ3turn : 3*δ ≤ 1-u := by
      dsimp [δ]
      have h1 := min_le_right (min (hi i-vi) (hi j-vj)) (1-u)
      nlinarith
    have h2δI : 2*δ < hi i-vi := by nlinarith [hδpos,hδ3I]
    have h2δJ : 2*δ < hi j-vj := by nlinarith [hδpos,hδ3J]
    have h2δturn : 2*δ < 1-u := by nlinarith [hδpos,hδ3turn]
    let u₁ := u+δ
    let u₂ := u+2*δ
    have hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 1 := by
      constructor <;> dsimp [u₁] <;> nlinarith [hu.1,h2δturn,hδpos]
    have hu₂ : 0 ≤ u₂ ∧ u₂ ≤ 1 := by
      constructor <;> dsimp [u₂] <;> nlinarith [hu.1,h2δturn,hδpos]
    have hvi₁ : vi+δ ∈ Set.Icc (lo i) (hi i) := by
      constructor <;> dsimp [Set.mem_Icc] at * <;> nlinarith [hvi.1,hviLo,h2δI,hδpos]
    have hvi₂ : vi+2*δ ∈ Set.Icc (lo i) (hi i) := by
      constructor <;> dsimp [Set.mem_Icc] at * <;> nlinarith [hvi.1,hviLo,h2δI,hδpos]
    have hvj₁ : vj+δ ∈ Set.Icc (lo j) (hi j) := by
      constructor <;> dsimp [Set.mem_Icc] at * <;> nlinarith [hvj.1,hvjLo,h2δJ,hδpos]
    have hvj₂ : vj+2*δ ∈ Set.Icc (lo j) (hi j) := by
      constructor <;> dsimp [Set.mem_Icc] at * <;> nlinarith [hvj.1,hvjLo,h2δJ,hδpos]
    have hcellI₁ : VoronoiCell centers i (boundaryPoint u₁) := by
      exact (hcharI u₁ hu₁).2 ⟨vi+δ,hvi₁,boundaryTurn_shift_right hshiftI⟩
    have hcellI₂ : VoronoiCell centers i (boundaryPoint u₂) := by
      exact (hcharI u₂ hu₂).2 ⟨vi+2*δ,hvi₂,boundaryTurn_shift_right hshiftI⟩
    have hcellJ₁ : VoronoiCell centers j (boundaryPoint u₁) := by
      exact (hcharJ u₁ hu₁).2 ⟨vj+δ,hvj₁,boundaryTurn_shift_right hshiftJ⟩
    have hcellJ₂ : VoronoiCell centers j (boundaryPoint u₂) := by
      exact (hcharJ u₂ hu₂).2 ⟨vj+2*δ,hvj₂,boundaryTurn_shift_right hshiftJ⟩
    have hu₁lt : u < u₁ := by dsimp [u₁]; linarith [hδpos]
    have hu₂lt : u₁ < u₂ := by dsimp [u₁,u₂]; linarith [hδpos]
    have hu₂top : u₂ < 1 := by dsimp [u₂]; linarith [h2δturn]
    have h01 := boundaryPoint_ne_of_turns_lt hu hu₁ hu₁lt (by
      intro h
      have := h.2
      dsimp [u₁] at this
      linarith [h2δturn])
    have h12 := boundaryPoint_ne_of_turns_lt hu₁ hu₂ hu₂lt (by
      intro h
      have := h.2
      exact (ne_of_lt hu₂top) this)
    have h02 := boundaryPoint_ne_of_turns_lt hu hu₂ (by
      dsimp [u₂]
      linarith [hδpos]) (by
      intro h
      have := h.2
      exact (ne_of_lt hu₂top) this)
    exact boundary_contact_pair_at_most_two centers hcenterNe
      (boundaryPoint_sqNorm u) (boundaryPoint_sqNorm u₁) (boundaryPoint_sqNorm u₂)
      h01 h02 h12 hcellI0 hcellJ0 hcellI₁ hcellJ₁ hcellI₂ hcellJ₂
  · have huEq : u=1 := by
      have hu1 := hu.2
      exact le_antisymm hu1 (le_of_not_gt huTop)
    subst u
    let δ := min (min (vi-lo i) (vj-lo j)) (1:ℝ) / 3
    have hmargins : 0 < min (vi-lo i) (vj-lo j) :=
      lt_min_iff.mpr ⟨hmarginIleft,hmarginJleft⟩
    have hminpos : 0 < min (min (vi-lo i) (vj-lo j)) (1:ℝ) :=
      lt_min_iff.mpr ⟨hmargins,by norm_num⟩
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδ3I : 3*δ ≤ vi-lo i := by
      dsimp [δ]
      have h1 := min_le_left (min (vi-lo i) (vj-lo j)) (1:ℝ)
      have h2 := min_le_left (vi-lo i) (vj-lo j)
      nlinarith
    have hδ3J : 3*δ ≤ vj-lo j := by
      dsimp [δ]
      have h1 := min_le_left (min (vi-lo i) (vj-lo j)) (1:ℝ)
      have h2 := min_le_right (vi-lo i) (vj-lo j)
      nlinarith
    have hδ3turn : 3*δ ≤ 1 := by
      dsimp [δ]
      have h1 := min_le_right (min (vi-lo i) (vj-lo j)) (1:ℝ)
      nlinarith
    have h2δI : 2*δ < vi-lo i := by nlinarith [hδpos,hδ3I]
    have h2δJ : 2*δ < vj-lo j := by nlinarith [hδpos,hδ3J]
    have h2δturn : 2*δ < 1 := by nlinarith [hδpos,hδ3turn]
    let u₀ := 1-2*δ
    let u₁ := 1-δ
    have hu₀ : 0 ≤ u₀ ∧ u₀ ≤ 1 := by
      constructor <;> dsimp [u₀] <;> nlinarith [h2δturn,hδpos]
    have hu₁ : 0 ≤ u₁ ∧ u₁ ≤ 1 := by
      constructor <;> dsimp [u₁] <;> nlinarith [h2δturn,hδpos]
    have hvi₀ : vi-2*δ ∈ Set.Icc (lo i) (hi i) := by
      constructor <;> dsimp [Set.mem_Icc] at * <;> nlinarith [hvi.2,hviHi,h2δI,hδpos]
    have hvi₁ : vi-δ ∈ Set.Icc (lo i) (hi i) := by
      constructor <;> dsimp [Set.mem_Icc] at * <;> nlinarith [hvi.2,hviHi,h2δI,hδpos]
    have hvj₀ : vj-2*δ ∈ Set.Icc (lo j) (hi j) := by
      constructor <;> dsimp [Set.mem_Icc] at * <;> nlinarith [hvj.2,hvjHi,h2δJ,hδpos]
    have hvj₁ : vj-δ ∈ Set.Icc (lo j) (hi j) := by
      constructor <;> dsimp [Set.mem_Icc] at * <;> nlinarith [hvj.2,hvjHi,h2δJ,hδpos]
    have hcellI₀ : VoronoiCell centers i (boundaryPoint u₀) := by
      exact (hcharI u₀ hu₀).2 ⟨vi-2*δ,hvi₀,boundaryTurn_shift_left hshiftI⟩
    have hcellI₁ : VoronoiCell centers i (boundaryPoint u₁) := by
      exact (hcharI u₁ hu₁).2 ⟨vi-δ,hvi₁,boundaryTurn_shift_left hshiftI⟩
    have hcellJ₀ : VoronoiCell centers j (boundaryPoint u₀) := by
      exact (hcharJ u₀ hu₀).2 ⟨vj-2*δ,hvj₀,boundaryTurn_shift_left hshiftJ⟩
    have hcellJ₁ : VoronoiCell centers j (boundaryPoint u₁) := by
      exact (hcharJ u₁ hu₁).2 ⟨vj-δ,hvj₁,boundaryTurn_shift_left hshiftJ⟩
    have hu₀lt : u₀ < u₁ := by dsimp [u₀,u₁]; linarith [hδpos]
    have hu₁lt : u₁ < 1 := by dsimp [u₁]; linarith [hδpos]
    have hu₀pos : 0 < u₀ := by dsimp [u₀]; linarith [h2δturn]
    have hu₁pos : 0 < u₁ := by dsimp [u₁]; linarith [hδ3turn]
    have h01 := boundaryPoint_ne_of_turns_lt hu₀ hu₁ hu₀lt (by
      intro h
      exact (ne_of_gt hu₀pos) h.1)
    have h12 := boundaryPoint_ne_of_turns_lt hu₁ (v := (1 : ℝ))
      ⟨by norm_num,by norm_num⟩ hu₁lt (by
      intro h
      exact (ne_of_gt hu₁pos) h.1)
    have h02 := boundaryPoint_ne_of_turns_lt hu₀ (v := (1 : ℝ))
      ⟨by norm_num,by norm_num⟩
      (by dsimp [u₀]; linarith [hδpos]) (by
        intro h
        exact (ne_of_gt hu₀pos) h.1)
    exact boundary_contact_pair_at_most_two centers hcenterNe
      (boundaryPoint_sqNorm u₀) (boundaryPoint_sqNorm u₁) (boundaryPoint_sqNorm 1)
      h01 h02 h12 hcellI₀ hcellJ₀ hcellI₁ hcellJ₁ hcellI0 hcellJ0


/-- Once every boundary cell is represented by its one cyclic contact arc,
all pairwise tie points are among the two arc endpoints per cell. This cuts the
finite geometric event budget from a pairwise-center bound to a linear bound
in the number of boundary-touching cells. -/
theorem boundaryTiePoints_ncard_le_twice_boundary_cells_of_arcs {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers)
    (lo hi : Fin n → ℝ)
    (harc : ∀ i, i ∈ unitBoundaryCells centers →
      lo i ≤ hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0 ≤ u ∧ u ≤ 1) →
          (VoronoiCell centers i (boundaryPoint u) ↔
            ∃ v ∈ Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u)) :
    (boundaryTiePoints centers).ncard ≤ 2*(unitBoundaryCells centers).card := by
  classical
  let endpointPair : Fin n → Finset Point := fun i =>
    {boundaryPoint (lo i), boundaryPoint (hi i)}
  let endpointSet : Finset Point :=
    (unitBoundaryCells centers).biUnion endpointPair
  have hendpointCard : endpointSet.card ≤
      2*(unitBoundaryCells centers).card := by
    calc
      endpointSet.card ≤ ∑ i ∈ unitBoundaryCells centers, (endpointPair i).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ i ∈ unitBoundaryCells centers, (2:ℕ) := by
        apply Finset.sum_le_sum
        intro i hmem
        dsimp [endpointPair]
        calc
          _ = (insert (boundaryPoint (lo i))
                ({boundaryPoint (hi i)} : Finset Point)).card := rfl
          _ ≤ ({boundaryPoint (hi i)} : Finset Point).card+1 :=
            Finset.card_insert_le _ _
          _ = 2 := by simp
      _ = 2*(unitBoundaryCells centers).card := by
        simp [Finset.sum_const, mul_comm]
  have hsubset : boundaryTiePoints centers ⊆ (endpointSet : Set Point) := by
    intro p hp
    change p ∈ ⋃ ij : Fin n × Fin n,
      boundaryPairTiePoints centers ij.1 ij.2 at hp
    simp only [Set.mem_iUnion, boundaryPairTiePoints, Geometry.UnitDiskVoronoi.boundaryPairTiePoints, Set.mem_ofPred_eq] at hp
    obtain ⟨⟨i,j⟩,hij,hpUnit,hpi,hpj⟩ := hp
    have hib : i ∈ unitBoundaryCells centers := by
      simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p,hpUnit,hpi⟩
    have hjb : j ∈ unitBoundaryCells centers := by
      simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p,hpUnit,hpj⟩
    obtain hEnds := boundary_pair_contact_is_arc_endpoint centers hcenters
      lo hi harc hij hib hjb hpUnit hpi hpj
    have hpEndpoint : p ∈ endpointPair i ∨ p ∈ endpointPair j := by
      rcases hEnds with h | h | h | h
      · exact Or.inl (by simp [endpointPair,h])
      · exact Or.inl (by simp [endpointPair,h])
      · exact Or.inr (by simp [endpointPair,h])
      · exact Or.inr (by simp [endpointPair,h])
    change p ∈ (endpointSet : Set Point)
    exact Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr <|
      hpEndpoint.elim (fun hpI => ⟨i,hib,hpI⟩) (fun hpJ => ⟨j,hjb,hpJ⟩)
  have hendpointFinite : (endpointSet : Set Point).Finite := by simp
  have hmono := Set.ncard_le_ncard hsubset hendpointFinite
  calc
    (boundaryTiePoints centers).ncard ≤ (endpointSet : Set Point).ncard := hmono
    _ = endpointSet.card := Set.ncard_coe_finset _
    _ ≤ 2*(unitBoundaryCells centers).card := hendpointCard

/-- At least eleven boundary cells own a nontrivial open arc. A degenerate
singleton contact can contain at most one mesh sample, whereas every cell has
at most 399; ten positive arcs and at most five singleton cells cannot cover
the 4,000 exact mesh points. -/
theorem boundary_arc_positive_cells_card_ge_eleven {n : ℕ} [NeZero n]
    (centers : Fin n → Point) {r : ℝ}
    (hcover : covers n centers r) (hr : r < radius)
    (lo hi : Fin n → ℝ)
    (harc : ∀ i, i ∈ unitBoundaryCells centers →
      lo i ≤ hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0 ≤ u ∧ u ≤ 1) →
          (VoronoiCell centers i (boundaryPoint u) ↔
            ∃ v ∈ Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u))
    (hBUpper : (unitBoundaryCells centers).card ≤ 15) :
    11 ≤ ((unitBoundaryCells centers).filter (fun i => lo i < hi i)).card := by
  classical
  let B := unitBoundaryCells centers
  let positive := B.filter (fun i => lo i < hi i)
  let singleton := B.filter (fun i => ¬ lo i < hi i)
  have hsingletonCell (i : Fin n) (hib : i∈B)
      (hdeg : ¬ lo i < hi i) :
      (boundaryGridCell centers i).card ≤ 1 := by
    have heq : lo i=hi i := le_antisymm (harc i hib).1 (le_of_not_gt hdeg)
    apply Finset.card_le_one.mpr
    intro k hk l hl
    have hpoint (k : Fin boundaryGridSize)
        (hmem : k∈boundaryGridCell centers i) :
        boundaryGridPoint k=boundaryPoint (lo i) := by
      have hkCell : VoronoiCell centers i (boundaryGridPoint k) := by
        simpa [boundaryGridCell] using hmem
      let u : ℝ := (k.val : ℝ)/boundaryGridSize
      have hu := boundaryGridTurn_mem_unit_interval k
      have hkCell' : VoronoiCell centers i (boundaryPoint u) := by
        simpa [u,boundaryGridPoint] using hkCell
      obtain ⟨v,hv,hshift⟩ := ((harc i hib).2.2 u hu).1 hkCell'
      have hvEq : v=lo i := by
        rcases hv with ⟨hlo,hhi⟩
        rw [← heq] at hhi
        exact le_antisymm hhi hlo
      calc
        boundaryGridPoint k = boundaryPoint u := by simp [u,boundaryGridPoint]
        _ = boundaryPoint v := (boundaryPoint_eq_of_turn_shift hshift).symm
        _ = boundaryPoint (lo i) := by rw [hvEq]
    exact boundaryGridPoint_injective ((hpoint k hk).trans (hpoint l hl).symm)
  have hcellBound (i : Fin n) (hib : i∈B) :
      (boundaryGridCell centers i).card ≤ if lo i < hi i then 399 else 1 := by
    by_cases hpos : lo i < hi i
    · simpa [hpos, boundaryGridDiameter] using
        boundaryGridCell_card_le centers hcover hr i
    · simpa [hpos] using hsingletonCell i hib hpos
  let allSamples : Finset (Fin boundaryGridSize) :=
    B.biUnion (fun i => boundaryGridCell centers i)
  have hsamplesCover : Finset.univ ⊆ allSamples := by
    intro k hk
    let u : ℝ := (k.val : ℝ)/boundaryGridSize
    obtain ⟨i,hib,hcell⟩ := boundaryCells_cover_circle centers u
      (boundaryGridTurn_mem_unit_interval k)
    have hmem : k∈boundaryGridCell centers i := by
      simp only [boundaryGridCell,Finset.mem_filter,Finset.mem_univ,true_and]
      simpa [u,boundaryGridPoint] using hcell
    exact Finset.mem_biUnion.mpr ⟨i,hib,hmem⟩
  have hsampleLower : boundaryGridSize ≤
      ∑ i ∈ B, (boundaryGridCell centers i).card := by
    calc
      boundaryGridSize =
          (Finset.univ : Finset (Fin boundaryGridSize)).card := by simp
      _ ≤ allSamples.card := Finset.card_le_card hsamplesCover
      _ ≤ ∑ i ∈ B, (boundaryGridCell centers i).card := Finset.card_biUnion_le
  have hcardSplit : positive.card+singleton.card=B.card := by
    simpa [positive,singleton,B] using
      (Finset.card_filter_add_card_filter_not
        (s := unitBoundaryCells centers) (fun i => lo i<hi i))
  have hdisjoint : Disjoint positive singleton := by
    dsimp [positive,singleton,B]
    exact Finset.disjoint_filter_filter_not (unitBoundaryCells centers)
      (unitBoundaryCells centers) (fun i => lo i<hi i)
  have hunion : positive ∪ singleton=B := by
    dsimp [positive,singleton,B]
    exact Finset.filter_union_filter_not_eq (fun i => lo i<hi i)
      (unitBoundaryCells centers)
  have hsumUpper :
      (∑ i ∈ B, (boundaryGridCell centers i).card) ≤ 399*positive.card+singleton.card := by
    calc
      _ ≤ ∑ i ∈ B, (if lo i<hi i then (399:ℕ) else 1) := by
        apply Finset.sum_le_sum
        intro i hib
        exact hcellBound i hib
      _ = (∑ i ∈ positive, (399:ℕ)) + (∑ i ∈ singleton, (1:ℕ)) := by
        rw [← hunion, Finset.sum_union hdisjoint]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hmemPos
          have hpositive : lo i<hi i := (Finset.mem_filter.mp hmemPos).2
          simp [hpositive]
        · apply Finset.sum_congr rfl
          intro i hmemDeg
          have hdegenerate : ¬lo i<hi i := (Finset.mem_filter.mp hmemDeg).2
          simp [hdegenerate]
      _ = 399*positive.card+singleton.card := by simp [Finset.sum_const, mul_comm]
  by_contra hnot
  have hnotPos : ¬11≤positive.card := by simpa [positive,B] using hnot
  have hpositiveLt : positive.card<11 := Nat.lt_of_not_ge hnotPos
  have hpositive : positive.card ≤ 10 := by omega
  have hBsum : positive.card+singleton.card ≤ 15 := by
    calc
      positive.card+singleton.card = B.card := hcardSplit
      _ ≤ 15 := by simpa [B] using hBUpper
  have hsmall : 399*positive.card+singleton.card ≤ 3995 := by
    omega
  have htotal : 4000 ≤ 399*positive.card+singleton.card := by
    calc
      4000 = boundaryGridSize := by norm_num [boundaryGridSize]
      _ ≤ ∑ i ∈ B, (boundaryGridCell centers i).card := hsampleLower
      _ ≤ 399*positive.card+singleton.card := hsumUpper
  omega

theorem boundaryPoint_fiber_finite (p : Point) :
    {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p}.Finite := by
  exact Geometry.UnitDiskVoronoi.boundaryPoint_fiber_finite
     (p := p)

/-- Any fixed boundary point has at most two turn representatives in
`[0,1]`, counting the duplicated endpoint if it is `(1,0)`. -/
theorem boundaryPoint_fiber_ncard_le_two (p : Point) :
    {u | u ∈ Set.Icc (0 : ℝ) 1 ∧ boundaryPoint u=p}.ncard ≤ 2 := by
  exact Geometry.UnitDiskVoronoi.boundaryPoint_fiber_ncard_le_two
     (p := p)

noncomputable abbrev boundaryTieTurns {n : ℕ} (centers : Fin n → Point) : Set ℝ :=
  Geometry.UnitDiskVoronoi.boundaryTieTurns (n := n) (centers := centers)

/-- The boundary's tie events form a finite set of turns as well as a finite
set of geometric points. -/
theorem boundaryTieTurns_finite {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    (boundaryTieTurns centers).Finite := by
  exact Geometry.UnitDiskVoronoi.boundaryTieTurns_finite
     (n := n) (centers := centers) (hcenters := hcenters)

/-- The finite geometric tie set induces at most twice as many `[0,1]` turn
events; the possible factor of two is only the identified endpoints. -/
theorem boundaryTieTurns_ncard_le_twice_tiePoints {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    (boundaryTieTurns centers).ncard ≤
      2*(boundaryTiePoints centers).ncard := by
  exact Geometry.UnitDiskVoronoi.boundaryTieTurns_ncard_le_twice_tiePoints
     (n := n) (centers := centers) (hcenters := hcenters)

/-- The finite tie-turn set admits a strictly increasing event list with no
loss of endpoint or tie data. -/
theorem boundaryTieTurns_sorted_events {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    ∃ events : List ℝ,
      events.SortedLT ∧
      (∀ u, u ∈ events ↔ u ∈ boundaryTieTurns centers) ∧
      events.length=(boundaryTieTurns centers).ncard := by
  exact Geometry.UnitDiskVoronoi.boundaryTieTurns_sorted_events
     (n := n) (centers := centers) (hcenters := hcenters)

/-- Add the duplicated circle endpoints as cuts and sort the resulting finite
event set. Its consecutive entries delimit every tie-free turn interval. -/
theorem boundaryTieTurns_sorted_cuts {n : ℕ}
    (centers : Fin n → Point) (hcenters : Function.Injective centers) :
    ∃ cuts : List ℝ,
      cuts.SortedLT ∧
      (∀ u, u ∈ cuts ↔
        u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers) ∧
      cuts.length ≤ (boundaryTieTurns centers).ncard+2 := by
  exact Geometry.UnitDiskVoronoi.boundaryTieTurns_sorted_cuts
     (n := n) (centers := centers) (hcenters := hcenters)

/-- Between consecutive sorted tie/end cuts, a single Voronoi cell owns the
whole open turn gap. Ties at the cut points themselves remain unrestricted. -/
theorem boundary_cut_gap_owner_constant {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    {a b : ℝ} (ha : a ∈ cuts) (hb : b ∈ cuts) (hab : a < b)
    (hgap : ∀ x, x ∈ cuts → x ≤ a ∨ b ≤ x) :
    ∃ i, ∀ u, u ∈ Set.Ioo a b →
      VoronoiCell centers i (boundaryPoint u) := by
  exact Geometry.UnitDiskVoronoi.boundary_cut_gap_owner_constant
     (n := n) (centers := centers) (cuts := cuts) (hcuts := hcuts) (a := a)
     (b := b) (ha := ha) (hb := hb) (hab := hab) (hgap := hgap)

/-- Every boundary turn is either a cut event or lies in an open gap between
two consecutive cuts; there the owner is unique and constant. -/
theorem boundary_turn_is_cut_or_constant_owner_gap {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    u ∈ cuts ∨ ∃ a b i,
      a ∈ cuts ∧ b ∈ cuts ∧ u∉cuts ∧ a<u ∧ u<b ∧
      (∀ x, x∈cuts → x≤a ∨ b≤x) ∧
      (∀ v, v ∈ Set.Ioo a b →
        VoronoiCell centers i (boundaryPoint v)) := by
  exact Geometry.UnitDiskVoronoi.boundary_turn_is_cut_or_constant_owner_gap
     (n := n) (centers := centers) (cuts := cuts) (hcuts := hcuts) (u := u)
     (hu := hu)

private theorem sorted_cut_pair_is_consecutive {cuts : List ℝ}
    (hsorted : cuts.SortedLT) {a b : ℝ}
    (ha : a∈cuts) (hb : b∈cuts) (hab : a<b)
    (hgap : ∀ x, x∈cuts → x≤a ∨ b≤x) :
    ∃ (k : ℕ) (hk : k+1<cuts.length),
      cuts.get ⟨k,by omega⟩=a ∧ cuts.get ⟨k+1,hk⟩=b := by
  exact Geometry.UnitDiskVoronoi.sorted_cut_pair_is_consecutive
     (cuts := cuts) (hsorted := hsorted) (a := a) (b := b) (ha := ha) (hb := hb) (hab := hab)
     (hgap := hgap)

/-- Every positive-width boundary contact arc owns one entire open gap between
consecutive entries of the sorted tie-cut list. -/
theorem boundary_positive_arc_cell_owns_indexed_gap {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u∈cuts ↔
      u=0 ∨ u=1 ∨ u∈boundaryTieTurns centers)
    (lo hi : Fin n → ℝ)
    (hband : ∀ i, i∈unitBoundaryCells centers →
      -(1/10 : ℝ)≤lo i ∧ hi i≤11/10)
    (harc : ∀ i, i∈unitBoundaryCells centers →
      lo i≤hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0≤u ∧ u≤1) →
          (VoronoiCell centers i (boundaryPoint u) ↔
            ∃ v∈Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u))
    {i : Fin n} (hib : i∈unitBoundaryCells centers) (hpos : lo i<hi i) :
    ∃ k, ∃ hk : k+1<cuts.length,
      ∀ u, u∈Set.Ioo (cuts.get ⟨k,by omega⟩) (cuts.get ⟨k+1,hk⟩) →
        VoronoiCell centers i (boundaryPoint u) := by
  classical
  have hArc := harc i hib
  have hspan : hi i-lo i < 1/10 := by
    have hlt : (boundaryArcTurns : ℝ)<1/10 := by
      norm_num [boundaryArcTurns]
    exact hArc.2.1.trans hlt
  obtain ⟨a,b,ha0,hab,hb1,hsubArc⟩ := Geometry.UnitDiskVoronoi.exists_canonical_open_turn_subinterval
    (c := 1/10) hpos hspan (by norm_num) (hband i hib).1
    (by linarith [(hband i hib).2])
  have hsubContact : Set.Ioo a b ⊆ boundaryCellContactTurns centers i := by
    intro u hu
    have huBounds : 0≤u ∧ u≤1 := ⟨le_of_lt (lt_of_le_of_lt ha0 hu.1),
      le_of_lt (lt_of_lt_of_le hu.2 hb1)⟩
    obtain ⟨v,hv,hshift⟩ := hsubArc u hu
    have huCell : VoronoiCell centers i (boundaryPoint u) :=
      (hArc.2.2 u huBounds).2 ⟨v,hv,hshift⟩
    change u∈Set.Icc (0:ℝ) 1 ∩ boundaryCellParamSet centers i
    exact ⟨huBounds,by simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using huCell⟩
  have hInfinite : (boundaryCellContactTurns centers i).Infinite :=
    (Set.Infinite.mono hsubContact) (Set.Ioo_infinite hab)
  obtain ⟨u,huContact,huNotCutSet⟩ :=
    hInfinite.exists_notMem_finite (cuts.toFinset.finite_toSet)
  have huNotCut : u∉cuts := by
    intro huMem
    apply huNotCutSet
    simpa using huMem
  have huParts : u∈Set.Icc (0:ℝ) 1 ∧
      u∈boundaryCellParamSet centers i := by
    simpa [boundaryCellContactTurns, Geometry.UnitDiskVoronoi.boundaryCellContactTurns] using huContact
  have huCell : VoronoiCell centers i (boundaryPoint u) := by
    simpa [boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using huParts.2
  rcases boundary_turn_is_cut_or_constant_owner_gap centers cuts hcuts
      ⟨huParts.1.1,huParts.1.2⟩ with hcut |
        ⟨a',b',j,ha',hb',hnotcut,hau,hub,hgap',howner⟩
  · exact False.elim (huNotCut hcut)
  · have hnotTie : boundaryPoint u∉boundaryTiePoints centers := by
      intro htie
      apply huNotCut
      exact (hcuts u).2 (Or.inr (Or.inr ⟨huParts.1,htie⟩))
    obtain ⟨k,hk,huniq⟩ := boundary_cell_unique_off_ties centers
      (boundaryPoint_sqNorm u) hnotTie
    have hik := huniq i huCell
    have hjk := huniq j (howner u ⟨hau,hub⟩)
    have hji : j=i := hjk.trans hik.symm
    have hab' : a'<b' := lt_trans hau hub
    obtain ⟨k,hk,hka,hkb⟩ := sorted_cut_pair_is_consecutive
      hsorted ha' hb' hab' hgap'
    refine ⟨k,hk,?_⟩
    intro v hv
    have hv' : v∈Set.Ioo a' b' := by
      constructor
      · rw [← hka]
        exact hv.1
      · rw [← hkb]
        exact hv.2
    simpa [hji] using howner v hv'

/-- Every cell touching the boundary is represented either at a cut event or
as the owner of one entire open gap. This includes singleton contact cells at
multi-cell ties. -/
theorem boundary_cell_is_cut_contact_or_gap_owner {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    {i : Fin n} (hi : i ∈ unitBoundaryCells centers) :
    (∃ u, u∈cuts ∧ VoronoiCell centers i (boundaryPoint u)) ∨
    ∃ a b, a∈cuts ∧ b∈cuts ∧ a<b ∧
      (∀ u, u∈Set.Ioo a b → VoronoiCell centers i (boundaryPoint u)) := by
  classical
  simp only [unitBoundaryCells,Finset.mem_filter,Finset.mem_univ,true_and] at hi
  obtain ⟨p,hp,hcell⟩ := hi
  obtain ⟨u,hu,hpoint⟩ := exists_boundary_turn_param hp
  have hcellU : VoronoiCell centers i (boundaryPoint u) := by
    rw [hpoint]
    exact hcell
  rcases boundary_turn_is_cut_or_constant_owner_gap centers cuts hcuts hu with
    hcut | ⟨a,b,j,ha,hb,hnotcut,hau,hub,_hgap,howner⟩
  · exact Or.inl ⟨u,hcut,hcellU⟩
  · have hnotTie : boundaryPoint u ∉ boundaryTiePoints centers := by
      intro htie
      have hturn : u∈boundaryTieTurns centers := ⟨hu,htie⟩
      exact hnotcut ((hcuts u).2 (Or.inr (Or.inr hturn)))
    obtain ⟨k,hk,hku⟩ := boundary_cell_unique_off_ties centers
      (boundaryPoint_sqNorm u) hnotTie
    have hik : i=k := hku i hcellU
    have hjk : j=k := hku j (howner u ⟨hau,hub⟩)
    have hij : i=j := hik.trans hjk.symm
    right
    refine ⟨a,b,ha,hb,lt_trans hau hub,?_⟩
    intro v hv
    simpa [hij] using howner v hv

/-- A zero-width contact arc cannot own an open gap; every such boundary cell
therefore occurs only as a tie contact at a cut. -/
theorem boundary_zero_width_arc_cell_is_cut_contact {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u∈boundaryTieTurns centers)
    (lo hi : Fin n → ℝ)
    (harc : ∀ i, i∈unitBoundaryCells centers →
      lo i≤hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0≤u ∧ u≤1) →
          (VoronoiCell centers i (boundaryPoint u) ↔
            ∃ v∈Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u))
    {i : Fin n} (hib : i∈unitBoundaryCells centers) (hdeg : lo i=hi i) :
    ∃ u, u∈cuts ∧ VoronoiCell centers i (boundaryPoint u) := by
  rcases boundary_cell_is_cut_contact_or_gap_owner centers cuts hcuts hib with
    hcut | ⟨a,b,ha,hb,hab,howner⟩
  · exact hcut
  · have haBounds : 0≤a ∧ a≤1 := by
      rcases (hcuts a).mp ha with ha0 | ha1 | hat
      · simp [ha0]
      · simp [ha1]
      · exact hat.1
    have hbBounds : 0≤b ∧ b≤1 := by
      rcases (hcuts b).mp hb with hb0 | hb1 | hbt
      · simp [hb0]
      · simp [hb1]
      · exact hbt.1
    let u₁ := (2*a+b)/3
    let u₂ := (a+2*b)/3
    have hu₁ : u₁∈Set.Ioo a b := by
      constructor <;> dsimp [u₁] <;> nlinarith [hab]
    have hu₂ : u₂∈Set.Ioo a b := by
      constructor <;> dsimp [u₂] <;> nlinarith [hab]
    have hu₁Bounds : 0≤u₁ ∧ u₁≤1 :=
      ⟨le_trans haBounds.1 hu₁.1.le,le_trans hu₁.2.le hbBounds.2⟩
    have hu₂Bounds : 0≤u₂ ∧ u₂≤1 :=
      ⟨le_trans haBounds.1 hu₂.1.le,le_trans hu₂.2.le hbBounds.2⟩
    have hpoint (u : ℝ) (hu : (0≤u ∧ u≤1)) (hc : VoronoiCell centers i
        (boundaryPoint u)) : boundaryPoint u=boundaryPoint (lo i) := by
      obtain ⟨v,hv,hshift⟩ := ((harc i hib).2.2 u hu).1 hc
      rcases hv with ⟨hlo,hhi⟩
      rw [← hdeg] at hhi
      have hvEq : v=lo i := le_antisymm hhi hlo
      calc
        boundaryPoint u = boundaryPoint v :=
          (boundaryPoint_eq_of_turn_shift hshift).symm
        _ = boundaryPoint (lo i) := by rw [hvEq]
    have hsame : boundaryPoint u₁=boundaryPoint u₂ :=
      (hpoint u₁ hu₁Bounds (howner u₁ hu₁)).trans
        (hpoint u₂ hu₂Bounds (howner u₂ hu₂)).symm
    rcases boundaryPoint_eq_turn_period hu₁Bounds hu₂Bounds hsame with
      heq | hends | hends
    · exact False.elim ((ne_of_lt (by
        dsimp [u₁,u₂]
        linarith [hab])) heq)
    · rcases hends with ⟨hu0,hu1⟩
      have hpos : 0<u₁ := by linarith [haBounds.1,hu₁.1]
      exact False.elim ((ne_of_gt hpos) hu0)
    · rcases hends with ⟨hu1,hu0⟩
      have hlt : u₁<u₂ := by dsimp [u₁,u₂]; linarith [hab]
      have : (1:ℝ)<0 := by rw [← hu1,← hu0]; exact hlt
      norm_num at this

/-- Consecutive entries of a sorted tie-cut list delimit tie-free open gaps,
and each such gap has a constant Voronoi owner. -/
theorem boundary_sorted_cut_gap_owner {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    (k : ℕ) (hk : k+1 < cuts.length) :
    ∃ i, ∀ u, u ∈ Set.Ioo (cuts.get ⟨k, by omega⟩)
        (cuts.get ⟨k+1,hk⟩) →
      VoronoiCell centers i (boundaryPoint u) := by
  exact Geometry.UnitDiskVoronoi.boundary_sorted_cut_gap_owner
     (n := n) (centers := centers) (cuts := cuts) (hsorted := hsorted)
     (hcuts := hcuts) (k := k) (hk := hk)

/-- A nonempty open gap between consecutive cuts has only one Voronoi owner.
The midpoint is not a cut, so it is not a multi-cell boundary tie. -/
theorem boundary_sorted_cut_gap_owner_unique {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u∈cuts ↔
      u=0 ∨ u=1 ∨ u∈boundaryTieTurns centers)
    (k : ℕ) (hk : k+1<cuts.length) {i j : Fin n}
    (hi : ∀ u, u∈Set.Ioo (cuts.get ⟨k,by omega⟩)
        (cuts.get ⟨k+1,hk⟩) → VoronoiCell centers i (boundaryPoint u))
    (hj : ∀ u, u∈Set.Ioo (cuts.get ⟨k,by omega⟩)
        (cuts.get ⟨k+1,hk⟩) → VoronoiCell centers j (boundaryPoint u)) :
    i=j := by
  exact Geometry.UnitDiskVoronoi.boundary_sorted_cut_gap_owner_unique
     (n := n) (centers := centers) (cuts := cuts) (hsorted := hsorted)
     (hcuts := hcuts) (k := k) (hk := hk) (i := i) (j := j) (hi := hi) (hj := hj)

/-- A cell owning the open gap also owns both cut endpoints, by closedness of
its Voronoi contact set. -/
theorem boundary_gap_owner_touches_endpoints {n : ℕ}
    (centers : Fin n → Point) {a b : ℝ} (hab : a<b) (i : Fin n)
    (howner : ∀ u, u ∈ Set.Ioo a b →
      VoronoiCell centers i (boundaryPoint u)) :
    VoronoiCell centers i (boundaryPoint a) ∧
    VoronoiCell centers i (boundaryPoint b) := by
  exact Geometry.UnitDiskVoronoi.boundary_gap_owner_touches_endpoints
     (n := n) (centers := centers) (a := a) (b := b) (hab := hab) (i := i) (howner := howner)

/-- Each indexed open sector's owner participates in the Voronoi contact at
both endpoints of that sector. -/
theorem boundary_sorted_cut_gap_touches_endpoints {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    (k : ℕ) (hk : k+1<cuts.length) :
    ∃ i, VoronoiCell centers i (boundaryPoint (cuts.get ⟨k,by omega⟩)) ∧
      VoronoiCell centers i (boundaryPoint (cuts.get ⟨k+1,hk⟩)) := by
  exact Geometry.UnitDiskVoronoi.boundary_sorted_cut_gap_touches_endpoints
     (n := n) (centers := centers) (cuts := cuts) (hsorted := hsorted)
     (hcuts := hcuts) (k := k) (hk := hk)

theorem boundaryTiePoints_of_two_cells {n : ℕ}
    (centers : Fin n → Point) {i j : Fin n} (hij : i≠j)
    {p : Point} (hp : sqNorm p=1)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p) :
    p ∈ boundaryTiePoints centers := by
  exact Geometry.UnitDiskVoronoi.boundaryTiePoints_of_two_cells
     (n := n) (centers := centers) (i := i) (j := j) (hij := hij) (p := p) (hp := hp) (hi := hi)
     (hj := hj)

theorem boundaryTiePoints_unit {n : ℕ} {centers : Fin n → Point} {p : Point}
    (hp : p ∈ boundaryTiePoints centers) : sqNorm p = 1 := by
  exact Geometry.UnitDiskVoronoi.boundaryTiePoints_unit
     (n := n) (centers := centers) (p := p) (hp := hp)

/-- Under the generic-position condition excluding boundary circumcenters, each
boundary tie has exactly two owners. -/
theorem boundary_tie_has_exactly_two_owners {n : ℕ}
    (centers : Fin n → Point)
    (hnoBoundary : ∀ i j k, i≠j → j≠k → i≠k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {p : Point} (hp : p ∈ boundaryTiePoints centers) :
    ∃ i j, i ≠ j ∧ VoronoiCell centers i p ∧ VoronoiCell centers j p ∧
      ∀ k, VoronoiCell centers k p → k = i ∨ k = j := by
  exact Geometry.UnitDiskVoronoi.boundary_tie_has_exactly_two_owners
     (n := n) (centers := centers) (hnoBoundary := hnoBoundary) (p := p) (hp := hp)

/-- Adjacent gap owners either agree or meet in a boundary tie at their
shared cut point; ties involving further cells remain present in the set. -/
theorem boundary_sorted_cut_owner_transition {n : ℕ} [NeZero n]
    (centers : Fin n → Point) (cuts : List ℝ)
    (hsorted : cuts.SortedLT)
    (hcuts : ∀ u, u ∈ cuts ↔
      u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns centers)
    (k : ℕ) (hk : k+2<cuts.length) :
    ∃ i j,
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k,by omega⟩)
          (cuts.get ⟨k+1,by omega⟩) →
        VoronoiCell centers i (boundaryPoint u)) ∧
      (∀ u, u ∈ Set.Ioo (cuts.get ⟨k+1,by omega⟩)
          (cuts.get ⟨k+2,by omega⟩) →
        VoronoiCell centers j (boundaryPoint u)) ∧
      (i=j ∨ boundaryPoint (cuts.get ⟨k+1,by omega⟩) ∈
        boundaryTiePoints centers) := by
  exact Geometry.UnitDiskVoronoi.boundary_sorted_cut_owner_transition
     (n := n) (centers := centers) (cuts := cuts) (hsorted := hsorted)
     (hcuts := hcuts) (k := k) (hk := hk)

/-- Every strict smaller 16-cover reduces to an injective normalized subcover
with finitely many boundary tie turns. -/
theorem small_cover_reduces_to_finite_tie_turn_model
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧ (∀ i, inUnitDisk (d i)) ∧
      Function.Injective d ∧
      11 ≤ (unitBoundaryCells d).card ∧
      (unitBoundaryCells d).card ≤ 15 ∧
      (∃ lo hi : Fin m → ℝ,
        (∀ i, i∈unitBoundaryCells d →
          lo i≤hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
            ∀ u, (0 ≤ u ∧ u ≤ 1) →
              (VoronoiCell d i (boundaryPoint u) ↔
                ∃ v∈Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u)) ∧
        (∀ i, i∈unitBoundaryCells d →
          -(1/10 : ℝ)≤lo i ∧ hi i≤11/10) ∧
        11 ≤ ((unitBoundaryCells d).filter (fun i => lo i < hi i)).card) ∧
      (boundaryTiePoints d).ncard ≤ 30 ∧
      (boundaryTieTurns d).ncard ≤ 60 ∧
      (boundaryTieTurns d).Finite := by
  classical
  obtain ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    hcircle,harcs⟩ := small_cover_reduces_to_cyclic_arc_cover hcover hradius
  have harcPair (i : Fin m) (hib : i∈unitBoundaryCells d) :
      ∃ ab : ℝ×ℝ,
        ab.1 ≤ ab.2 ∧ (-(1/10 : ℝ)≤ab.1 ∧ ab.2≤11/10) ∧
          ab.2-ab.1 < (boundaryArcTurns : ℝ) ∧
          ∀ u, (0 ≤ u ∧ u ≤ 1) →
            (VoronoiCell d i (boundaryPoint u) ↔
              ∃ v ∈ Set.Icc ab.1 ab.2, v=u ∨ v=u+1 ∨ v+1=u) := by
    obtain ⟨lo,hi,hlohi,hband,hspan,hchar⟩ := harcs i hib
    exact ⟨(lo,hi),hlohi,hband,hspan,hchar⟩
  let arcData : Fin m → ℝ×ℝ := fun i =>
    if hib : i∈unitBoundaryCells d then Classical.choose (harcPair i hib) else (0,0)
  let lo : Fin m → ℝ := fun i => (arcData i).1
  let hi : Fin m → ℝ := fun i => (arcData i).2
  have harcChosen : ∀ i, i∈unitBoundaryCells d →
      lo i ≤ hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0 ≤ u ∧ u ≤ 1) →
          (VoronoiCell d i (boundaryPoint u) ↔
            ∃ v ∈ Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u) := by
    intro i hib
    have hs := Classical.choose_spec (harcPair i hib)
    rcases hs with ⟨hord,hband,hspan,hchar⟩
    have hdata : arcData i=Classical.choose (harcPair i hib) := by
      simp [arcData,hib]
    change (arcData i).1 ≤ (arcData i).2 ∧
      (arcData i).2-(arcData i).1 < (boundaryArcTurns : ℝ) ∧
        ∀ u, (0 ≤ u ∧ u ≤ 1) →
          (VoronoiCell d i (boundaryPoint u) ↔
            ∃ v∈Set.Icc (arcData i).1 (arcData i).2,
              v=u ∨ v=u+1 ∨ v+1=u)
    rw [hdata]
    exact ⟨hord,hspan,hchar⟩
  have hbandChosen : ∀ i, i∈unitBoundaryCells d →
      -(1/10 : ℝ)≤lo i ∧ hi i≤11/10 := by
    intro i hib
    have hs := Classical.choose_spec (harcPair i hib)
    rcases hs with ⟨_,hband,_,_⟩
    have hdata : arcData i=Classical.choose (harcPair i hib) := by
      simp [arcData,hib]
    change -(1/10 : ℝ)≤(arcData i).1 ∧ (arcData i).2≤11/10
    rw [hdata]
    exact hband
  have hturns := boundaryTieTurns_finite d hinj
  have hpairs := boundaryTiePoints_ncard_le_twice_boundary_cells_of_arcs
    d hinj lo hi harcChosen
  have htiebound : (boundaryTiePoints d).ncard ≤ 30 := by
    calc
      _ ≤ 2*(unitBoundaryCells d).card := hpairs
      _ ≤ 2*15 := Nat.mul_le_mul_left 2 hBUpper
      _ = 30 := by norm_num
  have hturncount := boundaryTieTurns_ncard_le_twice_tiePoints d hinj
  have hturnbound : (boundaryTieTurns d).ncard ≤ 60 := by
    calc
      _ ≤ 2*(boundaryTiePoints d).ncard := hturncount
      _ ≤ 2*30 := Nat.mul_le_mul_left 2 htiebound
      _ = 60 := by norm_num
  have hpositiveArcs := @boundary_arc_positive_cells_card_ge_eleven
    m ⟨Nat.ne_of_gt hm⟩ d r hd hradius lo hi harcChosen hBUpper
  exact ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    ⟨lo,hi,harcChosen,hbandChosen,hpositiveArcs⟩,htiebound,hturnbound,hturns⟩

/-- A strict smaller 16-cover therefore yields a sorted list of all tie turns
and the two circle endpoints, of length at most 62. -/
theorem small_cover_reduces_to_sorted_tie_cut_model
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧ (∀ i, inUnitDisk (d i)) ∧
      Function.Injective d ∧
      11 ≤ (unitBoundaryCells d).card ∧
      (unitBoundaryCells d).card ≤ 15 ∧
      (∃ lo hi : Fin m → ℝ,
        (∀ i, i∈unitBoundaryCells d →
          lo i≤hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
            ∀ u, (0 ≤ u ∧ u ≤ 1) →
              (VoronoiCell d i (boundaryPoint u) ↔
                ∃ v∈Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u)) ∧
        (∀ i, i∈unitBoundaryCells d →
          -(1/10 : ℝ)≤lo i ∧ hi i≤11/10) ∧
        11 ≤ ((unitBoundaryCells d).filter (fun i => lo i < hi i)).card) ∧
      ∃ cuts : List ℝ,
        cuts.SortedLT ∧
        (∀ u, u ∈ cuts ↔
          u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns d) ∧
        cuts.length ≤ 62 := by
  obtain ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    harcWitness,_hpointBound,hturnBound,_hturns⟩ :=
    small_cover_reduces_to_finite_tie_turn_model hcover hradius
  obtain ⟨cuts,hcuts,hmem,hlen⟩ := boundaryTieTurns_sorted_cuts d hinj
  have hcutlen : cuts.length ≤ 62 := by
    calc
      cuts.length ≤ (boundaryTieTurns d).ncard+2 := hlen
      _ ≤ 60+2 := Nat.add_le_add_right hturnBound 2
      _ = 62 := by norm_num
  exact ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    harcWitness,cuts,hcuts,hmem,hcutlen⟩

/-- Every positive-width boundary contact cell occurs as the owner of one of
the finitely many tie-cut gaps. Thus the arc family supplies actual cyclic
sectors, while zero-width cells remain only at cut contacts. -/
theorem small_cover_positive_arc_cells_own_gap
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0<m ∧ m≤16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧ (∀ i, inUnitDisk (d i)) ∧
      Function.Injective d ∧
      11≤(unitBoundaryCells d).card ∧ (unitBoundaryCells d).card≤15 ∧
      ∃ lo hi : Fin m → ℝ,
        (∀ i, i∈unitBoundaryCells d →
          lo i≤hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
            ∀ u, (0≤u ∧ u≤1) →
              (VoronoiCell d i (boundaryPoint u) ↔
                ∃ v∈Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u)) ∧
        (∀ i, i∈unitBoundaryCells d → -(1/10 : ℝ)≤lo i ∧ hi i≤11/10) ∧
        11≤((unitBoundaryCells d).filter (fun i => lo i<hi i)).card ∧
        ∃ cuts : List ℝ,
          cuts.SortedLT ∧
          (∀ u, u∈cuts ↔ u=0 ∨ u=1 ∨ u∈boundaryTieTurns d) ∧
          cuts.length≤62 ∧
          (∀ i, i∈unitBoundaryCells d → lo i<hi i →
            ∃ k, ∃ hk : k+1<cuts.length,
              ∀ u, u∈Set.Ioo (cuts.get ⟨k,by omega⟩)
                  (cuts.get ⟨k+1,hk⟩) → VoronoiCell d i (boundaryPoint u)) ∧
          (∀ i, i∈unitBoundaryCells d → lo i=hi i →
            ∃ u, u∈cuts ∧ VoronoiCell d i (boundaryPoint u)) := by
  obtain ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    arcWitness,cuts,hsorted,hcuts,hcutlen⟩ :=
      small_cover_reduces_to_sorted_tie_cut_model hcover hradius
  rcases arcWitness with ⟨lo,hi,harc,hband,hpositive⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hgap : ∀ i, i∈unitBoundaryCells d → lo i<hi i →
      ∃ k, ∃ hk : k+1<cuts.length,
        ∀ u, u∈Set.Ioo (cuts.get ⟨k,by omega⟩)
            (cuts.get ⟨k+1,hk⟩) → VoronoiCell d i (boundaryPoint u) := by
    intro i hib hpos
    exact boundary_positive_arc_cell_owns_indexed_gap d cuts hsorted hcuts lo hi
      hband harc hib hpos
  have hsingleton : ∀ i, i∈unitBoundaryCells d → lo i=hi i →
      ∃ u, u∈cuts ∧ VoronoiCell d i (boundaryPoint u) := by
    intro i hib hdeg
    exact boundary_zero_width_arc_cell_is_cut_contact d cuts hcuts lo hi harc hib hdeg
  exact ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    lo,hi,harc,hband,hpositive,cuts,hsorted,hcuts,hcutlen,hgap,hsingleton⟩

/-- The positive-width boundary cells of a strict counterexample inject into
the finite sorted sector list: each cell owns a consecutive tie-free gap,
and a gap has only one Voronoi owner. In particular the list contains at
least eleven distinct positive-width sectors. -/
theorem small_cover_positive_cells_have_distinct_sector_indices
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0<m ∧ m≤16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧ (∀ i, inUnitDisk (d i)) ∧
      Function.Injective d ∧
      11≤(unitBoundaryCells d).card ∧ (unitBoundaryCells d).card≤15 ∧
      ∃ lo hi : Fin m → ℝ,
        (∀ i, i∈unitBoundaryCells d →
          lo i≤hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
            ∀ u, (0≤u ∧ u≤1) →
              (VoronoiCell d i (boundaryPoint u) ↔
                ∃ v∈Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u)) ∧
        (∀ i, i∈unitBoundaryCells d → -(1/10:ℝ)≤lo i ∧ hi i≤11/10) ∧
        11≤((unitBoundaryCells d).filter (fun i => lo i<hi i)).card ∧
        ∃ cuts : List ℝ,
          cuts.SortedLT ∧
          (∀ u, u∈cuts ↔ u=0 ∨ u=1 ∨ u∈boundaryTieTurns d) ∧
          12≤cuts.length ∧ cuts.length≤62 ∧
          ∃ sector : {i : Fin m // i∈
              (unitBoundaryCells d).filter (fun i => lo i<hi i)} → Fin cuts.length,
            ∃ hnext : ∀ x, (sector x).val+1<cuts.length,
              Function.Injective sector ∧
              (∀ x u, u∈Set.Ioo (cuts.get (sector x))
                  (cuts.get ⟨(sector x).val+1,hnext x⟩) →
                VoronoiCell d x.val (boundaryPoint u)) := by
  classical
  obtain ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    lo,hi,harc,hband,hpositive,cuts,hsorted,hcuts,hcutlen,hgap,_hsingleton⟩ :=
      small_cover_positive_arc_cells_own_gap hcover hradius
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let P := (unitBoundaryCells d).filter (fun i => lo i<hi i)
  have hfind : ∀ x : {i : Fin m // i∈P},
      ∃ k, ∃ hk : k+1<cuts.length,
        ∀ u, u∈Set.Ioo (cuts.get ⟨k,by omega⟩)
            (cuts.get ⟨k+1,hk⟩) →
          VoronoiCell d x.val (boundaryPoint u) := by
    intro x
    have hx : x.val∈unitBoundaryCells d ∧ lo x.val<hi x.val := by
      have hmem := x.property
      change x.val∈(unitBoundaryCells d).filter (fun i => lo i<hi i) at hmem
      exact Finset.mem_filter.mp hmem
    exact hgap x.val hx.1 hx.2
  let sector : {i : Fin m // i∈P} → Fin cuts.length := fun x =>
    ⟨Classical.choose (hfind x), by
      obtain ⟨hk,_⟩ := Classical.choose_spec (hfind x)
      omega⟩
  have hnext : ∀ x : {i : Fin m // i∈P},
      (sector x).val+1<cuts.length := by
    intro x
    obtain ⟨hk,_⟩ := Classical.choose_spec (hfind x)
    simpa [sector] using hk
  have hsectorOwner : ∀ (x : {i : Fin m // i∈P}) u,
      u∈Set.Ioo (cuts.get (sector x))
          (cuts.get ⟨(sector x).val+1,hnext x⟩) →
        VoronoiCell d x.val (boundaryPoint u) := by
    intro x u hu
    have hspec := Classical.choose_spec (hfind x)
    obtain ⟨hk,howner⟩ := hspec
    exact howner u (by simpa [sector] using hu)
  have hsectorInj : Function.Injective sector := by
    intro x y hxy
    apply Subtype.ext
    have hyOwner : ∀ u, u∈Set.Ioo (cuts.get (sector x))
        (cuts.get ⟨(sector x).val+1,hnext x⟩) →
          VoronoiCell d y.val (boundaryPoint u) := by
      intro u hu
      have hu' : u∈Set.Ioo (cuts.get (sector y))
          (cuts.get ⟨(sector y).val+1,hnext y⟩) := by
        simpa [hxy] using hu
      exact hsectorOwner y u hu'
    exact boundary_sorted_cut_gap_owner_unique d cuts hsorted hcuts
      (sector x).val (hnext x) (hsectorOwner x) hyOwner
  have hpositiveCardFin : 11≤Fintype.card {i : Fin m // i∈P} := by
    rw [Fintype.card_coe]
    exact hpositive
  let gapIndex : {i : Fin m // i∈P} → Fin (cuts.length-1) := fun x =>
    ⟨(sector x).val, by have := hnext x; omega⟩
  have hgapIndexInj : Function.Injective gapIndex := by
    intro x y hxy
    apply hsectorInj
    have hval : (sector x).val=(sector y).val := by
      have h := congrArg Fin.val hxy
      simpa [gapIndex] using h
    apply Fin.ext
    exact hval
  have hcardBound : Fintype.card {i : Fin m // i∈P}≤cuts.length-1 :=
    by simpa using Fintype.card_le_of_injective gapIndex hgapIndexInj
  have hcutLower : 12≤cuts.length := by
    have hsectors : 11≤cuts.length-1 := hpositiveCardFin.trans hcardBound
    omega
  have hpositiveCard : 11≤((unitBoundaryCells d).filter
      (fun i => lo i<hi i)).card := hpositive
  exact ⟨m,hm,hmn,d,hd,hprivate,hunit,hinj,hBLower,hBUpper,
    lo,hi,harc,hband,hpositiveCard,
    cuts,hsorted,hcuts,hcutLower,hcutlen,sector,hnext,hsectorInj,hsectorOwner⟩

/-- Point-only boundary contacts do not create gaps in the cyclic cover. The
union of positive-width Voronoi contact arcs already covers the whole circle:
its complement is open, while every omitted point would have to belong to one
of finitely many zero-width cell contacts. -/
theorem small_cover_positive_boundary_arcs_cover_circle
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0<m ∧ m≤16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧ Function.Injective d ∧
      ∃ lo hi : Fin m → ℝ,
        (∀ i, i∈unitBoundaryCells d →
          lo i≤hi i ∧ hi i-lo i < (boundaryArcTurns : ℝ) ∧
            ∀ u, (0≤u ∧ u≤1) →
              (VoronoiCell d i (boundaryPoint u) ↔
                ∃ v∈Set.Icc (lo i) (hi i), v=u ∨ v=u+1 ∨ v+1=u)) ∧
        (∀ u, u∈Set.Icc (0:ℝ) 1 →
          ∃ i, i∈unitBoundaryCells d ∧ lo i<hi i ∧
            VoronoiCell d i (boundaryPoint u)) := by
  classical
  obtain ⟨m,hm,hmn,d,hd,hprivate,_hunit,hinj,_hBLower,_hBUpper,
    lo,hi,harc,_hband,hpositive,_cutsWitness⟩ :=
      small_cover_positive_arc_cells_own_gap hcover hradius
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let positiveTurns : Set ℝ := ⋃ i : Fin m,
    if hi : i∈unitBoundaryCells d ∧ lo i<hi i then
      boundaryCellContactTurns d i else ∅
  let zeroTurns : Set ℝ := ⋃ i : Fin m,
    if hi : i∈unitBoundaryCells d ∧ lo i=hi i then
      boundaryCellContactTurns d i else ∅
  have hpositiveClosed : IsClosed positiveTurns := by
    dsimp [positiveTurns]
    apply isClosed_iUnion_of_finite
    intro i
    by_cases hi : i∈unitBoundaryCells d ∧ lo i<hi i
    · simpa [hi] using boundaryCellContactTurns_isClosed d i
    · simp [hi]
  have hzeroCellFinite (i : Fin m) (hib : i∈unitBoundaryCells d)
      (hdeg : lo i=hi i) : (boundaryCellContactTurns d i).Finite := by
    apply (boundaryPoint_fiber_finite (boundaryPoint (lo i))).subset
    intro u hu
    have hcell : VoronoiCell d i (boundaryPoint u) := by
      simpa [boundaryCellContactTurns, Geometry.UnitDiskVoronoi.boundaryCellContactTurns,boundaryCellParamSet, Geometry.UnitDiskVoronoi.boundaryCellParamSet] using hu.2
    obtain ⟨v,hv,hshift⟩ := ((harc i hib).2.2 u hu.1).1 hcell
    rcases hv with ⟨hlo,hhi⟩
    rw [← hdeg] at hhi
    have hvEq : v=lo i := le_antisymm hhi hlo
    have hpoint : boundaryPoint u=boundaryPoint (lo i) := by
      calc
        boundaryPoint u=boundaryPoint v :=
          (boundaryPoint_eq_of_turn_shift hshift).symm
        _=boundaryPoint (lo i) := by rw [hvEq]
    exact ⟨hu.1,hpoint⟩
  have hzeroFinite : zeroTurns.Finite := by
    dsimp [zeroTurns]
    apply Set.finite_iUnion
    intro i
    by_cases hi : i∈unitBoundaryCells d ∧ lo i=hi i
    · simpa [hi] using hzeroCellFinite i hi.1 hi.2
    · simp [hi]
  have hsplit : ∀ u, u∈Set.Icc (0:ℝ) 1 →
      u∈positiveTurns ∨ u∈zeroTurns := by
    intro u hu
    obtain ⟨i,hib,hcell⟩ := boundaryCells_cover_circle d u hu
    have hturn : u∈boundaryCellContactTurns d i := ⟨hu,hcell⟩
    by_cases hpos : lo i<hi i
    · left
      dsimp [positiveTurns]
      exact Set.mem_iUnion.mpr ⟨i,by simp [hib,hpos,hturn]⟩
    · have horder := (harc i hib).1
      have hdeg : lo i=hi i := le_antisymm horder (le_of_not_gt hpos)
      right
      dsimp [zeroTurns]
      exact Set.mem_iUnion.mpr ⟨i,by simp [hib,hdeg,hturn]⟩
  have hInterior : Set.Ioo (0:ℝ) 1 ⊆ positiveTurns := by
    intro u hu
    by_contra hnot
    have huBounds : u∈Set.Icc (0:ℝ) 1 := ⟨hu.1.le,hu.2.le⟩
    have hopen : IsOpen (positiveTurnsᶜ) := hpositiveClosed.isOpen_compl
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hnot)
    let δ := min ε (min u (1-u))/2
    have hδ : 0<δ := by
      dsimp [δ]
      have hu0 : 0<u := hu.1
      have hu1 : u<1 := hu.2
      positivity
    have hδε : δ<ε := by
      dsimp [δ]
      have hε' : 0<ε := hε
      have hu0 : 0<u := hu.1
      have hu1 : u<1 := hu.2
      have hminPos : 0<min ε (min u (1-u)) := by positivity
      have hminLe : min ε (min u (1-u))≤ε := min_le_left _ _
      nlinarith
    have hδu : δ<u := by
      dsimp [δ]
      have hu0 : 0<u := hu.1
      have hu1 : u<1 := hu.2
      have hminPos : 0<min ε (min u (1-u)) := by positivity
      have hminLe : min ε (min u (1-u))≤u :=
        (min_le_right _ _).trans (min_le_left _ _)
      nlinarith
    have hδone : δ<1-u := by
      dsimp [δ]
      have hu0 : 0<u := hu.1
      have hu1 : u<1 := hu.2
      have hminPos : 0<min ε (min u (1-u)) := by positivity
      have hminLe : min ε (min u (1-u))≤1-u :=
        (min_le_right _ _).trans (min_le_right _ _)
      nlinarith
    have hinterval : Set.Ioo (u-δ) (u+δ) ⊆ zeroTurns := by
      intro x hx
      have hxBounds : x∈Set.Icc (0:ℝ) 1 := by
        constructor <;> linarith [hx.1,hx.2,hδu,hδone]
      have hxAbs : |x-u|<δ := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hxBall : x∈Metric.ball u ε := by
        rw [Metric.mem_ball,Real.dist_eq]
        exact hxAbs.trans hδε
      have hxNotPositive : x∉positiveTurns := hball hxBall
      exact (hsplit x hxBounds).resolve_left hxNotPositive
    have hIooInfinite : (Set.Ioo (u-δ) (u+δ)).Infinite :=
      Set.Ioo_infinite (by linarith [hδ])
    have hzeroInfinite : zeroTurns.Infinite := Set.Infinite.mono hinterval hIooInfinite
    exact hzeroFinite.not_infinite hzeroInfinite
  have hclosure : closure (Set.Ioo (0:ℝ) 1)⊆positiveTurns :=
    closure_minimal hInterior hpositiveClosed
  have hIccClosure : Set.Icc (0:ℝ) 1⊆closure (Set.Ioo (0:ℝ) 1) := by
    rw [← closure_Ioo (ne_of_lt (by norm_num : (0:ℝ)<1))]
  have hcoverPositive : ∀ u, u∈Set.Icc (0:ℝ) 1 → u∈positiveTurns := by
    intro u hu
    exact hclosure (hIccClosure hu)
  have hcoverData : ∀ u, u∈Set.Icc (0:ℝ) 1 →
      ∃ i, i∈unitBoundaryCells d ∧ lo i<hi i ∧
        VoronoiCell d i (boundaryPoint u) := by
    intro u hu
    have huP := hcoverPositive u hu
    have huP' : ∃ i, (i∈unitBoundaryCells d ∧ lo i<hi i) ∧
        u∈boundaryCellContactTurns d i := by
      simpa [positiveTurns] using huP
    rcases huP' with ⟨i,⟨hib,hpos⟩,hturn⟩
    exact ⟨i,hib,hpos,hturn.2⟩
  exact ⟨m,hm,hmn,d,hd,hprivate,hinj,lo,hi,harc,hcoverData⟩

/-- The sorted cuts partition a normalized strict-counterexample boundary
into finitely many open gaps, each with one constant Voronoi owner. -/
theorem small_cover_reduces_to_constant_owner_gaps
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧ Function.Injective d ∧
      11 ≤ (unitBoundaryCells d).card ∧
      (unitBoundaryCells d).card ≤ 15 ∧
      ∃ cuts : List ℝ,
        cuts.SortedLT ∧
        (∀ u, u ∈ cuts ↔
          u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns d) ∧
        cuts.length ≤ 62 ∧
        (∀ a b, a ∈ cuts → b ∈ cuts → a < b →
          (∀ x, x ∈ cuts → x ≤ a ∨ b ≤ x) →
          ∃ i, ∀ u, u ∈ Set.Ioo a b →
            VoronoiCell d i (boundaryPoint u)) := by
  obtain ⟨m,hm,hmn,d,hd,hprivate,_hunit,hinj,hBLower,hBUpper,
    _harcWitness,cuts,hsorted,hmem,hcutlen⟩ :=
      small_cover_reduces_to_sorted_tie_cut_model hcover hradius
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hgapOwner : ∀ a b, a ∈ cuts → b ∈ cuts → a < b →
      (∀ x, x ∈ cuts → x ≤ a ∨ b ≤ x) →
      ∃ i, ∀ u, u ∈ Set.Ioo a b →
        VoronoiCell d i (boundaryPoint u) := by
    intro a b ha hb hab hgap
    exact boundary_cut_gap_owner_constant d cuts hmem ha hb hab hgap
  exact ⟨m,hm,hmn,d,hd,hprivate,hinj,hBLower,hBUpper,
    cuts,hsorted,hmem,hcutlen,hgapOwner⟩

/-- Index the constant-owner sectors by consecutive entries of the sorted cut
list. This is a finite cyclic boundary decomposition with ties retained at cuts. -/
theorem small_cover_reduces_to_indexed_owner_gaps
    {centers : Fin 16 → Point} {r : ℝ}
    (hcover : covers 16 centers r) (hradius : r < radius) :
    ∃ m : ℕ, 0 < m ∧ m ≤ 16 ∧ ∃ d : Fin m → Point,
      covers m d r ∧ PrivateWitnesses d r ∧ Function.Injective d ∧
      11 ≤ (unitBoundaryCells d).card ∧
      (unitBoundaryCells d).card ≤ 15 ∧
      ∃ cuts : List ℝ,
        cuts.SortedLT ∧
        (∀ u, u ∈ cuts ↔
          u=0 ∨ u=1 ∨ u ∈ boundaryTieTurns d) ∧
        cuts.length ≤ 62 ∧
        (∀ k (hk : k+1<cuts.length),
          ∃ i, ∀ u, u ∈ Set.Ioo (cuts.get ⟨k,by omega⟩)
              (cuts.get ⟨k+1,by omega⟩) →
            VoronoiCell d i (boundaryPoint u)) ∧
        (∀ k (hk : k+1<cuts.length),
          ∃ i, VoronoiCell d i (boundaryPoint (cuts.get ⟨k,by omega⟩)) ∧
            VoronoiCell d i (boundaryPoint (cuts.get ⟨k+1,by omega⟩))) ∧
        (∀ k (hk : k+2<cuts.length),
          ∃ i j,
            (∀ u, u ∈ Set.Ioo (cuts.get ⟨k,by omega⟩)
                (cuts.get ⟨k+1,by omega⟩) →
              VoronoiCell d i (boundaryPoint u)) ∧
            (∀ u, u ∈ Set.Ioo (cuts.get ⟨k+1,by omega⟩)
                (cuts.get ⟨k+2,by omega⟩) →
              VoronoiCell d j (boundaryPoint u)) ∧
            (i=j ∨ boundaryPoint (cuts.get ⟨k+1,by omega⟩) ∈
              boundaryTiePoints d)) ∧
        (∀ u, u∈Set.Icc (0:ℝ) 1 →
          u∈cuts ∨ ∃ a b i, a∈cuts ∧ b∈cuts ∧ u∉cuts ∧ a<u ∧ u<b ∧
            (∀ x, x∈cuts → x≤a ∨ b≤x) ∧
            (∀ v, v∈Set.Ioo a b →
              VoronoiCell d i (boundaryPoint v))) ∧
        (∀ i, i∈unitBoundaryCells d →
          (∃ u, u∈cuts ∧ VoronoiCell d i (boundaryPoint u)) ∨
          ∃ a b, a∈cuts ∧ b∈cuts ∧ a<b ∧
            (∀ u, u∈Set.Ioo a b →
              VoronoiCell d i (boundaryPoint u))) := by
  obtain ⟨m,hm,hmn,d,hd,hprivate,_hunit,hinj,hBLower,hBUpper,
    _harcWitness,cuts,hsorted,hmem,hcutlen⟩ :=
      small_cover_reduces_to_sorted_tie_cut_model hcover hradius
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hgapOwner : ∀ k (hk : k+1<cuts.length),
      ∃ i, ∀ u, u ∈ Set.Ioo (cuts.get ⟨k,by omega⟩)
          (cuts.get ⟨k+1,by omega⟩) →
        VoronoiCell d i (boundaryPoint u) := by
    intro k hk
    exact boundary_sorted_cut_gap_owner d cuts hsorted hmem k hk
  have hgapTouches : ∀ k (hk : k+1<cuts.length),
      ∃ i, VoronoiCell d i (boundaryPoint (cuts.get ⟨k,by omega⟩)) ∧
        VoronoiCell d i (boundaryPoint (cuts.get ⟨k+1,by omega⟩)) := by
    intro k hk
    exact boundary_sorted_cut_gap_touches_endpoints d cuts hsorted hmem k hk
  have htransitions : ∀ k (hk : k+2<cuts.length),
      ∃ i j,
        (∀ u, u ∈ Set.Ioo (cuts.get ⟨k,by omega⟩)
            (cuts.get ⟨k+1,by omega⟩) →
          VoronoiCell d i (boundaryPoint u)) ∧
        (∀ u, u ∈ Set.Ioo (cuts.get ⟨k+1,by omega⟩)
            (cuts.get ⟨k+2,by omega⟩) →
          VoronoiCell d j (boundaryPoint u)) ∧
        (i=j ∨ boundaryPoint (cuts.get ⟨k+1,by omega⟩) ∈
          boundaryTiePoints d) := by
    intro k hk
    exact boundary_sorted_cut_owner_transition d cuts hsorted hmem k hk
  have hboundary : ∀ u, u∈Set.Icc (0:ℝ) 1 →
          u∈cuts ∨ ∃ a b i, a∈cuts ∧ b∈cuts ∧ u∉cuts ∧ a<u ∧ u<b ∧
        (∀ x, x∈cuts → x≤a ∨ b≤x) ∧
        (∀ v, v∈Set.Ioo a b →
          VoronoiCell d i (boundaryPoint v)) := by
    intro u hu
    exact boundary_turn_is_cut_or_constant_owner_gap d cuts hmem hu
  have hboundaryCells : ∀ i, i∈unitBoundaryCells d →
      (∃ u, u∈cuts ∧ VoronoiCell d i (boundaryPoint u)) ∨
      ∃ a b, a∈cuts ∧ b∈cuts ∧ a<b ∧
        (∀ u, u∈Set.Ioo a b → VoronoiCell d i (boundaryPoint u)) := by
    intro i hi
    exact boundary_cell_is_cut_contact_or_gap_owner d cuts hmem hi
  exact ⟨m,hm,hmn,d,hd,hprivate,hinj,hBLower,hBUpper,
    cuts,hsorted,hmem,hcutlen,hgapOwner,hgapTouches,htransitions,
    hboundary,hboundaryCells⟩

end DiskCovering.N16.Lower.Classification
