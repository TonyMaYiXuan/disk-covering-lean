module

public import DiskCovering.N23.Lower.Classification.R1CapCollision
public import DiskCovering.N23.Lower.Classification.NormalOwnerGrouping
public import DiskCovering.N23.Lower.Classification.NormalCapBudget
public import DiskCovering.N23.Lower.Classification.R1EarEnergy
public import DiskCovering.N23.Lower.Classification.B15ArcBlocks

@[expose] public section

/-! A B14 outer cap keeps its three original responsibility arcs.  An
interior vertex of an actual peeled fan cannot support another rim edge.
Consequently a cap whose actual base fan has two faces contains at most
one selected support owner.  The arc compression below uses the original
OO edge and the actual boundary lift, including the cap-tip arc.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open Root (U U_lt_quarter gapCap)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover}

namespace B14Ear
variable (E : D.B14Ear)
include E

omit E in
/-- Every support occurs at the start of a positive fan.  At most one
zero fan is crossed: adjacent zero fans have already been excluded from
the true support fibers. -/
theorem support_positive_fan (_E : D.B14Ear) (hq : D.outsideCentral.card=0)
    (j : Fin D.centralBoundary.size) :
    ∃ i : Fin D.centralBoundary.size,0<D.fanLength i ∧
      D.fanOwner hq i 0=D.supportOwner j := by
  let i:=finRotate D.centralBoundary.size j
  by_cases hi : D.fanLength i=0
  · let l:=finRotate D.centralBoundary.size i
    have hl : 0<D.fanLength l :=
      Nat.pos_of_ne_zero (D.no_adjacent_zero_fans hq i hi)
    have he : D.supportOwner j=D.supportOwner i := by
      have h:=(D.fan_zero_iff_support_repeat hq i).1 hi
      simpa only [i,previous,Equiv.symm_apply_apply] using h
    refine ⟨l,hl,?_⟩
    rw [D.fanOwner_first]
    simpa only [l,previous,Equiv.symm_apply_apply] using he.symm
  · refine ⟨i,Nat.pos_of_ne_zero hi,?_⟩
    rw [D.fanOwner_first]
    simp only [i,previous,Equiv.symm_apply_apply]

/-- A strictly internal fan owner is not the support of any central rim
edge.  The injection is on true noncap faces, not on repeated circle
positions or an assumed injective support map. -/
theorem internal_fan_owner_ne_support (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i+1))
    (hk0 : 0<k.val) (hklast : k.val<D.fanLength i)
    (j : Fin D.centralBoundary.size) :
    D.fanOwner hq i k≠D.supportOwner j := by
  intro he
  obtain ⟨l,hl,hlj⟩:=E.support_positive_fan hq j
  let a : Fin (D.fanLength i):=⟨k.val,hklast⟩
  let b : Fin (D.fanLength l):=⟨0,hl⟩
  have hak : a.castSucc=k := Fin.ext rfl
  have hb0 : b.castSucc=0 := Fin.ext rfl
  have hposition : E.fanPosition hq ⟨i,a⟩=E.fanPosition hq ⟨l,b⟩ := by
    apply E.owner_injective
    change E.owner (E.fanOwner hq i a.castSucc)=
      E.owner (E.fanOwner hq l b.castSucc)
    rw [E.fanOwner_label,E.fanOwner_label,hak,hb0,he,hlj]
  have h:=E.fanPosition_injective hq hposition
  have hv:=congrArg
    (fun p : Σ t : Fin D.centralBoundary.size,Fin (D.fanLength t)=>p.2.val) h
  change k.val=0 at hv
  omega

theorem tip_ne_support (hq : D.outsideCentral.card=0)
    (j : Fin D.centralBoundary.size) : E.index 1≠D.supportOwner j := by
  intro he
  have h:=E.fan_owner_not_tip hq j (Fin.last (D.fanLength j))
  rw [D.fanOwner_last,←he] at h
  exact h rfl

def basePosition (hq : D.outsideCentral.card=0) :
    Σ i : Fin D.centralBoundary.size,Fin (D.fanLength i):=
  Classical.choose (E.fanPosition_surjective hq 0)

def baseFan (hq : D.outsideCentral.card=0) : Fin D.centralBoundary.size:=
  (E.basePosition hq).1

def baseOffset (hq : D.outsideCentral.card=0) : Fin (D.fanLength (E.baseFan hq)):=
  (E.basePosition hq).2

theorem basePosition_spec (hq : D.outsideCentral.card=0) :
    E.fanOwner hq (E.baseFan hq) (E.baseOffset hq).castSucc=0 :=
  Classical.choose_spec (E.fanPosition_surjective hq 0)

theorem baseFan_bounds (hq : D.outsideCentral.card=0) :
    1≤D.fanLength (E.baseFan hq) ∧ D.fanLength (E.baseFan hq)≤2 := by
  refine ⟨?_,E.base_fanLength_le_two hq _ _ (E.basePosition_spec hq)⟩
  have h:=(E.baseOffset hq).isLt
  omega

/-- One of the two original base endpoints lies strictly inside a
two-face fan.  The alternative records which original label it is. -/
theorem base_endpoint_ne_support (hq : D.outsideCentral.card=0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i))
    (hbase : E.fanOwner hq i k.castSucc=0) (hf : 2≤D.fanLength i) :
    (∀ j,E.index 0≠D.supportOwner j) ∨
      (∀ j,E.index 2≠D.supportOwner j) := by
  have hf2 : D.fanLength i=2 :=
    Nat.le_antisymm (E.base_fanLength_le_two hq i k hbase) hf
  have hk : k.val=0 ∨ k.val=1 := by have h:=k.isLt;omega
  rcases hk with hk|hk
  · have hnext : E.fanOwner hq i k.succ=1 := by
      rw [E.fanOwner_next,hbase]
      decide
    have hlabel : D.fanOwner hq i k.succ=E.index 2 := by
      apply D.owner_injective
      rw [←E.fanOwner_label,hnext]
      change E.original (DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma 1)=E.original 2
      rw [show DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma (1 : Fin 13)=2 by decide]
    right
    intro j
    rw [←hlabel]
    exact E.internal_fan_owner_ne_support hq i k.succ (by simp [hk])
      (by simp [hk,hf2]) j
  · have hlabel : D.fanOwner hq i k.castSucc=E.index 0 := by
      apply D.owner_injective
      rw [←E.fanOwner_label,hbase]
      change E.original (DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma 0)=E.original 0
      rw [show DiskCovering.N23.Lower.Classification.PeeledFourteen.gamma (0 : Fin 13)=0 by decide]
    left
    intro j
    rw [←hlabel]
    exact E.internal_fan_owner_ne_support hq i k.castSucc (by simp [hk])
      (by simp [hk,hf2]) j

def capIndices : Finset (Fin D.B):={E.index 0,E.index 1,E.index 2}

theorem capIndices_card : E.capIndices.card=3 := by
  simp only [capIndices]
  simp [E.index_injective.ne (by decide : (0 : Fin 14)≠1),
    E.index_injective.ne (by decide : (0 : Fin 14)≠2),
    E.index_injective.ne (by decide : (1 : Fin 14)≠2)]

theorem capIndices_eq_outerIndices : E.capIndices=D.outerIndices E.cap := by
  ext j
  rw [D.mem_outerIndices,E.cap_vertices]
  simp only [capIndices,Finset.mem_insert,Finset.mem_singleton,original]
  constructor
  · rintro (rfl|rfl|rfl) <;> simp
  · rintro (h|h|h)
    · exact Or.inl (D.owner_injective h)
    · exact Or.inr (Or.inl (D.owner_injective h))
    · exact Or.inr (Or.inr (D.owner_injective h))

private theorem cap_chart_index (j : Fin 14) :
    D.ownerArcChart.index ((E.start.val+j.val : ℕ) : ℤ)=E.index j := by
  apply Fin.ext
  have h:=D.ownerArcChart.index_val ((E.start.val+j.val : ℕ) : ℤ)
  change _=(E.start.val+j.val)%14
  simp only [E.boundary] at h
  omega

private def capLift (j : ℕ) : ℝ:=
  D.ownerArcChart.lift ((E.start.val+j : ℕ) : ℤ)

private theorem capLift_gap (j : Fin 3) :
    E.capLift (j.val+1)-E.capLift j.val=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index ⟨j.val,by have h:=j.isLt;omega⟩) := by
  have hc : j.val<14 := by have h:=j.isLt;omega
  change E.capLift (j.val+1)-E.capLift j.val=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index ⟨j.val,hc⟩)
  dsimp only [capLift]
  have harg : ((E.start.val+(j.val+1) : ℕ) : ℤ)=
      ((E.start.val+j.val : ℕ) : ℤ)+1 := by push_cast;ring
  rw [harg,D.ownerArcChart.gap_eq,E.cap_chart_index ⟨j.val,hc⟩]
  dsimp only [ownerArcChart,Energy.Analytic.RadialStrictVoronoiCover.arc]
  ring

theorem capIndices_arc_short : (∑ j∈E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<1/6 := by
  have hs : (∑ j∈E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=
      (Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 0)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 1)+(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 2) := by
    simp [capIndices,E.index_injective.ne (by decide : (0 : Fin 14)≠1),
      E.index_injective.ne (by decide : (0 : Fin 14)≠2),
      E.index_injective.ne (by decide : (1 : Fin 14)≠2),add_assoc]
  have h0:=E.capLift_gap 0
  have h1:=E.capLift_gap 1
  have h2:=E.capLift_gap 2
  have hsum : (∑ j∈E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)=E.capLift 3-E.capLift 0 := by
    rw [hs]
    change E.capLift 1-E.capLift 0=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 0) at h0
    change E.capLift 2-E.capLift 1=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 1) at h1
    change E.capLift 3-E.capLift 2=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (E.index 2) at h2
    linarith
  have hδ0 : 0≤E.capLift 3-E.capLift 0 := by
    rw [←hsum]
    exact Finset.sum_nonneg (fun j _=>((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) j).le)
  have hδhalf : E.capLift 3-E.capLift 0<1/2 := by
    have ha:=D.arc_lt_gapCap (E.index 0)
    have hb:=D.arc_lt_gapCap (E.index 1)
    have hc:=D.arc_lt_gapCap (E.index 2)
    rw [hs] at hsum
    norm_num [gapCap] at ha hb hc
    linarith
  have hleft : boundaryPoint (E.capLift 0)=D.ownerArcChart.point (E.index 0) := by
    change boundaryPoint (D.ownerArcChart.lift ((E.start.val+0 : ℕ) : ℤ))=_
    rw [←D.ownerArcChart.anchors]
    change D.ownerArcChart.point (D.ownerArcChart.index ((E.start.val+(0 : Fin 14).val : ℕ) : ℤ))=_
    rw [E.cap_chart_index 0]
  have hright : boundaryPoint (E.capLift 3)=
      D.ownerArcChart.point (finRotate D.B (E.index 2)) := by
    change boundaryPoint (D.ownerArcChart.lift ((E.start.val+3 : ℕ) : ℤ))=_
    rw [←D.ownerArcChart.anchors]
    change D.ownerArcChart.point (D.ownerArcChart.index ((E.start.val+(3 : Fin 14).val : ℕ) : ℤ))=_
    rw [E.cap_chart_index 3]
    exact congrArg D.ownerArcChart.point (E.index_next 2)
  have ha : length (vsub (boundaryPoint (E.capLift 0))
      (D.ownerArcPoint (D.center (E.original 0))))≤D.rho := by
    rw [hleft,D.ownerArcChart_point,D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg (D.anchor_rods (E.index 0)).1
  have hb : length (vsub (boundaryPoint (E.capLift 3))
      (D.ownerArcPoint (D.center (E.original 2))))≤D.rho := by
    rw [hright,D.ownerArcChart_point_next,D.ownerArcPoint_distance]
    exact length_le_of_sq_le D.radius_nonneg
      (cell_distance_le D.covering (D.boundary.switch_cells (E.index 2)).1)
  have hmid : length (vsub (D.ownerArcPoint (D.center (E.original 0)))
      (D.ownerArcPoint (D.center (E.original 2))))≤2*D.rho := by
    rw [D.ownerArcPoint_distance]
    exact D.face_edge_length E.cap (by rw [E.cap_vertices];simp)
      (by rw [E.cap_vertices];simp)
  have hrod : length (vsub (boundaryPoint (E.capLift 0))
      (boundaryPoint (E.capLift 3)))≤4*D.rho := by
    have h₁:=length_vsub_triangle (boundaryPoint (E.capLift 0))
      (D.ownerArcPoint (D.center (E.original 0))) (boundaryPoint (E.capLift 3))
    have h₂:=length_vsub_triangle (D.ownerArcPoint (D.center (E.original 0)))
      (D.ownerArcPoint (D.center (E.original 2))) (boundaryPoint (E.capLift 3))
    rw [length_vsub_swap (D.ownerArcPoint (D.center (E.original 2)))
      (boundaryPoint (E.capLift 3))] at h₂
    linarith
  rw [hsum]
  apply DiskCovering.Geometry.FiniteComplex.FiniteRodArc.shortArc_of_rod_length 4 U (1/6) D.rho
    (E.capLift 0) (E.capLift 3) (by norm_num) (by norm_num)
    D.rho_lt.le hδ0 (by linarith) (by linarith) (by simpa using hrod)
  rw [show Real.pi*(1/6)=Real.pi/6 by ring,Real.sin_pi_div_six]
  nlinarith [U_lt_quarter]

end B14Ear

namespace OriginEarStar
variable (D) (S : OriginStar D)

theorem b14_tip_not_selected (E : D.B14Ear) (hz : ShellNeighbors D S)
    (hq : D.outsideCentral.card=0) :
    E.index 1∉selectedUsedOwners D S hz := by
  intro h
  obtain ⟨c,_,hc⟩:=Finset.mem_image.mp h
  exact E.tip_ne_support hq (chargeEdge D S hz c) hc.symm

/-- The cap-tip owner and one actual base-endpoint owner are absent from
the selected set.  This assertion allows arbitrary repeated supports. -/
theorem b14_cap_selected_le_one (E : D.B14Ear) (hz : ShellNeighbors D S)
    (hq : D.outsideCentral.card=0) (i : Fin D.centralBoundary.size)
    (k : Fin (D.fanLength i)) (hbase : E.fanOwner hq i k.castSucc=0)
    (hf : 2≤D.fanLength i) :
    (E.capIndices∩selectedUsedOwners D S hz).card≤1 := by
  have ht:=b14_tip_not_selected D S E hz hq
  have hn (j : Fin 14) (h : ∀ l,E.index j≠D.supportOwner l) :
      E.index j∉selectedUsedOwners D S hz := by
    intro hj
    obtain ⟨c,_,hc⟩:=Finset.mem_image.mp hj
    exact h (chargeEdge D S hz c) hc.symm
  rcases E.base_endpoint_ne_support hq i k hbase hf with h0|h2
  · have h0':=hn 0 h0
    have hsub : E.capIndices∩selectedUsedOwners D S hz⊆{E.index 2} := by
      intro j hj
      obtain ⟨hcap,hused⟩:=Finset.mem_inter.mp hj
      rcases (show j=E.index 0 ∨ j=E.index 1 ∨ j=E.index 2 by
        simpa only [DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B14Ear.capIndices,Finset.mem_insert,Finset.mem_singleton] using hcap)
        with rfl|rfl|rfl
      · exact (h0' hused).elim
      · exact (ht hused).elim
      · exact Finset.mem_singleton_self _
    exact (Finset.card_le_card hsub).trans (by simp)
  · have h2':=hn 2 h2
    have hsub : E.capIndices∩selectedUsedOwners D S hz⊆{E.index 0} := by
      intro j hj
      obtain ⟨hcap,hused⟩:=Finset.mem_inter.mp hj
      rcases (show j=E.index 0 ∨ j=E.index 1 ∨ j=E.index 2 by
        simpa only [DiskCovering.N23.Lower.Classification.StrictVoronoiCover.B14Ear.capIndices,Finset.mem_insert,Finset.mem_singleton] using hcap)
        with rfl|rfl|rfl
      · exact Finset.mem_singleton_self _
      · exact (ht hused).elim
      · exact (h2' hused).elim
    exact (Finset.card_le_card hsub).trans (by simp)

theorem b14_baseFan_cap_selected_le_one (E : D.B14Ear)
    (hz : ShellNeighbors D S) (hq : D.outsideCentral.card=0)
    (hf : 2≤D.fanLength (E.baseFan hq)) :
    (E.capIndices∩selectedUsedOwners D S hz).card≤1 :=
  b14_cap_selected_le_one D S E hz hq _ _ (E.basePosition_spec hq) hf

theorem b14NormalGrouping (hB : D.B=14) (hz : ShellNeighbors D S)
    (hq : D.outsideCentral.card=0) (hp : Fintype.card (PatchFace D S)=0) :
    NormalOwnerGrouping.Data D S := {
  shell_neighbors:=hz
  no_patch:=hp
  collision:=normalPair_of_collision_b14 D S hz hB hq }

theorem b14NormalGrouping_cap (E : D.B14Ear) (hz : ShellNeighbors D S)
    (hq : D.outsideCentral.card=0) (hp : Fintype.card (PatchFace D S)=0)
    (hf : 2≤D.fanLength (E.baseFan hq)) :
    E.capIndices.card=3 ∧ (∑ j∈E.capIndices,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)≤1/6 ∧
      (E.capIndices∩(b14NormalGrouping D S E.boundary hz hq hp).usedOwners).card≤1 :=
  ⟨E.capIndices_card,E.capIndices_arc_short.le,
    b14_baseFan_cap_selected_le_one D S E hz hq hf⟩

/-- Six ordinary normal packets and one actual repeated-normal packet
cannot coexist with a two-face cap-base fan.  All seven selected arcs
are distinct owner arcs; the cap-tip arc is retained in the compression.
-/
theorem r1_one_collision_cap_impossible (E : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hfull : Fintype.card (Charge D S)=8)
    (hp : Fintype.card (PatchFace D S)=0)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    (hf : 2≤D.fanLength (E.baseFan hq)) : False := by
  let G:=b14NormalGrouping D S E.boundary (single_deep_shell_neighbors D S hz) hq hp
  have hn : G.normalCount=8 := by
    have h:=charge_card D S
    rw [hp,hfull] at h
    change Fintype.card (NormalFace D S)=8
    omega
  have hfull' : Fintype.card (Charge D S)=D.centralBoundary.size := by
    rw [hfull,D.centralBoundary_size,hs]
  have hd : G.repeatCount=1 := by
    change (selectedRepeatedOwners D S G.shell_neighbors).card=1
    rw [NormalOwnerGrouping.complete_repeated_card D S G.shell_neighbors hfull',hr]
  have hpair : Fintype.card G.PairOwner=1 := G.pair_type_count.trans hd
  have hsingle : Fintype.card G.SingleOwner=6 := by
    have h:=G.single_pair_count
    rw [hn,hpair] at h
    omega
  have hused : G.usedOwners.card=7 := by
    have h:=G.used_count
    rw [hn,hd] at h
    omega
  have hcap : (G.usedOwners∩E.capIndices).card≤1 := by
    rw [Finset.inter_comm]
    exact b14_baseFan_cap_selected_le_one D S E G.shell_neighbors hq hf
  rcases G.cap_budget_cases E.capIndices E.capIndices_card hcap E.capIndices_arc_short.le
    with h|h|h
  all_goals
    simp only [NormalOwnerGrouping.Data.emptyCapBudget,
      NormalOwnerGrouping.Data.singleCapBudget,NormalOwnerGrouping.Data.pairCapBudget,
      NormalOwnerGrouping.Data.baseCost,hsingle,hpair,hused,E.boundary] at h
    norm_num [DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CE,DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.CH,
      DiskCovering.N23.Lower.Geometry.RepeatedNormalPriceInput.eta,gapCap] at h

include S in
/-- The same exclusion stated using the actual deep-site degree.  The
complete eight-normal-face star is derived from its true face census.
-/
theorem r1_eight_wheel_one_collision_cap_impossible (E : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8)
    (hr : D.centralAngularCycle.repeatedOwners.card=1)
    (hf : 2≤D.fanLength (E.baseFan hq)) : False := by
  have hn : Fintype.card (Face D S)=8 := by
    rw [←r1_rootDegree_eq_star D S hz,hd]
  have hc:=charge_count D S (single_deep_shell_neighbors D S hz)
  rw [hs] at hc
  have hsum:=Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hsum
  have he:=charge_card D S
  have hp : Fintype.card (PatchFace D S)=0 := by omega
  have hfull : Fintype.card (Charge D S)=8 := by omega
  exact r1_one_collision_cap_impossible D S E hs hz hq hfull hp hr hf

include S in
/-- In the remaining actual one-cap, one-repeat full-wheel branch, the
unique base fan has one face.  This is a reduction of R1, not a closure
of the still-remaining one-face branch. -/
theorem r1_one_collision_baseFan_one (E : D.B14Ear)
    (hs : D.centralShell.card=8) (hz : D.centralDeep.card=1)
    (hq : D.outsideCentral.card=0) (hd : D.rootDegree=8)
    (hr : D.centralAngularCycle.repeatedOwners.card=1) :
    D.fanLength (E.baseFan hq)=1 := by
  have h:=E.baseFan_bounds hq
  by_contra hn
  exact r1_eight_wheel_one_collision_cap_impossible D S E hs hz hq hd hr (by omega)

end OriginEarStar
end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
