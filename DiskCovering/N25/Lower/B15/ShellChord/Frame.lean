module

public import DiskCovering.N25.Lower.B15.ShellChord.OwnerCount
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

/-! The eight actual rim edges, their exterior Voronoi triangles and the
shared responsibility arcs. No vertex in the interior of the rim is selected. -/

namespace DiskCovering.N25.Lower.B15.ShellChord
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi Classification.B16CandidateSource
open scoped BigOperators
noncomputable section
open scoped Classical

structure Frame {ρ : ℝ} (C : Prepared25 ρ) where
  size : C.centralBoundary.size=8
  boundary_count : C.boundary.count=15
  shift : Fin 8
  reversed : Bool

namespace Frame

variable {ρ : ℝ} {C : Prepared25 ρ} (P : Frame C)

def index (i : Fin 8) : Fin C.centralBoundary.size := Fin.cast P.size.symm i

include P in
theorem shell_card : C.centralShell.card=8 := C.centralBoundary.size_eq_shell_card.symm.trans P.size

private theorem index_next (i : Fin 8) : P.index (nextShell i)=finRotate C.centralBoundary.size (P.index i) := by
  apply Fin.ext
  simp only [index,nextShell,Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,P.size]

def shellIndex (i : Fin 8) : Fin 8 :=
  ⟨Classification.B16CoreModel.turnVertex P.shift.val P.reversed i.val,by
    cases hr : P.reversed <;> simp [Classification.B16CoreModel.turnVertex,i.isLt] <;> omega⟩

def edgeStart (i : Fin 8) : Fin 8 :=
  if P.reversed then P.shellIndex (nextShell i) else P.shellIndex i

private theorem reverse_next (hr : P.reversed=true) (i : Fin 8) :
    nextShell (P.shellIndex (nextShell i))=P.shellIndex i := by
  apply Fin.ext
  have hs := P.shift.isLt
  have hi := i.isLt
  have hn := (nextShell i).isLt
  simp only [shellIndex,Classification.B16CoreModel.turnVertex,hr,ite_true,Fin.val_mk,nextShell]
  split_ifs <;> omega

private theorem forward_next (hr : P.reversed=false) (i : Fin 8) :
    nextShell (P.shellIndex i)=P.shellIndex (nextShell i) := by
  apply Fin.ext
  have hs := P.shift.isLt
  have hi := i.isLt
  have hn := (nextShell i).isLt
  simp only [shellIndex,Classification.B16CoreModel.turnVertex,hr,Bool.false_eq_true,ite_false,Fin.val_mk,nextShell]
  split_ifs <;> omega

noncomputable def shell (i : Fin 8) : Fin C.m :=
  C.centralBoundary.vertex (P.index (P.shellIndex i))

noncomputable def ownerIndex (i : Fin 8) : Fin C.boundary.count :=
  C.centralSupporter C.centralBoundary (P.index (P.edgeStart i))

noncomputable def outside (i : Fin 8) : VoronoiFace C.center :=
  C.centralBoundary.outsideFace (P.index (P.edgeStart i))

/-- This is the mask of the original supporters in the very same dihedral
frame. Equal adjacent owners correspond to one shared responsibility arc. -/
noncomputable def repeats : Finset (Fin 8) :=
  Finset.univ.filter (fun i => P.ownerIndex (previousShell i)=P.ownerIndex i)

theorem mem_repeats (i : Fin 8) :
    i∈P.repeats ↔ C.boundary.owner (P.ownerIndex (previousShell i)) =
      C.boundary.owner (P.ownerIndex i) := by
  simp only [repeats,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨congrArg C.boundary.owner, fun h => C.boundary.owner_injective h⟩

theorem outside_vertices (i : Fin 8) :
    (P.outside i).val =
      {P.shell i,P.shell (nextShell i),C.boundary.owner (P.ownerIndex i)} := by
  rw [outside,C.centralBoundary.outside_vertices,ownerIndex,C.centralSupporter_owner]
  rw [←P.index_next]
  cases hr : P.reversed with
  | false =>
    simp only [edgeStart,hr,Bool.false_eq_true,ite_false,P.forward_next hr,shell]
  | true =>
    simp only [edgeStart,hr,ite_true,P.reverse_next hr,shell]
    exact Finset.insert_comm _ _ _

theorem originalRods (i : Fin 8) :
    sqDist (P.outside i).witness (C.center (P.shell i)) ≤ ρ^2 ∧
    sqDist (P.outside i).witness (C.center (P.shell (nextShell i))) ≤ ρ^2 ∧
    sqDist (P.outside i).witness (C.center (C.boundary.owner (P.ownerIndex i))) ≤ ρ^2 := by
  have rod (v : Fin C.m) (hv : v∈(P.outside i).val) :=
    (DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (P.outside i)) C.cover C.general_position.no_three hv
  exact ⟨rod _ (by rw [P.outside_vertices]; simp),
    rod _ (by rw [P.outside_vertices]; simp),rod _ (by rw [P.outside_vertices]; simp)⟩

/-- Both signed halfsteps are evaluated at the same OSS witness, including
when the chosen catalogue frame reverses the actual shell order. -/
theorem halfsteps_eq (i : Fin 8) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (P.outside i).witness +
      DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell (nextShell i))) =
        DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))) := by
  exact DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_turn_add C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq (P.ownerIndex i) (P.outside i)
    (by rw [P.outside_vertices]; simp) _ _
    (by rw [P.outside_vertices]; simp) (by rw [P.outside_vertices]; simp)

theorem halfstep_cap (i : Fin 8) {v : Fin C.m} (hv : v∈(P.outside i).val) :
    |DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center v)| ≤
      DiskCovering.Energy.SupportCapacity.F Residual.Capacity.upper ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i))/2 := by
  rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
  exact DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_half_F C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq (P.ownerIndex i)
    (P.outside i) (by rw [P.outside_vertices]; simp) v hv

theorem shell_far (i : Fin 8) {v : Fin C.m} (hv : v∈(P.outside i).val) :
    Residual.Capacity.upper < length (C.center v) := by
  let U := Residual.Capacity.upper
  let a := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i)
  have hphys := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C) (P.ownerIndex i)
  have ht : 3<DiskCovering.Energy.SupportCapacity.radialT U a :=
    (DiskCovering.Energy.SupportCapacity.radial_bounds Residual.Capacity.upper_pos Residual.Capacity.upper_sq hphys).2.2.2.2
  have hlow : U*(DiskCovering.Energy.SupportCapacity.radialT U a-2)≤length (C.center v) :=
    DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_face_center_radial C.boundary
      (Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos C.general_position.no_three
      (P.ownerIndex i) (P.outside i) (by rw [P.outside_vertices]; simp) v hv
  change U<_
  nlinarith only [hlow,mul_pos (show 0<U from Residual.Capacity.upper_pos)
    (show 0<DiskCovering.Energy.SupportCapacity.radialT U a-3 by linarith)]

private theorem reverse_turn (i : Fin 8) :
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))) =
      -DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell (nextShell i))) (C.center (P.shell i)) := by
  have member₁ : P.shell i∈(P.outside i).val := by rw [P.outside_vertices]; simp
  have member₂ : P.shell (nextShell i)∈(P.outside i).val := by rw [P.outside_vertices]; simp
  exact DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_common_witness Residual.Capacity.upper_pos.le
    (P.shell_far i member₁) (P.shell_far i member₂)
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (P.outside i)) (Classification.CapacityGeometry.cover_upper C) C.general_position.no_three member₁)
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod (P.outside i)) (Classification.CapacityGeometry.cover_upper C) C.general_position.no_three member₂)

private theorem edgeStart_injective : Function.Injective P.edgeStart := by
  intro i j he
  have hv := congrArg Fin.val he
  have hi := i.isLt
  have hj := j.isLt
  have hs := P.shift.isLt
  have hni := (nextShell i).isLt
  have hnj := (nextShell j).isLt
  apply Fin.ext
  cases hr : P.reversed <;>
    simp only [edgeStart,shellIndex,Classification.B16CoreModel.turnVertex,hr,Bool.false_eq_true,
      ite_false,ite_true,Fin.val_mk,nextShell] at hv <;>
    split_ifs at hv <;> omega

/-- The signed halfsteps in every transported row wind exactly once. -/
theorem winding_one :
    (∑ i : Fin 8, (if P.reversed then (-1:ℝ) else 1) *
      (DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (P.outside i).witness +
        DiskCovering.Geometry.Basic.SignedAngle.turn (P.outside i).witness (C.center (P.shell (nextShell i)))))=1 := by
  let raw := fun j : Fin C.centralBoundary.size =>
    DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (C.centralBoundary.vertex j))
      (C.center (C.centralBoundary.vertex (finRotate C.centralBoundary.size j)))
  let σ : Fin 8 ≃ Fin 8 := Equiv.ofBijective P.edgeStart
    ⟨P.edgeStart_injective,Finite.surjective_of_injective P.edgeStart_injective⟩
  let e : Fin 8 ≃ Fin C.centralBoundary.size :=
    σ.trans (finCongr (P.size).symm)
  calc
    _ = ∑ i : Fin 8, raw (e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [P.halfsteps_eq]
      change _ = raw (P.index (P.edgeStart i))
      dsimp only [raw]
      rw [←P.index_next]
      cases hr : P.reversed with
      | false =>
        simp only [hr,Bool.false_eq_true,ite_false,one_mul,edgeStart,P.forward_next hr,shell]
      | true =>
        have ha := P.reverse_turn i
        simp only [hr,ite_true,neg_one_mul,edgeStart,P.reverse_next hr]
        change -DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))) =
          DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell (nextShell i))) (C.center (P.shell i))
        linarith
    _ = ∑ j : Fin C.centralBoundary.size, raw j := Equiv.sum_comp e raw
    _ = 1 := C.centralBoundary_turn_one

theorem shell_injective : Function.Injective P.shell := by
  intro i j he
  have hv := congrArg Fin.val (C.centralBoundary.vertex.injective he)
  have hi := i.isLt
  have hj := j.isLt
  have hs := P.shift.isLt
  apply Fin.ext
  cases hr : P.reversed <;>
    simp only [Frame.index,shellIndex,Classification.B16CoreModel.turnVertex,hr,hi,hj,
      Fin.val_cast,ite_eq_left,Bool.false_eq_true,ite_false] at hv <;> omega

noncomputable def usedOwners : Finset (Fin C.boundary.count) :=
  Finset.univ.image P.ownerIndex

noncomputable def fiber (o : Fin C.boundary.count) : Finset (Fin 8) :=
  Finset.univ.filter fun i => P.ownerIndex i=o

private theorem mem_fiber {o : Fin C.boundary.count} {i : Fin 8} :
    i∈P.fiber o ↔ P.ownerIndex i=o := by simp [fiber]

theorem owner_adj (i : Fin 8) {k : Fin 8} (hk : k=i ∨ k=nextShell i) :
    VoronoiAdjacent C.center (C.boundary.owner (P.ownerIndex i)) (P.shell k) := by
  have hn : C.boundary.owner (P.ownerIndex i) ≠ P.shell k := by
    intro hh
    have hin := (Finset.mem_inter.mp (C.centralBoundary.vertex_mem (P.index (P.shellIndex k)))).1
    have hmem : P.shell k ∈ unitBoundaryCells C.center := by
      rw [← hh]; exact C.boundary.owner_boundary _
    exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (C.centralCutData.interior hin)) hmem
  have ho : C.boundary.owner (P.ownerIndex i)∈(P.outside i).val := by
    rw [P.outside_vertices]; simp
  have hp : P.shell k∈(P.outside i).val := by
    rw [P.outside_vertices]
    rcases hk with rfl | rfl <;> simp
  exact ⟨hn,(P.outside i).witness,
    (P.outside i).witness_mem C.general_position.no_three _ ho,
    (P.outside i).witness_mem C.general_position.no_three _ hp⟩

private theorem next_ne (i : Fin 8) : i≠nextShell i := by
  intro h
  have hh := congrArg Fin.val h
  change i.val=(i.val+1)%8 at hh
  have := i.isLt
  omega

private theorem edges_touch {i j : Fin 8} (h : P.ownerIndex i=P.ownerIndex j) :
    i=j ∨ i=nextShell j ∨ nextShell i=j := by
  classical
  by_contra hn
  push Not at hn
  let N := C.centralShell.filter (VoronoiAdjacent C.center (C.boundary.owner (P.ownerIndex i)))
  have hq := C.block_outer_neighbor_quota C.centralCutData
    ((C.boundary.owner_range (C.boundary.owner (P.ownerIndex i))).2 ⟨_,rfl⟩)
  change N.card+5≤C.centralShell.card at hq
  rw [P.shell_card] at hq
  have side (j : Fin 8) (hj : P.ownerIndex i=P.ownerIndex j) (t : Fin 8)
      (ht : t=j ∨ t=nextShell j) : P.shell t ∈ N :=
    Finset.mem_filter.mpr ⟨C.centralBoundary.vertex_mem _,by rw [hj]; exact P.owner_adj j ht⟩
  let I : Finset (Fin 8) := {i,nextShell i,j,nextShell j}
  have sub : I.image P.shell ⊆ N := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with hti | htn | htj | htnj
    · rw [hti]; exact side i rfl _ (Or.inl rfl)
    · rw [htn]; exact side i rfl _ (Or.inr rfl)
    · rw [htj]; exact side j h _ (Or.inl rfl)
    · rw [htnj]; exact side j h _ (Or.inr rfl)
  have hnn : nextShell i≠nextShell j := by
    intro hh
    have hv := congrArg Fin.val hh
    apply hn.1
    apply Fin.ext
    change (i.val+1)%8=(j.val+1)%8 at hv
    have := i.isLt
    have := j.isLt
    omega
  have hc : I.card=4 := by
    simp [I,Finset.card_insert_of_notMem,next_ne,hn.1,hn.2.1,hn.2.2,hnn]
  have hl := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ P.shell_injective,hc] at hl
  omega

/-- An actual owner has either one shell edge or two consecutive shell edges.
This uses the actual outer-neighbor quota on the eight original shell sites. -/
theorem fiber_shape {o : Fin C.boundary.count} (ho : o∈P.usedOwners) :
    ∃ i : Fin 8, P.fiber o={i} ∨ P.fiber o={i,nextShell i} := by
  classical
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ho
  by_cases single : ∀ j∈P.fiber o,j=i
  · refine ⟨i,Or.inl ?_⟩
    ext j
    constructor
    · intro hj
      exact Finset.mem_singleton.mpr (single j hj)
    · intro hj
      rw [Finset.mem_singleton.mp hj]
      exact P.mem_fiber.mpr hi
  push Not at single
  obtain ⟨j,hj,hji⟩ := single
  have hj' := P.mem_fiber.mp hj
  obtain ⟨a,ha,hb⟩ : ∃ a, P.ownerIndex a=o ∧ P.ownerIndex (nextShell a)=o := by
    rcases P.edges_touch (hi.trans hj'.symm) with he | he | he
    · exact (hji he.symm).elim
    · exact ⟨j,hj',he ▸ hi⟩
    · exact ⟨i,hi,he.symm ▸ hj'⟩
  refine ⟨a,Or.inr ?_⟩
  ext k
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hk
    have hk' := P.mem_fiber.mp hk
    have h1 := P.edges_touch (hk'.trans ha.symm)
    have h2 := P.edges_touch (hk'.trans hb.symm)
    simp only [Fin.ext_iff,nextShell,Fin.val_mk] at h1 h2 ⊢
    have := a.isLt
    have := k.isLt
    omega
  · rintro (rfl | rfl)
    · exact P.mem_fiber.mpr ha
    · exact P.mem_fiber.mpr hb

private theorem sum_fibers (v : Fin 8 → ℝ) :
    (∑ o∈P.usedOwners,∑ i∈P.fiber o,v i)=∑ i,v i := by
  classical
  simp only [fiber,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hmem : P.ownerIndex i∈P.usedOwners := Finset.mem_image.mpr ⟨i,hi,rfl⟩
  simp [hmem]

/-- Every re-rooted shell retains all original supporters. -/

theorem owner_count : 7≤P.usedOwners.card := by
  have raw := DiskCovering.N25.Lower.B15.ShellChord.seven C C.centralBoundary P.size P.boundary_count
  have hu : P.usedOwners=DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.supports (support C C.centralBoundary P.size) := by
    ext v
    constructor
    · rintro hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (P.edgeStart j))
    · rintro hv
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨i,hi⟩ := Finite.surjective_of_injective P.edgeStart_injective j
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg (support C C.centralBoundary P.size) hi⟩
  rwa [hu]

private theorem previous_next (i : Fin 8) : previousShell (nextShell i)=i := by
  apply Fin.ext
  have := i.isLt
  change ((i.val+1)%8+7)%8=i.val
  omega

private theorem previous_distinct (i : Fin 8) :
    previousShell i≠i ∧ previousShell i≠nextShell i := by
  have := i.isLt
  constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
    dsimp only [previousShell, nextShell, Fin.val_mk] at hv <;> omega

theorem repeat_index (i : Fin 8) :
    i∈P.repeats ↔ P.ownerIndex (previousShell i)=P.ownerIndex i := by simp [repeats]

/-- Precisely one marked shell vertex is lost for every merged pair of
edge supporters. The counting identity is on the original physical fibers. -/
theorem repeats_add_used : P.repeats.card+P.usedOwners.card=8 := by
  classical
  let mark : Fin 8 → ℝ := fun i => if i∈P.repeats then 1 else 0
  have localSum (o) (ho : o∈P.usedOwners) :
      (∑ j∈P.fiber o,mark j)+1=((P.fiber o).card : ℝ) := by
    obtain ⟨i,hs⟩ := P.fiber_shape ho
    have hm : i∈P.fiber o := by rcases hs with H | H <;> rw [H] <;> simp
    have hr : i∉P.repeats := by
      intro hi
      have hh : previousShell i∈P.fiber o :=
        P.mem_fiber.mpr (((P.repeat_index i).mp hi).trans (P.mem_fiber.mp hm))
      rcases hs with H | H
      · rw [H,Finset.mem_singleton] at hh
        exact (previous_distinct i).1 hh
      · rw [H,Finset.mem_insert,Finset.mem_singleton] at hh
        exact hh.elim (previous_distinct i).1 (previous_distinct i).2
    rcases hs with H | H
    · simp [H,mark,hr]
    · have hn : nextShell i∈P.fiber o := by rw [H]; simp
      have hnrep : nextShell i∈P.repeats := by
        apply (P.repeat_index _).mpr
        rw [previous_next]
        exact (P.mem_fiber.mp hm).trans (P.mem_fiber.mp hn).symm
      simp [H,mark,hr,hnrep,Finset.sum_pair (next_ne i),Finset.card_pair (next_ne i)]
      norm_num
  have all := Finset.sum_congr (s₁:=P.usedOwners) rfl localSum
  have hc : (∑ o∈P.usedOwners,((P.fiber o).card : ℝ))=8 := by
    simpa using P.sum_fibers (fun _ => (1:ℝ))
  have marks : (∑ i:Fin 8,mark i)=(P.repeats.card : ℝ) := by
    change (∑ i:Fin 8,if i∈P.repeats then (1:ℝ) else 0)=_
    rw [←Finset.sum_filter]
    simp
  rw [hc,Finset.sum_add_distrib,P.sum_fibers,marks] at all
  have hreal : (P.repeats.card : ℝ)+(P.usedOwners.card : ℝ)=8 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using all
  exact_mod_cast hreal

/-- A pair of different shell edges has one owner only across their
common marked vertex. This identifies every repeated arc in the LP. -/
theorem owner_eq_iff (i j : Fin 8) :
    P.ownerIndex i=P.ownerIndex j ↔ i=j ∨
      (j=nextShell i ∧ j∈P.repeats) ∨ (i=nextShell j ∧ i∈P.repeats) := by
  constructor
  · intro h
    rcases P.edges_touch h with he | he | he
    · exact Or.inl he
    · right; right
      refine ⟨he,(P.repeat_index _).mpr ?_⟩
      have hp : previousShell i=j := by rw [he,previous_next]
      rw [hp]
      exact h.symm
    · right; left
      refine ⟨he.symm,(P.repeat_index _).mpr ?_⟩
      have hp : previousShell j=i := by rw [←he,previous_next]
      rw [hp]
      exact h
  · rintro (rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    · rfl
    · simpa only [previous_next] using (P.repeat_index _).mp h
    · simpa only [previous_next] using ((P.repeat_index _).mp h).symm

/-- Only the all-distinct and one-adjacent-pair masks survive on the
actual cycle. All remaining coordinate rows can read this same mask. -/
theorem mask_alternatives : P.repeats=∅ ∨ ∃ i : Fin 8,P.repeats={i} := by
  have h := P.repeats_add_used
  have hu := P.owner_count
  by_cases he : P.repeats.card=0
  · exact Or.inl (Finset.card_eq_zero.mp he)
  · exact Or.inr (Finset.card_eq_one.mp (show P.repeats.card=1 by omega))

/-- Shell labels change by one common dihedral map. The hub is fixed. -/
noncomputable def representatives : Finset (Fin 8) := Finset.univ \ P.repeats

theorem representatives_injective :
    Set.InjOn P.ownerIndex ↑P.representatives := by
  classical
  intro i hi j hj he
  rcases (P.owner_eq_iff i j).mp he with h | ⟨_,h⟩ | ⟨_,h⟩
  · exact h
  · exact ((Finset.mem_sdiff.mp hj).2 h).elim
  · exact ((Finset.mem_sdiff.mp hi).2 h).elim

theorem representative_image : P.representatives.image P.ownerIndex=P.usedOwners := by
  classical
  apply Finset.Subset.antisymm
  · intro o ho
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · intro o ho
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
    by_cases hi : i∈P.repeats
    · have hp : previousShell i∉P.repeats := by
        intro hr
        rcases P.mask_alternatives with empty | ⟨j,one⟩
        · simp [empty] at hi
        · have hi' : i=j := Finset.mem_singleton.mp (one ▸ hi)
          have hp' : previousShell i=j := Finset.mem_singleton.mp (one ▸ hr)
          exact (previous_distinct i).1 (hp'.trans hi'.symm)
      exact Finset.mem_image.mpr ⟨previousShell i,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hp⟩,(P.repeat_index i).mp hi⟩
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩

/-- This is row zero of every halfstep certificate. The exact same
physical edge representatives are used in the singleton or the double case. -/
theorem original_arc_budget :
    1-((C.boundary.count : ℝ)-(P.representatives.card : ℝ))*(768676/10000000) ≤
      ∑ i∈P.representatives,(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i) := by
  classical
  have h := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower C.boundary P.usedOwners (A:=(768676/10000000:ℝ))) (fun i _ => by
    have hp := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (Classification.CapacityGeometry.radius_lt_half C)
      (Classification.CapacityGeometry.cover_upper C) i
    have hmax := Residual.CentralSevenCapacity.maxArc_le
    norm_num [Residual.CapacityWheel.arcCap, Classification.AngularCaps.cap] at hmax ⊢
    exact hp.2.trans hmax)
  rw [←P.representative_image,Finset.card_image_iff.mpr P.representatives_injective,
    Finset.sum_image P.representatives_injective] at h
  exact h

theorem representative_arc_budget :
    1-(16-(P.representatives.card : ℝ))*(768676/10000000) ≤
      ∑ i∈P.representatives,(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (P.ownerIndex i) := by
  have hmax : C.boundary.count≤16 := by rw [P.boundary_count]; decide
  have hb : (C.boundary.count : ℝ)≤16 := by exact_mod_cast hmax
  linarith only [P.original_arc_budget,hb]

end Frame
end
end DiskCovering.N25.Lower.B15.ShellChord
