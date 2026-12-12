module

public import DiskCovering.N27.Lower.Residual.FramedSourceExclusion
public import DiskCovering.Geometry.Wheel.TwoDiskFiveCycle
public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-!
A finite source graph map interpreted in one actual minimum strict cover.

The graph input records TRUE Voronoi adjacencies, not merely center distances.
The source keeps its original `Data.Required` predicate. In particular a zero
arm of a positive source cannot create an edge. `Certificate.center` is one
map for all source occurrences, and `frame.anchor` is the same finite frame
that is later used to transform the continuous angles.

This module proves source transportation and supergraph monotonicity. It does
NOT assert that any phase parent has been classified, or that a continuous source certificate is valid. Those are separate callers.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.CompetitorGeometry DiskCovering.N27.Lower.Residual.SourcePathDomain

private theorem squaredSwap (p q : Point) : sqDist p q=sqDist q p := by
  unfold sqDist
  ring

structure Target (B m : ℕ) where
  owner : Fin B → Fin m
  edge : Fin m → Fin m → Bool

/-- An actual target has one site map. Injectivity is required for target
labels, not for the source map (which may fold source labels). -/
structure Realization {n m : ℕ} {R : ℝ} (C : ActualCompetitor R)
    (hcount : C.ownerCycle.count=n+1) (g : Target (n+1) m) where
  site : Fin m → Fin C.siteCount
  injective : Function.Injective site
  owner_eq : ∀ i, site (g.owner i)=DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hcount i
  adjacent : ∀ a b, g.edge a b=true → a≠b →
    VoronoiAdjacent C.centers (site a) (site b)

inductive Recipe (m : ℕ) where
  | point (a : Fin m)
  | pair (a b : Fin m)
  | face (a b c : Fin m)
  deriving DecidableEq, Repr

namespace Recipe

def Contains {m : ℕ} : Recipe m → Fin m → Prop
  | .point a, v => v=a
  | .pair a b, v => v=a ∨ v=b
  | .face a b c, v => v=a ∨ v=b ∨ v=c

instance {m : ℕ} (q : Recipe m) (v : Fin m) : Decidable (q.Contains v) := by
  cases q <;> unfold Contains <;> infer_instance

def Valid {B m : ℕ} (g : Target B m) : Recipe m → Prop
  | .point _ => True
  | .pair a b => a≠b ∧ g.edge a b=true
  | .face a b c => a≠b ∧ b≠c ∧ c≠a ∧
      g.edge a b=true ∧ g.edge b c=true ∧ g.edge c a=true

instance {B m : ℕ} (g : Target B m) (q : Recipe m) : Decidable (q.Valid g) := by
  cases q <;> unfold Valid <;> infer_instance

theorem valid_mono {B m : ℕ} {g h : Target B m}
    (edge : ∀ a b, g.edge a b=true → h.edge a b=true)
    (q : Recipe m) (hq : q.Valid g) : q.Valid h := by
  cases q with
  | point a => trivial
  | pair a b => exact ⟨hq.1,edge a b hq.2⟩
  | face a b c =>
    exact ⟨hq.1,hq.2.1,hq.2.2.1,edge a b hq.2.2.2.1,
      edge b c hq.2.2.2.2.1,edge c a hq.2.2.2.2.2⟩

noncomputable section
variable {n m : ℕ} {R : ℝ} {C : ActualCompetitor R}
  {hcount : C.ownerCycle.count=n+1} {g : Target (n+1) m}

/-- One common-cell point for every arm of a hub. For a three-point recipe
this point is obtained from the original face supplied by the actual
minimum-cover no-separating-three-cycle theorem. -/
theorem common_cells (q : Recipe m) (I : Realization C hcount g)
    (hq : q.Valid g) :
    ∃ w : Point, ∀ v, q.Contains v → VoronoiCell C.centers (I.site v) w := by
  classical
  cases q with
  | point a =>
    refine ⟨C.centers (I.site a),?_⟩
    intro v hv
    change v=a at hv
    subst v
    refine ⟨C.prepared.normalized _,?_⟩
    intro j
    simp only [sqDist]
    nlinarith [sq_nonneg ((C.centers (I.site a)).1-(C.centers j).1),
      sq_nonneg ((C.centers (I.site a)).2-(C.centers j).2)]
  | pair a b =>
    obtain ⟨w,ha,hb⟩ := (I.adjacent a b hq.2 hq.1).2
    refine ⟨w,?_⟩
    intro v hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  | face a b c =>
    have hab := I.adjacent a b hq.2.2.2.1 hq.1
    have hbc := I.adjacent b c hq.2.2.2.2.1 hq.2.1
    have hca := I.adjacent c a hq.2.2.2.2.2 hq.2.2.1
    obtain ⟨f,hf⟩ := C.clique_has_actual_face hab hbc hca
    refine ⟨C.faceWitness f,?_⟩
    intro v hv
    apply C.faceWitness_nearest f
    rw [hf]
    rcases hv with rfl | rfl | rfl <;> simp

/-- Each triple uses `C.faceWitness` itself. Pair witnesses are actual
common-cell points; the literal midpoint variant is defined separately. -/
def cellPoint (q : Recipe m) (I : Realization C hcount g) : Point :=
  match q with
  | .point a => C.centers (I.site a)
  | .pair a b => if h : (Recipe.pair a b).Valid g then
      (I.adjacent a b h.2 h.1).2.choose else (0,0)
  | .face a b c => if h : (Recipe.face a b c).Valid g then
      C.faceWitness (C.cliqueFace
        (I.adjacent a b h.2.2.2.1 h.1)
        (I.adjacent b c h.2.2.2.2.1 h.2.1)
        (I.adjacent c a h.2.2.2.2.2 h.2.2.1)) else (0,0)

theorem cellPoint_cells (q : Recipe m) (I : Realization C hcount g)
    (hq : q.Valid g) {v : Fin m} (hv : q.Contains v) :
    VoronoiCell C.centers (I.site v) (q.cellPoint I) := by
  cases q with
  | point a =>
    change v=a at hv
    subst v
    refine ⟨C.prepared.normalized _,?_⟩
    intro j
    simp only [cellPoint,sqDist]
    nlinarith [sq_nonneg ((C.centers (I.site a)).1-(C.centers j).1),
      sq_nonneg ((C.centers (I.site a)).2-(C.centers j).2)]
  | pair a b =>
    simp only [cellPoint,dite_eq_left hq]
    have hh := (I.adjacent a b hq.2 hq.1).2.choose_spec
    rcases hv with rfl | rfl
    · exact hh.1
    · exact hh.2
  | face a b c =>
    simp only [cellPoint,dite_eq_left hq]
    apply C.faceWitness_nearest
    rw [C.cliqueFace_labels]
    rcases hv with rfl | rfl | rfl <;> simp

/-- Literal point/midpoint degenerations. Three distinct images retain the
same actual face witness as `cellPoint`. The midpoint is only used for rod
bounds, never asserted to be a common nearest-cell point. -/
def physicalPoint (q : Recipe m) (I : Realization C hcount g) : Point :=
  match q with
  | .point a => C.centers (I.site a)
  | .pair a b => midpoint (C.centers (I.site a)) (C.centers (I.site b))
  | .face _ _ _ => q.cellPoint I

theorem physicalPoint_rods (q : Recipe m) (I : Realization C hcount g)
    (hq : q.Valid g) {v : Fin m} (hv : q.Contains v) :
    sqDist (q.physicalPoint I) (C.centers (I.site v))≤C.coveringRadius^2 := by
  cases q with
  | point a =>
    change v=a at hv
    subst v
    simpa [physicalPoint,sqDist] using (sq_nonneg C.coveringRadius)
  | pair a b =>
    have ha := cell_distance_le C.covers_actual
      ((Recipe.pair a b).cellPoint_cells I hq (Or.inl rfl))
    have hb := cell_distance_le C.covers_actual
      ((Recipe.pair a b).cellPoint_cells I hq (Or.inr rfl))
    have hab : sqDist (C.centers (I.site a)) (C.centers (I.site b))≤
        4*C.coveringRadius^2 := by
      apply DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le
      · rw [squaredSwap]
        exact ha
      · rw [squaredSwap]
        exact hb
    have hh := midpoint_rods hab
    rcases hv with rfl | rfl
    · exact hh.1
    · exact hh.2
  | face a b c =>
    exact cell_distance_le C.covers_actual
      ((Recipe.face a b c).cellPoint_cells I hq hv)

end
end Recipe

/-- This is finite transport data. It records no real number, assumed phase
inequality, independently moved center, or source-specific exclusion. -/
structure Certificate {n m : ℕ} (d : Data) (g : Target (n+1) m)
    (frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)) where
  center : ℕ → Fin m
  face : ℕ → Recipe m

namespace Certificate

variable {n m : ℕ} {d : Data} {g : Target (n+1) m}
  {frame : Energy.Graph.Exact.CyclicAngleTransport.Data (n+1)}

def ArmValid (t : Certificate d g frame) (e : d.Rod) : Prop :=
  match d.geometry.rods.get e with
  | (.anchor a,v) => ∃ i : Fin (n+1), a=i.val ∧
      (t.center v=g.owner (frame.anchor i) ∨
       t.center v=g.owner (SourcePathDomain.Cyclic.next (frame.anchor i)))
  | (.face f,v) => (t.face f).Valid g ∧ (t.face f).Contains (t.center v)

instance (t : Certificate d g frame) (e : d.Rod) : Decidable (t.ArmValid e) := by
  unfold ArmValid
  rcases d.geometry.rods.get e with ⟨hub,v⟩
  cases hub <;> dsimp only <;> infer_instance

def Valid (t : Certificate d g frame) : Prop :=
  d.geometry.B=n+1 ∧ ∀ e : d.Rod, d.Required e → t.ArmValid e

instance (t : Certificate d g frame) : Decidable t.Valid := by
  unfold Valid
  infer_instance

def check (t : Certificate d g frame) : Bool := decide t.Valid

/-- The SAME finite recipe works in every graph containing its necessary
edges. This is the mathematical basis for a necessary-mask family clause. -/
def weaken {h : Target (n+1) m} (t : Certificate d g frame) : Certificate d h frame where
  center := t.center
  face := t.face

theorem weaken_valid {h : Target (n+1) m} (t : Certificate d g frame)
    (owners : g.owner=h.owner)
    (edges : ∀ a b, g.edge a b=true → h.edge a b=true)
    (ht : t.Valid) : (t.weaken (h:=h)).Valid := by
  refine ⟨ht.1,?_⟩
  intro e he
  have hh := ht.2 e he
  rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
  cases hub with
  | anchor a =>
    simp only [ArmValid,hr] at hh ⊢
    simpa only [weaken,owners] using hh
  | face f =>
    simp only [ArmValid,hr] at hh ⊢
    exact ⟨(t.face f).valid_mono edges hh.1,hh.2⟩

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} {hcount : C.ownerCycle.count=n+1}

def placement (t : Certificate d g frame) (I : Realization C hcount g) :
    Placement C.siteCount where
  centerMap := fun v => I.site (t.center v)
  anchors := fun a => if h : a<n+1 then
    DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor C hcount (frame.anchor ⟨a,h⟩) else (0,0)
  faceWitness := fun f => (t.face f).cellPoint I

theorem placement_anchor (t : Certificate d g frame) (I : Realization C hcount g)
    (i : Fin (n+1)) : (t.placement I).anchors i.val=
      DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor C hcount (frame.anchor i) := by
  simp only [placement,dite_eq_left i.isLt]

/-- A checked finite source map now yields the existing actual framed API.
This is the formerly missing graph-to-common-cell constructor. -/
def incidence (t : Certificate d g frame) (ht : t.check=true)
    (I : Realization C hcount g) : FramedIncidence C hcount d frame where
  placement := t.placement I
  anchors := t.placement_anchor I
  cells := by
    intro e he
    have hh := (of_decide_eq_true ht : t.Valid).2 e he
    rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
    cases hub with
    | anchor a =>
      simp only [ArmValid,hr] at hh
      obtain ⟨i,rfl,hi⟩ := hh
      have hs := C.ownerCycle.switch_cells (cycleIndex C hcount (frame.anchor i))
      rcases hi with hi | hi
      · simpa only [hr,placement,DiskCovering.N27.Lower.Residual.Placement.position_roles,dite_eq_left i.isLt,hi,
          I.owner_eq,DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor,DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner] using hs.1
      · simpa only [hr,placement,DiskCovering.N27.Lower.Residual.Placement.position_roles,dite_eq_left i.isLt,hi,
          I.owner_eq,DiskCovering.N27.Lower.Residual.CompetitorGeometry.anchor,DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner,
          cycleIndex_next] using hs.2
    | face f =>
      simp only [ArmValid,hr] at hh
      simpa only [hr,placement,DiskCovering.N27.Lower.Residual.Placement.position_roles] using
        (t.face f).cellPoint_cells I hh.1 hh.2

/-- All public source consumers can use the preceding actual incidence.
The exclusion argument is a genuine full-domain source theorem, not a
number, digest, success-cache field, or proposed lower bound. -/
theorem excludes (t : Certificate d g frame) (ht : t.check=true)
    (I : Realization C hcount g) (hframe : frame.check=true)
    {augmentation : Data} (augment : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate d augmentation)
    (haugment : augment.check=true)
    (exclude : CyclicAugmentedExclusion n d augmentation) : False :=
  excluded_of_framed_augmentation augment haugment exclude C hcount frame hframe
    (t.incidence ht I)

/-- A second literal physical interpretation uses points/midpoints for
collapsed faces. It has the same center map and anchor array as incidence;
its three-distinct-image faces use exactly the same `cellPoint` witness. -/
def physicalPlacement (t : Certificate d g frame) (I : Realization C hcount g) :
    Placement C.siteCount where
  centerMap := (t.placement I).centerMap
  anchors := (t.placement I).anchors
  faceWitness := fun f => (t.face f).physicalPoint I

theorem physicalPremises (t : Certificate d g frame) (ht : t.check=true)
    (I : Realization C hcount g) :
    (t.physicalPlacement I).Premises d C.centers C.coveringRadius := by
  intro e he
  have hh := (of_decide_eq_true ht : t.Valid).2 e he
  rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
  cases hub with
  | anchor a =>
    have hp := (t.incidence ht I).toCellIncidence.premises e he
    simpa only [hr,physicalPlacement,placement,incidence,DiskCovering.N27.Lower.Residual.Placement.position_roles,
      DiskCovering.N27.Lower.Residual.Geometry.endpoints] using hp
  | face f =>
    simp only [ArmValid,hr] at hh
    simpa only [hr,physicalPlacement,placement,DiskCovering.N27.Lower.Residual.Placement.position_roles,DiskCovering.N27.Lower.Residual.Geometry.endpoints] using
      (t.face f).physicalPoint_rods I hh.1 hh.2

@[simp] theorem physical_centerMap (t : Certificate d g frame)
    (I : Realization C hcount g) :
    (t.physicalPlacement I).centerMap=(t.placement I).centerMap := rfl

@[simp] theorem physical_anchors (t : Certificate d g frame)
    (I : Realization C hcount g) :
    (t.physicalPlacement I).anchors=(t.placement I).anchors := rfl

end
end Certificate






end DiskCovering.N27.Lower.Residual.PhaseClosure.SourceGraphTransport
