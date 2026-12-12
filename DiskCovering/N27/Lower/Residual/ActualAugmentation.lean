module

public import DiskCovering.N27.Lower.Residual.CellIncidence
public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-!
# Actual clique augmentation, retaining one physical center map

A checked pair records two REQUIRED arms of the SAME original hub. Its actual
interpretation lies in both original nearest cells. Three such pairs give an
actual three-clique; the continuous short-cycle theorem supplies a common
face. Collapsed center maps are handled separately, without an injectivity
assumption. Every augmented face has ONE chosen witness, shared by all paths.

Unlike the earlier WitnessTransport, this certificate can introduce the true
common face of an empty three-cycle. It does not infer a common ball from
three merely short edges.
-/
namespace DiskCovering.N27.Lower.Residual.ActualAugmentation
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Residual.CompetitorGeometry
noncomputable section
variable {R : ℝ} {n : ℕ} {C : ActualCompetitor R}
    {hcount : C.ownerCycle.count=n+1} {d : Data}

/-- The ORIGINAL hub is a nearest-cell witness, not just a short-rod point. -/
theorem required_arm_cell (I : CellIncidence C d) (e : d.Rod)
    (he : d.Required e) :
    VoronoiCell C.centers (I.center (d.geometry.rods.get e).2)
      (I.placement.position C.centers (.inl (d.geometry.rods.get e).1)) :=
  I.cells e he

end

structure PairSupport (d : Data) where
  first : d.Rod
  second : d.Rod
  deriving DecidableEq, Repr

namespace PairSupport

def Valid {d : Data} (p : PairSupport d) (a b : ℕ) : Prop :=
  d.Required p.first ∧ d.Required p.second ∧
  (d.geometry.rods.get p.first).1=(d.geometry.rods.get p.second).1 ∧
  (d.geometry.rods.get p.first).2=a ∧ (d.geometry.rods.get p.second).2=b

instance {d : Data} (p : PairSupport d) (a b : ℕ) : Decidable (p.Valid a b) := by
  unfold Valid; infer_instance

noncomputable section
variable {R : ℝ} {n : ℕ} {C : ActualCompetitor R}
    {hcount : C.ownerCycle.count=n+1} {d : Data}

def point (p : PairSupport d) (I : CellIncidence C d) : Point :=
  I.placement.position C.centers (.inl (d.geometry.rods.get p.first).1)

theorem cells (p : PairSupport d) (I : CellIncidence C d) {a b : ℕ}
    (h : p.Valid a b) :
    VoronoiCell C.centers (I.center a) (p.point I) ∧
      VoronoiCell C.centers (I.center b) (p.point I) := by
  have hfirst := required_arm_cell I p.first h.1
  have hsecond := required_arm_cell I p.second h.2.1
  constructor
  · simpa only [point,h.2.2.2.1] using hfirst
  · simpa only [point,← h.2.2.1,h.2.2.2.2] using hsecond

theorem adjacency (p : PairSupport d) (I : CellIncidence C d) {a b : ℕ}
    (h : p.Valid a b) (hne : I.center a≠I.center b) :
    VoronoiAdjacent C.centers (I.center a) (I.center b) :=
  ⟨hne,p.point I,p.cells I h⟩

end
end PairSupport

structure CliqueRecipe (d : Data) where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : PairSupport d
  bc : PairSupport d
  ca : PairSupport d
  deriving DecidableEq, Repr

namespace CliqueRecipe

def check {d : Data} (q : CliqueRecipe d) : Bool :=
  decide (q.ab.Valid q.a q.b ∧ q.bc.Valid q.b q.c ∧ q.ca.Valid q.c q.a)

noncomputable section
variable {R : ℝ} {n : ℕ} {C : ActualCompetitor R}
    {hcount : C.ownerCycle.count=n+1} {d : Data}

/-- All three rods share this one point. A source may identify center labels;
those degenerations reuse a real old hub and require no fake three-face. -/
theorem witness_exists (q : CliqueRecipe d) (I : CellIncidence C d)
    (hc : q.check=true) :
    ∃ w : Point, sqDist w (C.centers (I.center q.a))≤C.coveringRadius^2 ∧
      sqDist w (C.centers (I.center q.b))≤C.coveringRadius^2 ∧
      sqDist w (C.centers (I.center q.c))≤C.coveringRadius^2 := by
  classical
  have hh : q.ab.Valid q.a q.b ∧ q.bc.Valid q.b q.c ∧ q.ca.Valid q.c q.a :=
    of_decide_eq_true hc
  have hab := q.ab.cells I hh.1
  have hbc := q.bc.cells I hh.2.1
  by_cases heab : I.center q.a=I.center q.b
  · refine ⟨q.bc.point I,?_,cell_distance_le C.covers_actual hbc.1,
      cell_distance_le C.covers_actual hbc.2⟩
    simpa only [heab] using cell_distance_le C.covers_actual hbc.1
  by_cases hebc : I.center q.b=I.center q.c
  · refine ⟨q.ab.point I,cell_distance_le C.covers_actual hab.1,
      cell_distance_le C.covers_actual hab.2,?_⟩
    simpa only [← hebc] using cell_distance_le C.covers_actual hab.2
  by_cases heca : I.center q.c=I.center q.a
  · refine ⟨q.ab.point I,cell_distance_le C.covers_actual hab.1,
      cell_distance_le C.covers_actual hab.2,?_⟩
    simpa only [heca] using cell_distance_le C.covers_actual hab.1
  obtain ⟨f,hf⟩ := C.clique_has_actual_face
    (q.ab.adjacency I hh.1 heab) (q.bc.adjacency I hh.2.1 hebc)
    (q.ca.adjacency I hh.2.2 heca)
  refine ⟨C.faceWitness f,C.faceWitness_rods f ?_,C.faceWitness_rods f ?_,
    C.faceWitness_rods f ?_⟩ <;> simp [hf]

def point (q : CliqueRecipe d) (I : CellIncidence C d) : Point :=
  if h : q.check=true then Classical.choose (q.witness_exists I h) else (0,0)

theorem point_rods (q : CliqueRecipe d) (I : CellIncidence C d)
    (h : q.check=true) {v : ℕ} (hv : v=q.a ∨ v=q.b ∨ v=q.c) :
    sqDist (q.point I) (C.centers (I.center v))≤C.coveringRadius^2 := by
  have hh := Classical.choose_spec (q.witness_exists I h)
  simp only [point,dite_eq_left h]
  rcases hv with rfl | rfl | rfl
  · exact hh.1
  · exact hh.2.1
  · exact hh.2.2

end
end CliqueRecipe

inductive Recipe (d : Data) where
  | original (hub : Hub)
  | clique (q : CliqueRecipe d)
  deriving DecidableEq, Repr

namespace Recipe
noncomputable section
variable {R : ℝ} {n : ℕ} {C : ActualCompetitor R}
    {hcount : C.ownerCycle.count=n+1} {d : Data}

def point (q : Recipe d) (I : CellIncidence C d) : Point :=
  match q with
  | .original h => I.placement.position C.centers (.inl h)
  | .clique c => c.point I
end
end Recipe

structure Certificate (d a : Data) where
  recipe : ℕ → Recipe d
  oldRod : a.Rod → d.Rod

namespace Certificate

def ArmCheck {d a : Data} (t : Certificate d a) (e : a.Rod) : Prop :=
  let raw := a.geometry.rods.get e
  match raw.1 with
  | .anchor i => d.Required (t.oldRod e) ∧
      d.geometry.rods.get (t.oldRod e)=(.anchor i,raw.2)
  | .face f => match t.recipe f with
    | .original h => d.Required (t.oldRod e) ∧
        d.geometry.rods.get (t.oldRod e)=(h,raw.2)
    | .clique q => q.check=true ∧ (raw.2=q.a ∨ raw.2=q.b ∨ raw.2=q.c)

instance {d a : Data} (t : Certificate d a) (e : a.Rod) : Decidable (t.ArmCheck e) := by
  unfold ArmCheck
  dsimp only
  generalize hhub : (a.geometry.rods.get e).1 = hub
  cases hub with
  | anchor i => infer_instance
  | face f =>
    dsimp only
    cases t.recipe f <;> dsimp only <;> infer_instance

def check {d a : Data} (t : Certificate d a) : Bool :=
  decide (∀e : a.Rod, a.Required e → t.ArmCheck e)

noncomputable section
variable {R : ℝ} {n : ℕ} {C : ActualCompetitor R}
    {hcount : C.ownerCycle.count=n+1} {d a : Data}

def placementCells (t : Certificate d a) (I : CellIncidence C d) : Placement C.siteCount where
  centerMap := I.center
  anchors := I.placement.anchors
  faceWitness := fun f => (t.recipe f).point I

/-- Continuous soundness of an actually realized clique augmentation. Every
new common point comes from the minimum-cardinality cover's proven empty
three-cycle theorem, never from a Boolean assertion that a clique is a face. -/
theorem check_sound_cells (t : Certificate d a) (hc : t.check=true)
    (I : CellIncidence C d) :
    (t.placementCells I).Premises a C.centers C.coveringRadius := by
  have hall : ∀e : a.Rod, a.Required e → t.ArmCheck e := of_decide_eq_true hc
  intro e he
  have hh := hall e he
  rcases hr : a.geometry.rods.get e with ⟨hub,v⟩
  have hfst : (a.geometry.rods.get e).1 = hub := congrArg Prod.fst hr
  have hsnd : (a.geometry.rods.get e).2 = v := congrArg Prod.snd hr
  unfold ArmCheck at hh
  dsimp only at hh
  rw [hfst, hsnd] at hh
  change sqDist ((t.placementCells I).position C.centers (.inl (a.geometry.rods.get e).1))
    ((t.placementCells I).position C.centers (.inr (a.geometry.rods.get e).2)) ≤ C.coveringRadius^2
  rw [hfst, hsnd]
  cases hub with
  | anchor i =>
      have hh' : d.Required (t.oldRod e) ∧
          d.geometry.rods.get (t.oldRod e)=(.anchor i,v) := hh
      have h := I.premises (t.oldRod e) hh'.1
      change sqDist (I.placement.position C.centers (.inl (d.geometry.rods.get (t.oldRod e)).1))
        (I.placement.position C.centers (.inr (d.geometry.rods.get (t.oldRod e)).2)) ≤ _ at h
      rw [hh'.2] at h
      simpa only [placementCells, DiskCovering.N27.Lower.Residual.Placement.position_roles, CompetitorGeometry.CellIncidence.center, Prod.fst, Prod.snd] using h
  | face f =>
      cases hrecipe : t.recipe f with
      | original h =>
          have hh' : d.Required (t.oldRod e) ∧
              d.geometry.rods.get (t.oldRod e)=(h,v) := by
            simpa only [hrecipe] using hh
          have hbound := I.premises (t.oldRod e) hh'.1
          change sqDist (I.placement.position C.centers (.inl (d.geometry.rods.get (t.oldRod e)).1))
            (I.placement.position C.centers (.inr (d.geometry.rods.get (t.oldRod e)).2)) ≤ _ at hbound
          rw [hh'.2] at hbound
          simpa only [placementCells, DiskCovering.N27.Lower.Residual.Placement.position_roles, hrecipe, DiskCovering.N27.Lower.Residual.ActualAugmentation.Recipe.point,
            CompetitorGeometry.CellIncidence.center, Prod.fst, Prod.snd] using hbound
      | clique q =>
          have hh' : q.check=true ∧ (v=q.a ∨ v=q.b ∨ v=q.c) := by
            simpa only [hrecipe] using hh
          simpa only [placementCells, DiskCovering.N27.Lower.Residual.Placement.position_roles, hrecipe, DiskCovering.N27.Lower.Residual.ActualAugmentation.Recipe.point] using
            q.point_rods I hh'.1 hh'.2


/-- Canonical compatibility entry point, retaining the original public API. -/
def placement (t : Certificate d a) (I : Incidence C hcount d) : Placement C.siteCount :=
  t.placementCells I.toCells

theorem check_sound (t : Certificate d a) (hc : t.check=true)
    (I : Incidence C hcount d) :
    (t.placement I).Premises a C.centers C.coveringRadius :=
  t.check_sound_cells hc I.toCells

@[simp] theorem placementCells_anchors (t : Certificate d a) (I : CellIncidence C d) :
    (t.placementCells I).anchors=I.placement.anchors := rfl

@[simp] theorem placementCells_centerMap (t : Certificate d a) (I : CellIncidence C d) :
    (t.placementCells I).centerMap=I.placement.centerMap := rfl

end
end Certificate



end DiskCovering.N27.Lower.Residual.ActualAugmentation
