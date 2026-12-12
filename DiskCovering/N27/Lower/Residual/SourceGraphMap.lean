module

public import DiskCovering.N27.Lower.Residual.SourceIncidence

@[expose] public section

/-!
# Pure source-graph homomorphisms with one physical label map

The checked map records one target label per source center and one triple of
target labels per source hub; repetitions represent two-site or one-site hub
images. The checker examines exactly the source's Required rods. It retains
zero-weight rods in full scope and omits them only in positive scope.

An actual graph realization contains only actual owner identities and actual
Voronoi adjacency. The common-cell and complete-domain energy proofs are
derived in the consumer. This is not a Boolean assertion that a real graph
belongs to an enumerated census.
-/
namespace DiskCovering.N27.Lower.Residual.SourceGraphMap

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.Residual.CompetitorGeometry DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

structure Graph (B N : ℕ) where
  owner : Fin B → Fin 2 → Fin N
  adjacency : Fin N → Fin N → Bool

def Graph.Related {B N : ℕ} (g : Graph B N) (a b : Fin N) : Prop :=
  a=b ∨ g.adjacency a b=true

instance {B N : ℕ} (g : Graph B N) (a b : Fin N) : Decidable (g.Related a b) := by
  unfold Graph.Related
  infer_instance

structure Map (N : ℕ) where
  center : ℕ → Fin N
  image : ℕ → Fin 3 → Fin N

namespace Map

def Valid {B N : ℕ} (mapping : Map N) (g : Graph B N) (d : Data) : Prop :=
  ∀ e : d.Rod, d.Required e →
    match d.geometry.rods.get e with
    | (.anchor i,v) => ∃ j : Fin B, i=j.val ∧
        (mapping.center v=g.owner j 0 ∨ mapping.center v=g.owner j 1)
    | (.face f,v) => (∃ j : Fin 3, mapping.center v=mapping.image f j) ∧
        ∀ i j, g.Related (mapping.image f i) (mapping.image f j)

instance {B N : ℕ} (mapping : Map N) (g : Graph B N) (d : Data) :
    Decidable (mapping.Valid g d) := by
  unfold Valid
  refine @Fintype.decidableForallFintype d.Rod _ (fun e => ?_) inferInstance
  rcases hr : d.geometry.rods.get e with ⟨hub, v⟩
  cases hub <;> simp only [] <;> infer_instance

def check {B N : ℕ} (mapping : Map N) (g : Graph B N) (d : Data) : Bool :=
  d.check && decide (mapping.Valid g d)

theorem check_valid {B N : ℕ} (mapping : Map N) (g : Graph B N) (d : Data)
    (h : mapping.check g d=true) : d.WellFormed ∧ mapping.Valid g d := by
  have h : d.check=true ∧ decide (mapping.Valid g d)=true := by
    simpa only [check,Bool.and_eq_true] using h
  exact ⟨DiskCovering.N27.Lower.Residual.Data.check_sound h.1,of_decide_eq_true h.2⟩

end Map

def ActiveFace (d : Data) (f : ℕ) : Prop :=
  ∃ e : d.Rod, d.Required e ∧ (d.geometry.rods.get e).1=.face f

instance (d : Data) (f : ℕ) : Decidable (ActiveFace d f) := by
  unfold ActiveFace
  infer_instance

noncomputable section
variable {R : ℝ} {n N : ℕ} (C : ActualCompetitor R)

/-- Every target graph vertex has one actual physical site. Labels may
coalesce, which is needed when a 27-label target represents a smaller cover.
The graph's continuous interpretation is adjacency, never a stored rod bound. -/
structure Realization (hcount : C.ownerCycle.count=n+1) (g : Graph (n+1) N) where
  vertex : Fin N → Fin C.siteCount
  owner : ∀ i,
    vertex (g.owner i 0)=DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hcount i ∧
    vertex (g.owner i 1)=DiskCovering.N27.Lower.Residual.CompetitorGeometry.owner C hcount (SourcePathDomain.Cyclic.next i)
  adjacency : ∀ a b, g.adjacency a b=true →
    DiskCovering.N27.Lower.Residual.SourceIncidence.Related C (vertex a) (vertex b)

namespace Realization
variable {C} {hcount : C.ownerCycle.count=n+1} {g : Graph (n+1) N}

theorem related (actual : Realization C hcount g) {a b : Fin N}
    (h : g.Related a b) : DiskCovering.N27.Lower.Residual.SourceIncidence.Related C (actual.vertex a) (actual.vertex b) := by
  rcases h with h | h
  · exact Or.inl (congrArg actual.vertex h)
  · exact actual.adjacency a b h

def image (actual : Realization C hcount g) (mapping : Map N) (d : Data)
    (f : ℕ) (j : Fin 3) : Fin C.siteCount :=
  if ActiveFace d f then actual.vertex (mapping.image f j)
  else actual.vertex (mapping.center 0)

/-- A checked finite map gives genuine common-cell incidence for the whole
source. All inactive hubs use one harmless actual cell; no face existence is
required for arms that positive scope has omitted. -/
def generalIncidence (actual : Realization C hcount g) (mapping : Map N) (d : Data)
    (checked : mapping.check g d=true) : DiskCovering.N27.Lower.Residual.SourceIncidence.GeneralIncidence C hcount d where
  center := fun v => actual.vertex (mapping.center v)
  image := actual.image mapping d
  clique := by
    intro f i j
    by_cases active : ActiveFace d f
    · obtain ⟨e,he,hface⟩ := active
      have hactive : ActiveFace d f := ⟨e,he,hface⟩
      have hv := (mapping.check_valid g d checked).2 e he
      have hr : d.geometry.rods.get e=(.face f,(d.geometry.rods.get e).2) := by
        apply Prod.ext
        · exact hface
        · rfl
      rw [hr] at hv
      have hrelated := actual.related (hv.2 i j)
      simpa only [image,ite_eq_left hactive] using hrelated
    · simp only [image,ite_eq_right active]
      exact DiskCovering.N27.Lower.Residual.SourceIncidence.related_self C _
  arm_binding := by
    intro e he
    have hv := (mapping.check_valid g d checked).2 e he
    rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
    cases hub with
    | anchor i =>
        rw [hr] at hv
        simp only []
        obtain ⟨j,hij,hj⟩ := hv
        refine ⟨j,hij,?_⟩
        rcases hj with hj | hj
        · exact Or.inl ((congrArg actual.vertex hj).trans (actual.owner j).1)
        · exact Or.inr ((congrArg actual.vertex hj).trans (actual.owner j).2)
    | face f =>
        rw [hr] at hv
        simp only []
        obtain ⟨j,hj⟩ := hv.1
        have active : ActiveFace d f := ⟨e,he,by simp only [hr]⟩
        refine ⟨j,?_⟩
        simpa only [image,ite_eq_left active] using congrArg actual.vertex hj

def incidence (actual : Realization C hcount g) (mapping : Map N) (d : Data)
    (checked : mapping.check g d=true) : DiskCovering.N27.Lower.Residual.CompetitorGeometry.Incidence C hcount d :=
  (actual.generalIncidence mapping d checked).toIncidence

@[simp] theorem incidence_center (actual : Realization C hcount g)
    (mapping : Map N) (d : Data) (checked : mapping.check g d=true) :
    (actual.incidence mapping d checked).center = fun v => actual.vertex (mapping.center v) := rfl

/-- All exact source rods now hold on this one physical realization. -/
theorem premises (actual : Realization C hcount g) (mapping : Map N) (d : Data)
    (checked : mapping.check g d=true) :
    (actual.incidence mapping d checked).placement.Premises d C.centers C.coveringRadius :=
  (actual.incidence mapping d checked).premises

end Realization


end
end DiskCovering.N27.Lower.Residual.SourceGraphMap
