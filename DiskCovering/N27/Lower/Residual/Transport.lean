module

public import DiskCovering.N27.Lower.Residual.PhysicalPositions

@[expose] public section

/-! Pure finite maps into one physical network. Triangle records carry one
actual common witness; edges use a shared midpoint. This checker never
replaces an actual face by three unrelated pairwise contact points. -/
namespace DiskCovering.N27.Lower.Residual

/-- Finite actual owner, edge, and common-witness incidence. The theorem
`ActualPremises` below supplies its geometric meaning. -/
structure Target (B T actualCount : ℕ) where
  owner : Fin B → Fin 2 → Fin actualCount
  face : Fin T → Fin 3 → Fin actualCount
  edge : Fin actualCount → Fin actualCount → Bool

inductive FaceImage (T actualCount : ℕ) where
  | point (center : Fin actualCount)
  | midpoint (left right : Fin actualCount)
  | triangle (face : Fin T)
  deriving DecidableEq

/-- Functions have one value per source label. They are not chosen
separately for different arms or different occurrences of a center. -/
structure PhysicalMap (B T actualCount : ℕ) where
  center : ℕ → Fin actualCount
  anchor : ℕ → Fin B
  face : ℕ → FaceImage T actualCount

namespace Target

def ActualPremises {B T actualCount : ℕ} (g : Target B T actualCount) (C : Fin actualCount → Point)
    (q : Fin B → Point) (W : Fin T → Point) (s : ℝ) : Prop :=
  (∀ i j, sqDist (q i) (C (g.owner i j)) ≤ s^2) ∧
  (∀ a b, g.edge a b = true → sqDist (C a) (C b) ≤ 4*s^2) ∧
  (∀ f j, sqDist (W f) (C (g.face f j)) ≤ s^2)

end Target

namespace PhysicalMap

def armCheck {B T actualCount : ℕ} (m : PhysicalMap B T actualCount) (g : Target B T actualCount)
    (rod : Hub × ℕ) : Bool :=
  match rod.1 with
  | .anchor i => decide (m.center rod.2 = g.owner (m.anchor i) 0 ∨
      m.center rod.2 = g.owner (m.anchor i) 1)
  | .face f =>
    match m.face f with
    | .point a => decide (m.center rod.2 = a)
    | .midpoint a b => g.edge a b && decide (m.center rod.2 = a ∨ m.center rod.2 = b)
    | .triangle t => decide (∃ j : Fin 3, m.center rod.2 = g.face t j)

/-- The actual finite checker sees every required arm, including all
zero-price arms when the source scope is full. -/
def check {B T actualCount : ℕ} (m : PhysicalMap B T actualCount) (g : Target B T actualCount) (d : Data) : Bool :=
  decide (∀ e : d.Rod, d.Required e → m.armCheck g (d.geometry.rods.get e) = true)

noncomputable def placement {B T actualCount : ℕ} (m : PhysicalMap B T actualCount) (C : Fin actualCount → Point)
    (q : Fin B → Point) (W : Fin T → Point) : Placement actualCount where
  centerMap := m.center
  anchors := fun i => q (m.anchor i)
  faceWitness := fun f =>
    match m.face f with
    | .point a => C a
    | .midpoint a b => midpoint (C a) (C b)
    | .triangle t => W t

private theorem armCheck_sound {B T actualCount : ℕ} (m : PhysicalMap B T actualCount) (g : Target B T actualCount)
    (C : Fin actualCount → Point) (q : Fin B → Point) (W : Fin T → Point) (s : ℝ)
    (hactual : g.ActualPremises C q W s) (rod : Hub × ℕ)
    (h : m.armCheck g rod = true) :
    sqDist ((m.placement C q W).position C (.inl rod.1))
      ((m.placement C q W).position C (.inr rod.2)) ≤ s^2 := by
  rcases rod with ⟨hub, v⟩
  cases hub with
  | anchor i =>
    have hm : m.center v = g.owner (m.anchor i) 0 ∨
        m.center v = g.owner (m.anchor i) 1 := by
      simpa only [armCheck, decide_eq_true_eq] using h
    rcases hm with hm | hm
    · simpa only [placement, DiskCovering.N27.Lower.Residual.Placement.position_roles, hm] using hactual.1 (m.anchor i) 0
    · simpa only [placement, DiskCovering.N27.Lower.Residual.Placement.position_roles, hm] using hactual.1 (m.anchor i) 1
  | face f =>
    cases hface : m.face f with
    | point a =>
      have hm : m.center v = a := by
        simpa only [armCheck, hface, decide_eq_true_eq] using h
      simpa [placement, DiskCovering.N27.Lower.Residual.Placement.position_roles, hface, hm, sqDist] using sq_nonneg s
    | midpoint a b =>
      have hm : g.edge a b = true ∧ (m.center v = a ∨ m.center v = b) := by
        simpa only [armCheck, hface, Bool.and_eq_true, decide_eq_true_eq] using h
      have hp := midpoint_rods (hactual.2.1 a b hm.1)
      rcases hm.2 with hv | hv
      · simpa only [placement, DiskCovering.N27.Lower.Residual.Placement.position_roles, hface, hv] using hp.1
      · simpa only [placement, DiskCovering.N27.Lower.Residual.Placement.position_roles, hface, hv] using hp.2
    | triangle t =>
      have hm : ∃ j : Fin 3, m.center v = g.face t j := by
        simpa only [armCheck, hface, decide_eq_true_eq] using h
      rcases hm with ⟨j, hj⟩
      simpa only [placement, DiskCovering.N27.Lower.Residual.Placement.position_roles, hface, hj] using hactual.2.2 t j

/-- A checked discrete map constructs one actual placement satisfying
all the source's required rods. No certificate stores a continuous energy
inequality or a physical witness bound as a data field. -/
theorem check_sound {B T actualCount : ℕ} (m : PhysicalMap B T actualCount) (g : Target B T actualCount) (d : Data)
    (hcheck : m.check g d = true)
    (C : Fin actualCount → Point) (q : Fin B → Point) (W : Fin T → Point) (s : ℝ)
    (hactual : g.ActualPremises C q W s) :
    (m.placement C q W).Premises d C s := by
  have h : ∀ e : d.Rod, d.Required e → m.armCheck g (d.geometry.rods.get e) = true := by
    simpa only [check, decide_eq_true_eq] using hcheck
  intro e he
  exact armCheck_sound m g C q W s hactual (d.geometry.rods.get e) (h e he)

/-- The complete physical transport and normalized-energy upper bound. -/
theorem transported_energy_le {B T actualCount : ℕ} (m : PhysicalMap B T actualCount) (g : Target B T actualCount)
    (d : Data) (hd : d.WellFormed) (hcheck : m.check g d = true)
    (C : Fin actualCount → Point) (q : Fin B → Point) (W : Fin T → Point) (s : ℝ)
    (hactual : g.ActualPremises C q W s) :
    (m.placement C q W).energy d C ≤ s^2 :=
  DiskCovering.N27.Lower.Residual.Placement.energy_le_sq hd (check_sound m g d hcheck C q W s hactual)

end PhysicalMap


end DiskCovering.N27.Lower.Residual
