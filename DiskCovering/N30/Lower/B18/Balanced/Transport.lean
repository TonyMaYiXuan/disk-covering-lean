module

public import DiskCovering.N30.Lower.B18.AreaPrices.Catalog

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Balanced
open Geometry.Basic (cross sqNorm)

open DiskCovering.N30.Lower.B18.Terminal
abbrev Vertex := Fin 88
abbrev Edge := Vertex × Vertex

def vertex (n : Nat) : Vertex := ⟨n%88, Nat.mod_lt _ (by decide)⟩
def wires (key : Nat) : List Edge := ((sourceEdges key).getD []).map fun p => (vertex p.1,vertex p.2)

/-- Geometric predicates on the original 88 labels; the forty face vertices retain
their separate physical witnesses even when some positions coincide. -/
structure Realization (key : Nat) where
  z : Vertex → Point
  rods : ∀ e ∈ wires key, sqDist (z e.1) (z e.2) ≤ (radiusCap : ℝ)^2
  unit : ∀ v : Vertex, v.val < 18 → sqNorm (z v) = 1
  area : (areaFloor : ℝ) ≤ Energy.Graph.Physical.twiceArea anchorCycle z/2

structure Placement where
  index : Nat
  sourceKey : Nat
  flip : Bool
  image : Array Nat
  deriving Inhabited

def Placement.atSite (p : Placement) (i : Vertex) : Vertex := vertex (p.image.getD i.val i.val)
def Placement.edge (p : Placement) (e : Edge) : Edge := (p.atSite e.1,p.atSite e.2)
def Placement.oriented (p : Placement) (e : Edge) : Edge :=
  if p.flip then (p.edge e).swap else p.edge e

def mirror (flag : Bool) (v : Point) : Point := if flag then (v.1,-v.2) else v

theorem mirror_dist (flag : Bool) (p q : Point) : sqDist (mirror flag p) (mirror flag q) = sqDist p q := by
  cases flag with
  | false => rfl
  | true =>
    dsimp [mirror,sqDist]
    ring

theorem mirror_norm (flag : Bool) (p : Point) : sqNorm (mirror flag p) = sqNorm p := by
  cases flag <;> simp [mirror,sqNorm]

def transportOK (raw : Nat) (p : Placement) : Bool :=
  if p.flip == false && p.image.isEmpty && p.sourceKey == raw then
    decide (p.index < 457 ∧ DiskCovering.N30.Lower.B18.AreaPrices.keys[p.index]? = some p.sourceKey)
  else
    let src := wires p.sourceKey
    let dst := wires raw
    decide (p.index < 457 ∧ DiskCovering.N30.Lower.B18.AreaPrices.keys[p.index]? = some p.sourceKey ∧
      (∀ e ∈ src, p.edge e ∈ dst) ∧
      (∀ i : Vertex, i.val < 18 → (p.atSite i).val < 18) ∧
      (anchorCycle.map p.oriented).Perm anchorCycle)

private theorem transportOK_spec {raw : Nat} {p : Placement} (h : transportOK raw p = true) :
    p.index < 457 ∧ DiskCovering.N30.Lower.B18.AreaPrices.keys[p.index]? = some p.sourceKey ∧
    (∀ e ∈ wires p.sourceKey, p.edge e ∈ wires raw) ∧
    (∀ i : Vertex, i.val < 18 → (p.atSite i).val < 18) ∧
    (anchorCycle.map p.oriented).Perm anchorCycle := by
  unfold transportOK at h
  split_ifs at h with hid
  · simp only [Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff_size_eq_zero] at hid
    obtain ⟨⟨hflip, hempty⟩, hkeyeq⟩ := hid
    obtain ⟨hi, hkey⟩ := of_decide_eq_true h
    have hat : ∀ i : Vertex, p.atSite i = i := fun i => by
      apply Fin.ext
      simp only [Placement.atSite, vertex, Array.getD, hempty, Nat.not_lt_zero, ↓reduceDIte,
        Nat.mod_eq_of_lt i.isLt]
    have hedge : ∀ e : Edge, p.edge e = e := fun e => by
      rcases e with ⟨u, v⟩; simp [Placement.edge, hat]
    have horient : ∀ e : Edge, p.oriented e = e := fun e => by
      simp [Placement.oriented, hflip, hedge]
    refine ⟨hi, hkey, ?_, ?_, ?_⟩
    · intro e he; rw [hedge, ← hkeyeq]; exact he
    · intro i hi18; rw [hat]; exact hi18
    · rw [show p.oriented = id from funext horient, List.map_id]
  · exact of_decide_eq_true h

theorem transport_excludes {raw : Nat} (p : Placement) (h : transportOK raw p = true)
    (s : Realization raw) : False := by
  obtain ⟨hi,hkey,hedge,hunit,hcycle⟩ := transportOK_spec h
  let i : Fin 457 := ⟨p.index,hi⟩
  have hk : (DiskCovering.N30.Lower.B18.AreaPrices.entry i).key = p.sourceKey :=
    Option.some.inj ((DiskCovering.N30.Lower.B18.AreaPrices.keys_bound i).symm.trans hkey)
  let z := fun v : Vertex => mirror p.flip (s.z (p.atSite v))
  apply DiskCovering.N30.Lower.B18.AreaPrices.entry_excludes i z
  · intro e he
    have hw : e.1 ∈ wires p.sourceKey := by
      have hh := DiskCovering.N30.Lower.B18.AreaPrices.entry_rods i
      rw [hk] at hh
      unfold wires
      rw [hh]
      apply List.mem_map.mpr
      refine ⟨(e.1.1.val,e.1.2.val),List.mem_map.mpr ⟨e,he,rfl⟩,?_⟩
      simp [vertex,Nat.mod_eq_of_lt]
    exact (mirror_dist _ _ _).le.trans (s.rods _ (hedge _ hw))
  · intro e he
    rw [show sqNorm (z e.1) = sqNorm (s.z (p.atSite e.1)) from mirror_norm _ _]
    exact s.unit _ (hunit _ (price_anchor (DiskCovering.N30.Lower.B18.AreaPrices.entry i) (DiskCovering.N30.Lower.B18.AreaPrices.row_valid i) e he))
  · have area_eq : Energy.Graph.Physical.twiceArea anchorCycle z = Energy.Graph.Physical.twiceArea anchorCycle s.z := by
      have term (e : Edge) : cross (z e.1) (z e.2) =
          cross (s.z (p.oriented e).1) (s.z (p.oriented e).2) := by
        by_cases bit : p.flip = true
        · simp [z,mirror,Placement.oriented,Placement.edge,bit,cross]
          ring
        · simp [z,mirror,Placement.oriented,Placement.edge,bit,cross]
      unfold Energy.Graph.Physical.twiceArea
      simp_rw [term]
      have hp := (hcycle.map (fun e => cross (s.z e.1) (s.z e.2))).sum_eq
      simpa only [List.map_map,Function.comp_def] using hp
    rw [area_eq]
    exact s.area

end DiskCovering.N30.Lower.B18.Balanced
