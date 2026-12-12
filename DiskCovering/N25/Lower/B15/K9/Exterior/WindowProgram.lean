module

public import DiskCovering.N25.Lower.B15.K9.Exterior.WindowReplay

@[expose] public section

/-! Compile finite physical fan endpoints and true shell edges into original
six- and eight-rod switch inequalities. The labels share one outer seam. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowProgram

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay SupportOrder.NineExterior
open scoped BigOperators

structure Layout where
  first : Fin 9 → Fin 15
  steps : Fin 9 → Nat
  linked : Fin 9 → Fin 9 → Bool

def Layout.sees (L : Layout) (i : Fin 9) (z : Fin 15) : Bool := decide
  ((z.val+1)%15=(L.first i).val ∨ SupportOrder.NineExterior.Arc.position (L.first i) z≤L.steps i)

def Layout.admits (L : Layout) (r : Row) : Bool := match r.kind with
  | .rise => decide (width r.a r.b=1)
  | .monotone => decide (width r.a r.b=1)
  | .same i => r.budget && (L.sees i r.a && L.sees i r.b)
  | .linked i j => r.budget && (L.linked i j && (L.sees i r.a && L.sees j r.b))

def kinds : List DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay.Kind :=
  [.rise,.monotone] ++ (List.finRange 9).map DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay.Kind.same ++
    (List.finRange 9).flatMap (fun i => (List.finRange 9).map (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay.Kind.linked i))

def program (L : Layout) : List Row :=
  (List.finRange 15).flatMap fun a => (List.finRange 15).flatMap fun b =>
    (kinds.map fun k => (⟨a,b,k⟩ : Row)).filter L.admits

theorem admitted (L : Layout) (r : Row) (inProgram : r∈program L) : L.admits r=true := by
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp inProgram
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
  exact (List.mem_filter.mp hb).2

noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

structure AttachedAt (v : Fin 9 → Fin D.size) (s : ∀i : Fin D.size,Sector C D i) (L : Layout) : Prop where
  first : ∀i, (L.first i).val=(s (v i)).start.val
  width : ∀i, L.steps i=(s (v i)).steps
  link : ∀ i j, L.linked i j=true →
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent C.center (D.vertex (v i)) (D.vertex (v j))

abbrev Attached (s : ∀i : Fin D.size,Sector C D i) (L : Layout) : Prop :=
  AttachedAt C D (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P) s L

theorem sees_at {v : Fin 9 → Fin D.size} {s : ∀i : Fin D.size,Sector C D i} {L : Layout}
    (actual : AttachedAt C D v s L) (i : Fin 9) (z : Fin 15) (h : L.sees i z=true) :
    SwitchPaths.Sector.sees C D (s (v i)) (original C hB z) := by
  let t := s (v i)
  rcases (of_decide_eq_true h : (z.val+1)%15=(L.first i).val ∨
      SupportOrder.NineExterior.Arc.position (L.first i) z≤L.steps i) with front|inside
  · left
    apply Fin.ext
    change ((original C hB z).val+1)%C.boundary.count=t.start.val
    simpa only [original,Fin.val_cast,hB,actual.first] using front
  · right
    have le : SupportOrder.NineExterior.Arc.position t.start (original C hB z)≤t.steps := by
      simpa only [SupportOrder.NineExterior.Arc.position,t,actual.first,actual.width,original,Fin.val_cast,hB] using inside
    exact ⟨_,le,(SupportOrder.NineExterior.Arc.point_position t.start _).symm⟩

theorem sees_original {s : ∀i : Fin D.size,Sector C D i} {L : Layout}
    (actual : Attached C D P s L) (i : Fin 9) (z : Fin 15) (h : L.sees i z=true) :
    SwitchPaths.Sector.sees C D (s (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P i)) (original C hB z) :=
  sees_at C D hB actual i z h

theorem physical_rule {s : ∀i : Fin D.size,Sector C D i} {L : Layout}
    (actual : Attached C D P s L) (r : Row) (hr : L.admits r=true) :
    Role C D P hB s r := by
  cases eqn : r.kind with
  | rise =>
    simp only [Layout.admits,eqn,decide_eq_true_eq] at hr
    simpa only [Role,eqn] using hr.le
  | monotone => simp only [Role,eqn]
  | same i =>
    obtain ⟨cost,a,b⟩ := (by simpa only [Layout.admits,eqn,Bool.and_eq_true_iff] using hr :
      r.budget=true ∧ L.sees i r.a=true ∧ L.sees i r.b=true)
    simp only [Role,eqn]
    exact ⟨cost,sees_original C D P hB actual i r.a a,sees_original C D P hB actual i r.b b⟩
  | linked i j =>
    obtain ⟨cost,e,a,b⟩ := (by simpa only [Layout.admits,eqn,Bool.and_eq_true_iff] using hr :
      r.budget=true ∧ L.linked i j=true ∧ L.sees i r.a=true ∧ L.sees j r.b=true)
    simp only [Role,eqn]
    exact ⟨cost,actual.link i j e,sees_original C D P hB actual i r.a a,
      sees_original C D P hB actual j r.b b⟩

include hB in
theorem excludes (two : TwoSteps C) {s : ∀i : Fin D.size,Sector C D i} {L : Layout}
    (actual : Attached C D P s L) (bad : fails (program L)=true) : False :=
  DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay.impossible C D P hB two s (program L) bad
    (fun r hr => physical_rule C D P hB actual r (admitted L r hr))

def originalLayout (s : ∀i : Fin D.size,Sector C D i) : Layout where
  first i := Fin.cast hB (s (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P i)).start
  steps i := (s (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P i)).steps
  linked i j := by
    classical
    exact decide (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent C.center (D.vertex (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P i))
      (D.vertex (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P j)))

theorem original_attached (s : ∀i : Fin D.size,Sector C D i) :
    Attached C D P s (originalLayout C D P hB s) := by
  classical
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ h => of_decide_eq_true h⟩

theorem survives (two : TwoSteps C) (s : ∀i : Fin D.size,Sector C D i) :
    fails (program (originalLayout C D P hB s))=false := by
  cases h : fails (program (originalLayout C D P hB s))
  · rfl
  · exact (excludes C D P hB two (original_attached C D P hB s) h).elim

/-- One physical state provides both the ordered gap word and every
original short-chord row. The central and exterior labels are shared. -/
theorem original_state (two : TwoSteps C) :
    ∃ rev, ∃ s : ∀ i : Fin D.size,Sector C D i,
      (∑ j, DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev j)=15 ∧
      (∀j, DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) rev j≤4) ∧
      Nonempty (CoreLabels (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.original C D P hB rev)) ∧
      fails (program (originalLayout C D P hB s))=false := by
  obtain ⟨rev,total,short,faces⟩ := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.ordered_word C D P hB
  let s := fun i => Classical.choice (sector_exists C D hB i)
  exact ⟨rev,s,total,short,faces,survives C D P hB two s⟩

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowProgram
