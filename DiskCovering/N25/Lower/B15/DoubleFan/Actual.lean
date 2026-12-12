module

public import DiskCovering.N25.Lower.B15.DoubleFan.Response
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

namespace DiskCovering.N25.Lower.B15.DoubleFan
open Root (radius_lt_upper)

open DiskCovering.N25.Lower.Classification

abbrev SourceNode := Classification.B16CandidateSource.Vertex 15 25 33

def sourceNode (v : Fin (15+58)) : SourceNode :=
  if h : v.val<15 then .anchor ⟨v.val,h⟩
  else if j : v.val<40 then .center ⟨v.val-15,by omega⟩
  else .face ⟨v.val-40,by have := v.isLt; omega⟩

@[simp] theorem sourceNode_anchor (i : Fin 15) : sourceNode (Fin.castAdd 58 i) = .anchor i := by
  simp only [sourceNode, Fin.val_castAdd, i.isLt, dite_eq_left]

/-- The numbering identifies fifteen actual switches, the twenty-five original
sites and thirty-three original face witnesses. A common rigid motion permits
either orientation of the labels. Every incidence is on the same labeling. -/
structure Actual {ρ : ℝ} (C : Prepared25 ρ) where
  graph : Fin 12
  labels : Classification.B16CandidateSource.Labeling C.toPreparedRadialCover 15 25 33
  frame : Point → Point
  frame_sq : ∀ x y, sqDist (frame x) (frame y) = sqDist x y
  turns : Fin 15 → ℝ
  anchors : ∀ i, frame (labels.point (.anchor i)) = DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (turns i)
  gaps : ∀ i, 0 ≤ PhaseGram.trueGap turns i ∧ PhaseGram.trueGap turns i ≤ (PhaseGram.cap : ℝ)
  incidence : ∀ e, labels.Incidence
    (sourceNode ((ends graph e).1), sourceNode ((ends graph e).2))

/-- The geometric classifier only has to identify original sites, faces and
switch indices. The frame, its metric identity and the whole gap simplex then
follow from the actual boundary cycle. -/
noncomputable def physicalLabels {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (sites : Fin 25 ↪ Fin C.m)
    (faces : Fin 33 → DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace C.center) :
    Classification.B16CandidateSource.Labeling C.toPreparedRadialCover 15 25 33 where
  cycle := C.boundary
  anchorIndex := {
    toFun := fun i => Fin.cast hB.symm ⟨m.index i.val,m.index_lt i.val⟩
    inj' := by
      intro i j h
      have he := congrArg Fin.val h
      change m.index i.val = m.index j.val at he
      apply Fin.ext
      have := m.shift.isLt
      have := i.isLt
      have := j.isLt
      cases hs : m.reversed <;> simp [DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,hs] at he <;> omega }
  siteIndex := sites
  face := faces

noncomputable def fromOriginal {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (k : Fin 12) (sites : Fin 25 ↪ Fin C.m)
    (faces : Fin 33 → DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace C.center)
    (hrow : ∀ e, (physicalLabels C hB m sites faces).Incidence
      (sourceNode ((ends k e).1),sourceNode ((ends k e).2))) : Actual C where
  graph := k
  labels := physicalLabels C hB m sites faces
  frame := fun x => m.frame (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C.boundary) x)
  frame_sq := by
    intro x y
    rw [m.frame_sqDist,(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist C.boundary)]
  turns := fun i => m.turn (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) i.val
  anchors := by
    intro i
    change m.frame _ ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C.boundary) (C.boundary.switch
      (Fin.cast hB.symm ⟨m.index i.val, m.index_lt i.val⟩))) = _
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch C.boundary)]
    exact m.frame_point (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) i.val
  gaps := by
    intro i
    let t := (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary)
    have ht : t 15=t 0+1 := by
      dsimp [t]
      rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C.boundary) (le_of_eq hB),(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_zero C.boundary),zero_add]
    let j : Fin C.boundary.count := Fin.cast hB.symm ⟨m.gapIndex i,m.gapIndex_lt i⟩
    have he : PhaseGram.trueGap (fun a : Fin 15 => m.turn t a.val) i =
        m.turn t (i.val+1)-m.turn t i.val := by
      by_cases h : i=14
      · subst i
        change (m.turn t 0-m.turn t 14)+1=m.turn t 15-m.turn t 14
        rw [m.turn_period t]
        ring
      · have hlt : i.val+1<15 := by
          have := i.isLt
          have hn : i.val≠14 := fun q => h (Fin.ext q)
          omega
        have hi : (i+1).val=i.val+1 := by
          change (i.val+1)%15=i.val+1
          exact Nat.mod_eq_of_lt hlt
        simp [PhaseGram.trueGap,h,hi]
    rw [he,m.turn_step t ht]
    have hj : t (m.gapIndex i+1)-t (m.gapIndex i)=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) j := by
      change _ = (if m.gapIndex i+1<C.boundary.count then t (m.gapIndex i+1)
        else 1)-t (m.gapIndex i)
      by_cases h : m.gapIndex i+1<C.boundary.count
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact congrArg (fun y => y-t (m.gapIndex i))
          ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C.boundary) (Nat.le_of_not_gt h))
    rw [hj]
    refine ⟨((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_pos C.boundary) _).le,?_⟩
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq C.boundary)]
    exact (C.gap_lt_cap _).le
  incidence := hrow

def OriginalOccurs {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=15) : Prop :=
  ∃ (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (k : Fin 12) (sites : Fin 25 ↪ Fin C.m)
    (faces : Fin 33 → DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace C.center),
    ∀ e, (physicalLabels C hB m sites faces).Incidence
      (sourceNode ((ends k e).1),sourceNode ((ends k e).2))

theorem Actual.impossible {ρ : ℝ} {C : Prepared25 ρ} (D : Actual C) : False := by
  let z := fun v => D.frame (D.labels.point (sourceNode v))
  have ha (i : Fin 15) : z (Fin.castAdd 58 i) = DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (D.turns i) := by
    simpa only [z,sourceNode_anchor] using D.anchors i
  have he (e : Fin 129) : sqDist (z ((ends D.graph e).1)) (z ((ends D.graph e).2)) ≤ ρ^2 := by
    dsimp only [z]
    rw [D.frame_sq]
    have hrod := D.labels.rod_sq_le (D.incidence e)
    dsimp only at hrod
    exact hrod
  have hl := double_fan_lower D.graph D.turns z (ρ^2) ha he D.gaps
  have hsize := C.radius_lt.trans radius_lt_upper
  have hρ := C.cover.1
  have hp := mul_pos (sub_pos.mpr hsize)
    (show 0 < (23914631173811/100000000000000 : ℝ) + ρ by linarith)
  norm_num [PhaseGram.floorSquared] at hl
  nlinarith only [hl,hp]

end DiskCovering.N25.Lower.B15.DoubleFan
