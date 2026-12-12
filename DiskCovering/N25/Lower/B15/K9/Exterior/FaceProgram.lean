module

public import DiskCovering.N25.Lower.B15.K9.Exterior.FaceGap

@[expose] public section

/-! Simultaneous integer difference closure for the actual, common windows
of all central faces, with the same outer phases as the six/eight-rod rows. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.FaceProgram

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowProgram DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open scoped BigOperators

def anchors (L : Layout) (f : Finset Nat) : Finset (Fin 15) :=
  Finset.univ.filter fun z => (List.finRange 9).any
    (fun i => decide (i.val∈f) && L.sees i z)=true

def forced (L : Layout) (faces : Finset (Finset Nat)) (p : Fin 15 × Fin 15) : Bool :=
  faces.checkAny fun f =>
    let S := anchors L f
    decide (1<S.card) && DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.FaceGap.certifiedEnd S p.1 p.2

def pairs : List (Fin 15 × Fin 15) :=
  (List.finRange 15).flatMap fun a => (List.finRange 15).map fun b => (a,b)

def edge (p : Fin 15 × Fin 15) : Exact.Root.IntegerDifferenceBounds.Edge 15 :=
  ⟨p.1,p.2,ticks 3-seam p.1 p.2⟩

def cuts (L : Layout) (F : Finset (Finset Nat)) : List (Exact.Root.IntegerDifferenceBounds.Edge 15) :=
  ((pairs.filter (forced L F)).map edge)

def fails (L : Layout) (F : Finset (Finset Nat)) : Bool :=
  (Exact.Root.IntegerDifferenceBounds.close ((program L).map WindowReplay.Row.edge++cuts L F) base).isNone

noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

theorem anchor_original {s : ∀i : Fin D.size,Sector C D i} {L : Layout}
    (actual : Attached C D P s L) {f : Finset Nat} (_hf : f∈Core.NineCore.Actual.actualFaces C D P)
    {z : Fin 15} (hz : z∈anchors L f) :
    ∃ i : Fin D.size, D.vertex i∈Core.NineCore.Actual.transport C D P f ∧
      SwitchPaths.Sector.sees C D (s i) (original C hB z) := by
  obtain ⟨j,_,ok⟩ := List.any_eq_true.mp (Finset.mem_filter.mp hz).2
  obtain ⟨inFace,onShoulder⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.edge C D P j,?_,sees_original C D P hB actual j z onShoulder⟩
  have p := Core.NineCore.Actual.coreParameters C P
  have h := (Classification.GeneralCentralCoreActual.mem_transport C D p (Core.NineCore.shellVertex j) f).mpr
    (of_decide_eq_true inFace)
  change Core.NineCore.Actual.label C D P (Core.NineCore.shellVertex j)∈Core.NineCore.Actual.transport C D P f at h
  rw [Core.NineCore.Actual.label_shell] at h
  exact h

theorem paid (two : TwoSteps C) {s : ∀ i : Fin D.size,Sector C D i} {L : Layout}
    (actual : Attached C D P s L) (p : Fin 15 × Fin 15)
    (h : forced L (Core.NineCore.Actual.actualFaces C D P) p=true) :
    angle C hB (edge p).target-angle C hB (edge p).source≤((edge p).weight : ℝ) := by
  obtain ⟨f,hf,checked⟩ := (Finset.checkAny_eq_true _ _).mp h
  obtain ⟨card,rule⟩ := Bool.and_eq_true_iff.mp checked
  let g : VoronoiFace C.center :=
    ⟨_,(Finset.mem_filter.mp (Core.NineCore.Actual.actual_face_transport C D P hf)).1⟩
  have less := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.FaceGap.bound C D P hB two g s (anchors L f)
    (Finset.one_lt_card.mp (of_decide_eq_true card))
    (fun z hz => anchor_original C D P hB actual hf hz) rule
  change angle C hB p.2-angle C hB p.1≤((ticks 3-seam p.1 p.2 : Int) : ℝ)
  have h := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowFrame.real_gap C hB p.1 p.2
  rw [DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowFrame.gap,←DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowFrame.seam_eq] at h
  rw [Int.cast_sub,ticks_eq]
  have prod := mul_le_mul_of_nonneg_left less.le (show (0 : ℝ)≤(scale : ℝ) by norm_num [scale])
  linarith

include hB in
theorem excluded (two : TwoSteps C) {s : ∀ i : Fin D.size,Sector C D i} {L : Layout}
    (actual : Attached C D P s L) (bad : fails L (Core.NineCore.Actual.actualFaces C D P)=true) : False := by
  let F := Core.NineCore.Actual.actualFaces C D P
  let rs := (program L).map WindowReplay.Row.edge++cuts L F
  have cond (e : Exact.Root.IntegerDifferenceBounds.Edge 15) (mem : e∈rs) :
      angle C hB e.target-angle C hB e.source≤(e.weight : ℝ) := by
    rcases List.mem_append.mp mem with basic|face
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp basic
      exact edge_bound C D P hB two s _ (physical_rule C D P hB actual r (admitted L r hr))
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp face
      exact paid C D P hB two actual p (List.mem_filter.mp hp).2
  obtain ⟨m,eqn,_⟩ := Exact.Root.IntegerDifferenceBounds.close_preserves rs base (base_contains C hB) cond
  change (Exact.Root.IntegerDifferenceBounds.close rs base).isNone=true at bad
  simp [eqn] at bad

theorem component (two : TwoSteps C) :
    let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
    ∃ rev, (∑j,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev j)=15 ∧ (∀j,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev j≤4) ∧
      fails (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order s rev)
        (Core.NineCore.Actual.chords C D P) (Core.NineCore.Actual.neighbors C D P))
        (Core.NineCore.Actual.actualFaces C D P)=false := by
  dsimp only
  obtain ⟨rev,total,short,_⟩ := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.ordered_word C D P hB
  let s := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  cases h : fails (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.layout (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.word s rev) (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.order s rev)
      (Core.NineCore.Actual.chords C D P) (Core.NineCore.Actual.neighbors C D P))
      (Core.NineCore.Actual.actualFaces C D P)
  · exact ⟨rev,total,short,h⟩
  · exact (excluded C D P hB two (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SectorWord.chart C D P hB rev short) h).elim

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.FaceProgram
