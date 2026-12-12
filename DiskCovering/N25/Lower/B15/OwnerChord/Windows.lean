module

public import DiskCovering.N25.Lower.B15.OwnerChord.Actual
public import DiskCovering.N25.Lower.B15.K9.Exterior.WheelRoutes.Catalog
public import DiskCovering.N25.Lower.B15.K9.Exterior.Endpoints.Catalog
public import DiskCovering.N25.Lower.B15.K9.Exterior.Angles.Catalog
public import DiskCovering.N25.Lower.B15.K9.Exterior.SupportQuota
public import DiskCovering.N25.Lower.B15.K9.Exterior.FanBook
public import DiskCovering.N25.Lower.B15.K9.Exterior.OrderedWord

@[expose] public section

/-! Every nine-shell switch and every shoulder of a fixed original face
uses the same short-sector incidences from the actual covering. -/

namespace DiskCovering.N25.Lower.B15.OwnerChord

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary K9.Exterior.NineExterior K9.Exterior.NineExterior.SwitchPaths DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : K9.Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

structure Windows where
  reversed : Bool
  summed : (∑ i,K9.Exterior.NineExterior.PhysicalWord.word (K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) reversed i)=15
  bounded : ∀ i,K9.Exterior.NineExterior.PhysicalWord.word (K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) reversed i≤4
  labels : CoreLabels (K9.Exterior.NineExterior.PhysicalWord.original C D P hB reversed)
  sector : ∀ i : Fin D.size, Sector C D i
  same : ∀ i a b, K9.Exterior.NineExterior.SwitchPaths.Sector.sees C D (sector i) a → K9.Exterior.NineExterior.SwitchPaths.Sector.sees C D (sector i) b → ShortTurn C 2 a b
  adjacent : ∀ i j, VoronoiAdjacent C.center (D.vertex i) (D.vertex j) →
    ∀ a b, K9.Exterior.NineExterior.SwitchPaths.Sector.sees C D (sector i) a → K9.Exterior.NineExterior.SwitchPaths.Sector.sees C D (sector j) b → ShortTurn C 3 a b
  face : ∀ f : VoronoiFace C.center, ∃ center : ℝ, ∀ i z, D.vertex i∈f.val →
    K9.Exterior.NineExterior.SwitchPaths.Sector.sees C D (sector i) z → ∃ u : ℝ, boundaryPoint u=C.boundary.switch z ∧
      |u-center|<(Classification.AngularCaps.cap 3 : ℝ)/2

  supportQuota : K9.Exterior.NineExterior.SupportQuota.check (K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB)=true
  supportAngles : ∀k : Fin 14, ∀m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9,
    K9.Exterior.NineExterior.AngularRoles.matches (K9.Exterior.Angles.NineExterior.supports k).val (K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) (K9.Core.NineCore.Actual.actualFaces C D P) m=false
  projectedAngles : ∀k : Fin 23, ∀m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9,
    K9.Exterior.NineExterior.AngularRoles.matches (K9.Exterior.Endpoints.NineExterior.certified k).val (K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) (K9.Core.NineCore.Actual.actualFaces C D P) m=false
  localAngles : ∀k : Fin 57, ∀m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9,
    K9.Exterior.NineExterior.AngularRoles.matches (K9.Exterior.Angles.NineExterior.certified k).val (K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) (K9.Core.NineCore.Actual.actualFaces C D P) m=false
  marked : Nonempty (K9.Exterior.NineExterior.MarkedFans.Source C D sector)
  nonWheel : K9.Core.NineCore.Actual.neighbors C D P≠Finset.range 9
  shortPockets : K9.Exterior.NineExterior.Pocket.long (K9.Core.NineCore.Actual.actualFaces C D P)=false
  canonical :
    ∃m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9,
      K9.Exterior.NineExterior.Relabel.word C D P hB m (K9.Exterior.NineExterior.CanonicalWord.orientation m reversed)∈K9.Exterior.NineExterior.CanonicalWord.admissible ∧
      Nonempty (K9.Exterior.NineExterior.FanBook.Book C (K9.Exterior.NineExterior.FanBook.actualBook C D P hB m reversed)) ∧
      (∃ i : Fin 674, K9.Exterior.NineExterior.Relabel.word C D P hB m (K9.Exterior.NineExterior.CanonicalWord.orientation m reversed)=
        K9.Exterior.NineExterior.WordTest.digits (K9.Exterior.Words.NineExterior.Outer.data.keys.getD i.val 0)) ∧
      (∃ i : Fin 1305, K9.Exterior.NineExterior.Relabel.word C D P hB m (K9.Exterior.NineExterior.CanonicalWord.orientation m reversed)=
        K9.Exterior.NineExterior.WordTest.digits (K9.Exterior.Words.NineExterior.Patterns.data.words.getD i.val 0)) ∧
      (∃ x : Fin 15 → ℝ, K9.Exterior.NineExterior.WordCircuit.Realizes
        (K9.Exterior.NineExterior.Relabel.word C D P hB m (K9.Exterior.NineExterior.CanonicalWord.orientation m reversed)) x) ∧
      K9.Exterior.NineExterior.WindowReplay.fails (K9.Exterior.NineExterior.WindowProgram.program (K9.Exterior.NineExterior.NormalizedWindows.normalized
        (K9.Exterior.NineExterior.Relabel.word C D P hB m (K9.Exterior.NineExterior.CanonicalWord.orientation m reversed)) ∅ ∅))=false ∧
      K9.Exterior.NineExterior.CanonicalWord.Minimal (K9.Exterior.NineExterior.Relabel.word C D P hB m (K9.Exterior.NineExterior.CanonicalWord.orientation m reversed)) ∧
        K9.Exterior.NineExterior.Relabel.word C D P hB m (K9.Exterior.NineExterior.CanonicalWord.orientation m reversed)=
          K9.Exterior.NineExterior.CanonicalWord.atShell m (K9.Exterior.NineExterior.PhysicalWord.word (K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) reversed)
  sameOwnerChords :
    K9.Exterior.NineExterior.CommonSupport.compatible (K9.Exterior.NineExterior.PhysicalWord.word (K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB) reversed)
      (K9.Core.NineCore.Actual.chords C D P) (K9.Core.NineCore.Actual.neighbors C D P)=true
  shoulderProgram :
    let a := K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
    K9.Exterior.NineExterior.WindowReplay.fails (K9.Exterior.NineExterior.WindowProgram.program (K9.Exterior.NineExterior.NormalizedWindows.normalized (K9.Exterior.NineExterior.PhysicalWord.word a reversed)
      (K9.Core.NineCore.Actual.chords C D P) (K9.Core.NineCore.Actual.neighbors C D P)))=false
  faceProgram :
    let a := K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
    K9.Exterior.NineExterior.FaceProgram.fails (K9.Exterior.NineExterior.SectorWord.layout (K9.Exterior.NineExterior.PhysicalWord.word a reversed) (K9.Exterior.NineExterior.PhysicalWord.order a reversed)
      (K9.Core.NineCore.Actual.chords C D P) (K9.Core.NineCore.Actual.neighbors C D P)) (K9.Core.NineCore.Actual.actualFaces C D P)=false

theorem windows : Nonempty (Windows C D P hB) := by
  have step : TwoSteps C := fun _ _ e => span_two C hB e
  obtain ⟨b,hb,hbound,⟨K⟩⟩ := K9.Exterior.NineExterior.PhysicalWord.ordered_word C D P hB
  let s := K9.Exterior.NineExterior.SectorWord.raw C D P hB b hbound
  let a := K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  have paid := K9.Exterior.NineExterior.SectorWord.chart C D P hB b hbound
  have full := (C.full_central_of_budget (by rw [hB,P.shell,P.deep])).2
  obtain ⟨m,least,source⟩ := K9.Exterior.NineExterior.CanonicalWord.actual C D P hB b
  have admiss := K9.Exterior.NineExterior.CanonicalWord.member hbound hb m
  rw [←source] at admiss
  have actualWord := K9.Exterior.NineExterior.WordCircuit.actual C D P hB step m b hbound
  obtain ⟨wordIndex,hword⟩ := K9.Exterior.Words.NineExterior.surviving admiss least _ actualWord
  have residual := K9.Exterior.NineExterior.ResidualWords.original K9.Exterior.Words.NineExterior.Outer.data K9.Exterior.Words.NineExterior.Outer.actual_check C D P hB m
    (K9.Exterior.NineExterior.CanonicalWord.orientation m b) wordIndex hword
  obtain ⟨fan⟩ := K9.Exterior.NineExterior.FanBook.original C D P hB m b hbound
  have nonWheel : K9.Core.NineCore.Actual.neighbors C D P≠Finset.range 9 := by
    intro fullWheel
    obtain ⟨i,shape⟩ := residual
    exact K9.Exterior.WheelRoutes.NineExterior.original i shape fan (K9.Exterior.NineExterior.WheelFaces.spokes_of_neighbors C D P hB m b fullWheel)
  refine ⟨⟨b,hb,hbound,K,s,?_,?_,fun f => K9.Exterior.NineExterior.FaceWindow.common_arc C D P hB step f s,
    K9.Exterior.NineExterior.SupportQuota.original C D P hB,K9.Exterior.Angles.NineExterior.support_exclude C D P hB,K9.Exterior.Endpoints.NineExterior.exclude C D P hB,K9.Exterior.Angles.NineExterior.exclude C D P hB,K9.Exterior.NineExterior.MarkedFans.original C D hB full s,nonWheel,K9.Exterior.NineExterior.Pocket.short_pockets C D P,⟨m,admiss,⟨fan⟩,residual,⟨wordIndex,hword⟩,⟨_,actualWord⟩,K9.Exterior.NineExterior.CanonicalWindows.feasible C D P hB step m b hbound,least,source⟩,K9.Exterior.NineExterior.CommonSupport.original C D P hB b,?_,?_⟩⟩
  · intro i x y hx hy
    apply angular_gap C 2 x y (turn_cos C x y)
    change _ ≤ 2 * ((3 : ℕ) : ℝ) * ρ
    norm_num
    exact six_rods C D hB full step (s i) hx hy
  · intro i j edge x y hx hy
    apply angular_gap C 3 x y (turn_cos C x y)
    change _ ≤ 2 * ((4 : ℕ) : ℝ) * ρ
    norm_num
    exact eight_rods C D hB full step (s i) (s j) edge hx hy
  · match h : K9.Exterior.NineExterior.WindowReplay.fails (K9.Exterior.NineExterior.WindowProgram.program (K9.Exterior.NineExterior.NormalizedWindows.normalized (K9.Exterior.NineExterior.PhysicalWord.word a b)
        (K9.Core.NineCore.Actual.chords C D P) (K9.Core.NineCore.Actual.neighbors C D P))) with
    | false => exact h
    | true => exact (K9.Exterior.NineExterior.NormalizedWindows.excludes C D P hB step paid (K9.Exterior.NineExterior.PhysicalWord.seam a b) hbound h).elim
  · match h : K9.Exterior.NineExterior.FaceProgram.fails (K9.Exterior.NineExterior.SectorWord.layout (K9.Exterior.NineExterior.PhysicalWord.word a b) (K9.Exterior.NineExterior.PhysicalWord.order a b)
        (K9.Core.NineCore.Actual.chords C D P) (K9.Core.NineCore.Actual.neighbors C D P)) (K9.Core.NineCore.Actual.actualFaces C D P) with
    | false => exact h
    | true => exact (K9.Exterior.NineExterior.FaceProgram.excluded C D P hB step paid h).elim

end
end DiskCovering.N25.Lower.B15.OwnerChord
