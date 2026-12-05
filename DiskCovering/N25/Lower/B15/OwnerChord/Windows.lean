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

namespace DiskCovering.N25.B15.OwnerChord

open Classification CentralPatchBoundary NineExterior NineExterior.SwitchPaths UnitDiskVoronoi
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

structure Windows where
  reversed : Bool
  summed : (∑ i,PhysicalWord.word (PhysicalWord.supporter C D P hB) reversed i)=15
  bounded : ∀ i,PhysicalWord.word (PhysicalWord.supporter C D P hB) reversed i≤4
  labels : CoreLabels (PhysicalWord.original C D P hB reversed)
  sector : ∀ i : Fin D.size, Sector C D i
  same : ∀ i a b, Sector.sees C D (sector i) a → Sector.sees C D (sector i) b → ShortTurn C 2 a b
  adjacent : ∀ i j, VoronoiAdjacent C.center (D.vertex i) (D.vertex j) →
    ∀ a b, Sector.sees C D (sector i) a → Sector.sees C D (sector j) b → ShortTurn C 3 a b
  face : ∀ f : VoronoiFace C.center, ∃ center : ℝ, ∀ i z, D.vertex i∈f.val →
    Sector.sees C D (sector i) z → ∃ u : ℝ, boundaryPoint u=C.boundary.switch z ∧
      |u-center|<(AngularCaps.cap 3 : ℝ)/2

  supportQuota : SupportQuota.check (PhysicalWord.supporter C D P hB)=true
  supportAngles : ∀k : Fin 14, ∀m : BoundaryPhase.CyclicMap 9,
    AngularRoles.matches (Angles.supports k).val (PhysicalWord.supporter C D P hB) (NineCore.Actual.actualFaces C D P) m=false
  projectedAngles : ∀k : Fin 23, ∀m : BoundaryPhase.CyclicMap 9,
    AngularRoles.matches (Endpoints.certified k).val (PhysicalWord.supporter C D P hB) (NineCore.Actual.actualFaces C D P) m=false
  localAngles : ∀k : Fin 57, ∀m : BoundaryPhase.CyclicMap 9,
    AngularRoles.matches (Angles.certified k).val (PhysicalWord.supporter C D P hB) (NineCore.Actual.actualFaces C D P) m=false
  marked : Nonempty (MarkedFans.Source C D sector)
  nonWheel : NineCore.Actual.neighbors C D P≠Finset.range 9
  shortPockets : Pocket.long (NineCore.Actual.actualFaces C D P)=false
  canonical :
    ∃m : BoundaryPhase.CyclicMap 9,
      Relabel.word C D P hB m (CanonicalWord.orientation m reversed)∈CanonicalWord.admissible ∧
      Nonempty (FanBook.Book C (FanBook.actualBook C D P hB m reversed)) ∧
      (∃ i : Fin 674, Relabel.word C D P hB m (CanonicalWord.orientation m reversed)=
        WordTest.digits (Words.Outer.data.keys.getD i.val 0)) ∧
      (∃ i : Fin 1305, Relabel.word C D P hB m (CanonicalWord.orientation m reversed)=
        WordTest.digits (Words.Patterns.data.words.getD i.val 0)) ∧
      (∃ x : Fin 15 → ℝ, WordCircuit.Realizes
        (Relabel.word C D P hB m (CanonicalWord.orientation m reversed)) x) ∧
      WindowReplay.fails (WindowProgram.program (NormalizedWindows.normalized
        (Relabel.word C D P hB m (CanonicalWord.orientation m reversed)) ∅ ∅))=false ∧
      CanonicalWord.Minimal (Relabel.word C D P hB m (CanonicalWord.orientation m reversed)) ∧
        Relabel.word C D P hB m (CanonicalWord.orientation m reversed)=
          CanonicalWord.atShell m (PhysicalWord.word (PhysicalWord.supporter C D P hB) reversed)
  sameOwnerChords :
    CommonSupport.compatible (PhysicalWord.word (PhysicalWord.supporter C D P hB) reversed)
      (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P)=true
  shoulderProgram :
    let a := PhysicalWord.supporter C D P hB
    WindowReplay.fails (WindowProgram.program (NormalizedWindows.normalized (PhysicalWord.word a reversed)
      (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P)))=false
  faceProgram :
    let a := PhysicalWord.supporter C D P hB
    FaceProgram.fails (SectorWord.layout (PhysicalWord.word a reversed) (PhysicalWord.order a reversed)
      (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P)) (NineCore.Actual.actualFaces C D P)=false

theorem windows : Nonempty (Windows C D P hB) := by
  have step : TwoSteps C := fun _ _ e => span_two C hB e
  obtain ⟨b,hb,hbound,⟨K⟩⟩ := PhysicalWord.ordered_word C D P hB
  let s := SectorWord.raw C D P hB b hbound
  let a := PhysicalWord.supporter C D P hB
  have paid := SectorWord.chart C D P hB b hbound
  have full := (C.full_central_of_budget (by rw [hB,P.shell,P.deep])).2
  obtain ⟨m,least,source⟩ := CanonicalWord.actual C D P hB b
  have admiss := CanonicalWord.member hbound hb m
  rw [←source] at admiss
  have actualWord := WordCircuit.actual C D P hB step m b hbound
  obtain ⟨wordIndex,hword⟩ := Words.surviving admiss least _ actualWord
  have residual := ResidualWords.original Words.Outer.data Words.Outer.actual_check C D P hB m
    (CanonicalWord.orientation m b) wordIndex hword
  obtain ⟨fan⟩ := FanBook.original C D P hB m b hbound
  have nonWheel : NineCore.Actual.neighbors C D P≠Finset.range 9 := by
    intro fullWheel
    obtain ⟨i,shape⟩ := residual
    exact WheelRoutes.original i shape fan (WheelFaces.spokes_of_neighbors C D P hB m b fullWheel)
  refine ⟨⟨b,hb,hbound,K,s,?_,?_,fun f => FaceWindow.common_arc C D P hB step f s,
    SupportQuota.original C D P hB,Angles.support_exclude C D P hB,Endpoints.exclude C D P hB,Angles.exclude C D P hB,MarkedFans.original C D hB full s,nonWheel,Pocket.short_pockets C D P,⟨m,admiss,⟨fan⟩,residual,⟨wordIndex,hword⟩,⟨_,actualWord⟩,CanonicalWindows.feasible C D P hB step m b hbound,least,source⟩,CommonSupport.original C D P hB b,?_,?_⟩⟩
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
  · match h : WindowReplay.fails (WindowProgram.program (NormalizedWindows.normalized (PhysicalWord.word a b)
        (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P))) with
    | false => exact h
    | true => exact (NormalizedWindows.excludes C D P hB step paid (PhysicalWord.seam a b) hbound h).elim
  · match h : FaceProgram.fails (SectorWord.layout (PhysicalWord.word a b) (PhysicalWord.order a b)
        (NineCore.Actual.chords C D P) (NineCore.Actual.neighbors C D P)) (NineCore.Actual.actualFaces C D P) with
    | false => exact h
    | true => exact (FaceProgram.excluded C D P hB step paid h).elim

end
end DiskCovering.N25.B15.OwnerChord
