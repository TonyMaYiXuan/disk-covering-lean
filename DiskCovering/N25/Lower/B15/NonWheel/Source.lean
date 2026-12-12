module

public import DiskCovering.N25.Lower.B15.NonWheel.Compatibility
public import DiskCovering.N25.Lower.B15.OwnerChord.Windows

@[expose] public section

/-! Every residual original covering supplies a single word, core, mark
and angle assignment. The mark and all core tests below concern those
same physical sites and the same order on the fifteen boundary cells. -/
namespace DiskCovering.N25.Lower.B15.NonWheel
open DiskCovering.N25.Lower.Classification K9.Exterior.NineExterior DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Classical
noncomputable section
variable {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : K9.Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15)

structure Source where
  map : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9
  reversed : Bool
  core : Core
  key : Fin 674
  word_eq : FaceWindows.W C D P hB map reversed=K9.Exterior.NineExterior.WordTest.digits (K9.Exterior.Words.NineExterior.Outer.data.keys.getD key.val 0)
  book : K9.Exterior.NineExterior.FanBook.Book C (K9.Exterior.NineExterior.FanBook.actualBook C D P hB map reversed)
  «matches» : Matches (K9.Exterior.NineExterior.FanBook.actualBook C D P hB map reversed) core
  feasible : FaceWindows.Feasible (FaceWindows.W C D P hB map reversed) core
    (FaceWindows.innerPhase C D P hB map reversed)
  compatible : core.compatible (FaceWindows.W C D P hB map reversed)=true
  short : K9.Exterior.NineExterior.Pocket.long core.faces=false
  nonWheel : ¬∀i : Fin 9,core.edge 9 (K9.Core.NineCore.shellVertex i)

theorem source : Nonempty (Source C D P hB) := by
  obtain ⟨V⟩ := DiskCovering.N25.Lower.B15.OwnerChord.windows C D P hB
  obtain ⟨m,_,⟨book⟩,⟨i,ident⟩,_⟩ := V.canonical
  obtain ⟨core,fits⟩ := matching C D P hB m V.reversed
  have step : K9.Exterior.NineExterior.SwitchPaths.TwoSteps C := fun _ _ e=>DiskCovering.N25.Lower.B15.OwnerChord.span_two C hB e
  refine ⟨⟨m,V.reversed,core,i,ident,book,fits,FaceWindows.actual C D P hB m V.reversed step
    fits V.bounded,compatible C D P hB m V.reversed fits,
    SourceFaces.short C D P hB m V.reversed fits,?_⟩⟩
  intro wheel
  apply K9.Exterior.WheelRoutes.NineExterior.original i ident book
  exact fun j=>(fits _ _).mp (wheel j)

end
end DiskCovering.N25.Lower.B15.NonWheel
