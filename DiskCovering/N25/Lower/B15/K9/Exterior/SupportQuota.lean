module

public import DiskCovering.N25.Lower.B15.K9.Exterior.AngularPatch

@[expose] public section

/-! The same actual external owner can meet at most four original shell
sites. This imposes a finite restriction on its occurrences among the nine OSS faces. -/
namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SupportQuota

open DiskCovering.N25.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

def neighbors (a : Fin 9→Fin 15) (p : Fin 15) : Finset (Fin 9) :=
  Finset.univ.filter (fun i => a i=p ∨ a (prevShell i)=p)

def check (a : Fin 9→Fin 15) : Bool :=
  (List.finRange 15).all (fun j => decide ((neighbors a j).card≤4))

theorem original {ρ : ℝ} (C : Prepared25 ρ) (D : Data C.center C.centralBlock)
    (P : Core.NineCore.Actual.Parameters C) (hB : C.boundary.count=15) :
    check (DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB)=true := by
  classical
  apply List.all_eq_true.mpr
  intro j _
  apply decide_eq_true
  let a := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.PhysicalWord.supporter C D P hB
  let p := Fin.cast hB.symm j
  let v := DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.shell C D P
  let N := C.centralShell.filter (VoronoiAdjacent C.center (C.boundary.owner p))
  have quota := C.block_outer_neighbor_quota C.centralCutData
    ((C.boundary.owner_range (C.boundary.owner p)).2 ⟨p,rfl⟩)
  change N.card+5≤C.centralShell.card at quota
  rw [P.shell] at quota
  have mapped (i : Fin 9) (hi : a i=j) : DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.RimTurns.owner C D P i=p :=
    Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) hi)
  have subset : (neighbors a j).image v⊆N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨D.vertex_mem _,?_⟩
    rcases (Finset.mem_filter.mp hi).2 with right|left
    · simpa only [mapped i right] using DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.support_left C D P i
    · simpa only [mapped _ left,DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.next_prev] using DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.AngularPatch.support_right C D P (prevShell i)
  have inj : Function.Injective v := fun i j h =>
    Fin.ext (congrArg (Fin.val : Fin D.size → ℕ) (D.vertex.injective h))
  have bound := Finset.card_le_card subset
  rw [Finset.card_image_of_injective _ inj] at bound
  dsimp only [a] at bound
  omega

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SupportQuota
