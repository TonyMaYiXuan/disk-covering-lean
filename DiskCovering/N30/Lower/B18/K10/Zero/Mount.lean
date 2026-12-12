module

public import DiskCovering.N30.Lower.B18.K10.Zero.Corner

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroMount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget Stars.B18Actual.TenStarGeometry B16.StarFaceGeometry
open scoped Classical

structure Corner where
  hub : Site
  link : Fin 4→Site

def Corner.row (z : Corner) (j : Fin 4) : Tile:={z.hub,z.link j,z.link (j+1)}
def Corner.valid (z : Corner) (S : Finset Tile) :=
  decide (Function.Injective z.link ∧ (∀j,z.hub≠z.link j) ∧ (∀j,z.row j∈S))

/-- Index two is the unchanged owner at the empty receiver. Index zero may be a
true deep site or the opposite shell vertex of the two-triangle cap. -/
def receiver (w : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Word) (i : Fin 10) (apex : Site) : Corner :=
  ⟨shell i,![apex,shell (i-1),own («prefix» w i.val),shell (i+1)]⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
variable {S : Finset Tile} (A : Chart M T hb S)

def mounted (z : Corner) (ok : z.valid S=true) (j : Fin 4) : M.diagram.Face:=
  A.face ⟨z.row j,(of_decide_eq_true ok).2.2 j⟩

/-- All four terms live on the same original chart used for the global face and angle account. -/
theorem physical (z : Corner) (ok:z.valid S=true) (q ceiling : ℚ) {depth : Nat}
    (checked : K9.Shell.Zero.B18Actual.NineZeroTurns.check q ceiling depth 0 6.2832=true) :
    DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCorner.bill M.diagram (I ∘ z.link) (mounted M T hb A z ok) q≤(ceiling:ℝ)+1.277634:=by
  obtain ⟨unique,away,hits⟩:=of_decide_eq_true ok
  let f:=mounted M T hb A z ok
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  refine DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCorner.physical M.diagram (I z.hub) (I ∘ z.link) f (inj.comp unique)
    (fun j=>inj.ne (away j)) ?_ q ceiling checked
  intro j
  simpa [f,mounted,Corner.row,Function.comp_apply] using A.source ⟨z.row j,hits j⟩

end
end DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroMount
