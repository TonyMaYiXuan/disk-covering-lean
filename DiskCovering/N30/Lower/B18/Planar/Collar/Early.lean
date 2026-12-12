module

public import DiskCovering.N30.Lower.B18.Planar.Mesh.Restriction

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.CollarEarly
open K10.B18Actual.TenOuter DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

def rows (W : Word) := Mesh.B18Actual.RawMesh.rows (Caps.B18Actual.CapAnnulus.annulus W)

private theorem included {F G : Finset (Finset Site)} (sub : F⊆G) :
    ∀f∈Mesh.B18Actual.RawMesh.rows F,f∈Mesh.B18Actual.RawMesh.rows G := by
  intro f h
  obtain ⟨s,member,rfl⟩:=Finset.mem_image.mp (by simpa only [Mesh.B18Actual.RawMesh.rows,Finset.mem_sort] using h)
  simpa only [Mesh.B18Actual.RawMesh.rows,Finset.mem_sort] using Finset.mem_image_of_mem Mesh.B18Actual.RawMesh.label (sub member)

private theorem bounds (W : Word) : ∀f∈rows W,∀v∈f,v<48 := by
  intro r h v hv
  obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp (by simpa only [rows,Mesh.B18Actual.RawMesh.rows,Finset.mem_sort] using h)
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp (by simpa only [Mesh.B18Actual.RawMesh.label,Finset.mem_sort] using hv)
  rcases a with i|(j|b)
  · change 18+i.val<48;omega
  · change 36+j.val<48;omega
  · cases b <;> decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)
local notation "W" => originalWord M P hk whole

include whole hb in
theorem original (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    ∃F : Lenses.B18Actual.LensWindows.Frame M.diagram.rho (rows W),∃N : Fans.Window.B18Actual.FanMount.Network 18 (K9.Shell.B18Actual.NineSource.wireRows (rows W)),
      ∀i,N.phase i=Fans.Window.B18Actual.FanMount.lifted F.phase i := by
  let S:=K10.B18Actual.TenFaceMap.source M P hk whole x y
  obtain ⟨T⟩:=Mesh.B18Actual.RawMesh.table M P hk whole hb x y hm pair edge
  have sub : Caps.B18Actual.CapAnnulus.annulus W⊆S:=by
    intro t mem
    rcases Finset.mem_union.mp mem with a|b
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ a)
    · exact Finset.mem_union_right _ b
  exact Mesh.B18Actual.MeshRestriction.frames (included sub) (bounds W) T

include whole hb in
/-- All central disks that share this original collar inherit the same
checked negative-cycle test without realizing any particular central shape. -/
theorem ordinary (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (uses : List Fans.Window.B18Actual.FanClosure.Hint) : Fans.Window.B18Actual.FanClosure.negative (rows W) uses=false := by
  obtain ⟨F,N,same⟩:=original M P hk whole hb x y hm pair edge
  exact Bool.eq_false_iff.mpr (fun bad=>Fans.Window.B18Actual.FanClosure.excludes_cycle F N same uses bad)

include whole hb in
theorem radial (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (uses : List Fans.Window.B18Actual.FanClosure.Hint) (sites : Radial.B18Actual.RadialSite.Four) :
    Fans.Window.B18Actual.FanClosure.verify (rows W) uses sites=false := by
  obtain ⟨F,N,same⟩:=original M P hk whole hb x y hm pair edge
  exact Bool.eq_false_iff.mpr (fun bad=>Fans.Window.B18Actual.FanClosure.excludes_frame F N same uses sites bad)

end
end DiskCovering.N30.Lower.B18.Planar.Collar.B18Actual.CollarEarly
