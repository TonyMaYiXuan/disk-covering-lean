module

public import DiskCovering.N30.Lower.B18.Planar.Mesh.Raw

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter

/-- Read the sorted integer names of the original sites in the identity frame. -/
def vertices (t : Finset Site) := (Planar.Mesh.B18Actual.RawMesh.label t).map (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.decode Planar.Mesh.B18Actual.RawMesh.zero)

/-- Decode the sorted rows in the identity frame. Both levels use finite sorting. -/
def tiles (F : Finset (Finset Site)) :=
  (Planar.Mesh.B18Actual.RawMesh.rows F).map (fun ns=>(ns.map (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.decode Planar.Mesh.B18Actual.RawMesh.zero)).toFinset)

theorem vertices_read (t : Finset Site) : (vertices t).toFinset=t:=Planar.Mesh.B18Actual.RawMesh.read t

theorem tiles_read (F : Finset (Finset Site)) : (tiles F).toFinset=F:=by
  ext t
  constructor
  · intro hit
    obtain ⟨l,hl,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hit)
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (by simpa only [Planar.Mesh.B18Actual.RawMesh.rows,Finset.mem_sort] using hl)
    simpa only [Planar.Mesh.B18Actual.RawMesh.read] using hv
  · intro hit
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨Planar.Mesh.B18Actual.RawMesh.label t,?_,Planar.Mesh.B18Actual.RawMesh.read t⟩
    simpa only [Planar.Mesh.B18Actual.RawMesh.rows,Finset.mem_sort] using Finset.mem_image_of_mem Planar.Mesh.B18Actual.RawMesh.label hit

end DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceLists
