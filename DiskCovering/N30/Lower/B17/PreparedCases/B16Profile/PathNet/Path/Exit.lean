module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Lookup
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Physical
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Lookup
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Physical

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Classification.SixteenProfile
open DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile (network)
open DiskCovering.N30.Lower.Classification (StrictModel)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile

private theorem exhaustive : ∀ k : Fin 177147,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.word k.val) 10=16 →
    k.val∈Net.Orbit.labels := by native_decide

/-- All three distributions of the two middle DSS faces are considered. For
each actual receiver word the original 152 rods transport to a checked stress. -/
theorem excludes_network (s : Fin 3) (t : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Word) (mass : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before t 10=16) (D : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.System s t) : False := by
  let k:=DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.key s t
  obtain ⟨bound,hs,ht⟩:=DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.decode s t
  have hit:=exhaustive ⟨k,bound⟩ (by simpa only [k,ht] using mass)
  obtain ⟨r,checked,⟨V⟩⟩:=Net.obtains hit
  have accepted : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Accept (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.source r.k) r.data:=DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.validate_sound checked
  have E : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.source k=DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.edge s t:=by unfold DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.source; change DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.edge (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.mode (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.key s t)) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.word (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.key s t))=_; rw [hs,ht]
  rw [E] at V
  exact V.lift_exclusion (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.excluded accepted) D.z D.pins D.pin
    (fun i=>(D.bounds i).2) (fun e=>D.rod _ (List.mem_ofFn.mpr ⟨e,rfl⟩))

/-- A true B16/29 competitor cannot have the non-triangular deep graph. -/
theorem path_excluded {ρ : ℝ} (M : StrictModel ρ) (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    {x y z : Fin M.diagram.m} (Z : deepSites M.diagram.center={x,y,z}) (xz : x≠z)
    (xy : VoronoiAdjacent M.diagram.center x y) (yz : VoronoiAdjacent M.diagram.center y z)
    (no : ¬VoronoiAdjacent M.diagram.center x z) : False := by
  obtain ⟨s,t,sum,⟨system⟩⟩:=network (M:=M) hn hb Z xz xy yz no
  exact excludes_network s t sum system

end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Classification.SixteenProfile
