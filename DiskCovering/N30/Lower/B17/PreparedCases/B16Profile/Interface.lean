module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Model
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.Lookup
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Model
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Proofs.Lookup

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification (StrictModel)

private theorem every_rim : ∀ k : Fin 236196,DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.before (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.word k.val) 10=16 →
    k.val∈TriangleNet.Proofs.Classification.SixteenProfile.Net.Orbit.labels := by native_decide

/-- For each actual 29-site diagram with sixteen owners, the K11 sector, the
three-deep path and the filled three-deep triangle exhaust its possible cores. -/
theorem no_competitor {ρ : ℝ} (M : StrictModel ρ) (hn : M.diagram.m=29) (hb : M.diagram.B=16) : False := by
  obtain ⟨s,t,mass,z,p,pin,bounds,rods⟩:=TriangleNet.Classification.SixteenProfile.model_network M hn hb
  let k:=TriangleNet.Classification.SixteenProfile.key s t
  obtain ⟨small,same,word⟩:=TriangleNet.Classification.SixteenProfile.decode s t
  have hit:=every_rim ⟨k,small⟩ (by simpa only [k,word] using mass)
  obtain ⟨r,check,⟨V⟩⟩:=TriangleNet.Proofs.Classification.SixteenProfile.Net.obtains hit
  have eq : TriangleNet.Classification.SixteenProfile.source k=DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile.edge s t:=by
    change DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile.edge (TriangleNet.Classification.SixteenProfile.mode (TriangleNet.Classification.SixteenProfile.key s t)) (DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.word (TriangleNet.Classification.SixteenProfile.key s t))=_
    rw [same,word]
  rw [eq] at V
  exact V.lift_full (TriangleNet.Classification.SixteenProfile.paid check) z p pin bounds rods

end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.Classification.SixteenProfile
