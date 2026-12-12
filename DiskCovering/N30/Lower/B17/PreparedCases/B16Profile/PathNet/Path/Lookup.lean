module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Stress
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Orbit
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Stress
meta import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Orbit

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Classification.SixteenProfile.Net
open DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net (Mapping Variant validate)
open DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net (Record source)
open DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net

def routes : List (Nat×Nat) := Orbit.table.val.map (fun row=>(row.dest,row.src))
theorem destinations : routes.map Prod.fst=Orbit.labels := by native_decide
theorem sources : routes.all (fun p=>decide (p.2∈Stress.labels))=true := by native_decide
theorem origins : Orbit.table.val.map (fun m=>(m.dest,m.src))=routes := by native_decide
theorem obtains {k : ℕ} (h : k∈Orbit.labels) : ∃ r : Record, (validate source) r=true ∧ Nonempty (Variant (source r.k) (source k)) := by
  rw [←Orbit.table_keys] at h
  obtain ⟨m,hm,hk⟩:=List.mem_map.mp h
  have good:=List.all_eq_true.mp Orbit.table.property m hm
  have member : (m.dest,m.src)∈routes := origins ▸ List.mem_map_of_mem hm
  have hs : m.src∈Stress.labels:=of_decide_eq_true (List.all_eq_true.mp sources _ member)
  obtain ⟨r,hr,paid⟩:=Stress.member hs
  refine ⟨r,paid,?_⟩
  rw [hr,←hk]; exact DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Classification.SixteenProfile.Net.Mapping.install (of_decide_eq_true good)

end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.PathNet.Path.Classification.SixteenProfile.Net
