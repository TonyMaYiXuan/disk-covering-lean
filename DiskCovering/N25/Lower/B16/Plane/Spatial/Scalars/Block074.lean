module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
public import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds
meta import DiskCovering.N25.Lower.B16.Plane.Contraction.Sector
meta import DiskCovering.N25.Lower.B16.Plane.Contraction.RegionBounds

@[expose] public section

namespace DiskCovering.N25.B16.Plane.Spatial.Scalars.Block074

open B16.Plane B16.Plane.Contraction

def entry : Fin 5 → Short.Sector := ![⟨(3129/5000), (-14070871/20000000), (-71065213/100000000), (30611/50000), (31969/50000), (99636197/100000000), (99636197/100000000)⟩,
  ⟨(34739/50000), (-34003817/100000000), (-94041163/100000000), (17081/25000), (8829/12500), (24934311/25000000), (24934311/25000000)⟩,
  ⟨(76143/100000), (1793877/25000000), (-24935557/25000000), (14947/20000), (77551/100000), (24902233/25000000), (24902233/25000000)⟩,
  ⟨(-1/8), (35355339/50000000), (-35355339/50000000), (-23723/1000000), (17593/1000000), (80427483/100000000), (62478651/100000000)⟩,
  ⟨(-1/12), (4330127/5000000), (-49999999/100000000), (-23723/1000000), (17593/1000000), (93067499/100000000), (4027911/5000000)⟩]

theorem actual_check : ((fun v : Fin 5 → Short.Sector => (List.finRange 5).all (fun j => (v j).check))) (entry) = true := by
  native_decide

theorem checked (i : Fin 5) : (entry i).check=true :=
  List.all_eq_true.mp actual_check i (List.mem_finRange i)

end DiskCovering.N25.B16.Plane.Spatial.Scalars.Block074
