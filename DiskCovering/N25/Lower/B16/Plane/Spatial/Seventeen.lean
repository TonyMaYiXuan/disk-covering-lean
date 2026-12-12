module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block000
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block001

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB}

theorem seventeen (H : Chart P .seventeen) : False := by
  have w0 : Ready H Frame.Block000.before := by
    intro j
    fin_cases j
    · exact H.inside 0
    · exact H.inside 1
    · exact H.inside 2
    · exact H.inside 3
    · exact H.inside 4
    · exact H.inside 5
    · exact H.inside 6
    · exact H.inside 7
    · exact H.inside 8
    · exact H.inside 9
    · exact H.inside 10
    · exact H.inside 11
    · exact H.inside 12
    · exact H.inside 13
    · exact H.inside 14
    · exact H.inside 15
  have w1 := DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block000.advance H w0
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block001.close H w1

end DiskCovering.N25.Lower.B16.Plane.Spatial
