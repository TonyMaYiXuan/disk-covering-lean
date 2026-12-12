module

public import DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block002
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block003
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block004
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block005
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block006

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Spatial

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Contraction DiskCovering.N25.Lower.B16.Plane.Entrance

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    {P : CatalogPlacement C hB}

theorem distinct (H : Chart P .distinct) : False := by
  have w0 : Ready H Frame.Block002.before := by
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
  have w1 := DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block002.advance H w0
  have w2 := DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block003.advance H w1
  have w3 := DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block004.advance H w2
  have w4 := DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block005.advance H w3
  exact DiskCovering.N25.Lower.B16.Plane.Spatial.Proof.Block006.close H w4

end DiskCovering.N25.Lower.B16.Plane.Spatial
