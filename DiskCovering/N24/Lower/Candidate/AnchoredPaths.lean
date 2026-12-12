module

public import DiskCovering.N24.Lower.Candidate.Network

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate

/-- Every free node connects to an actual fixed anchor through measured rods. -/
theorem anchored_constant {α : Type} (z : Vertex → α) (base : α)
    (hrod : ∀ e : Rod, z (edges e).1 = z (edges e).2)
    (hground : ∀ a : Anchor, z (Fin.castAdd 43 a) = base)
    (i : Fin 43) : z (Fin.natAdd 15 i) = base := by
  fin_cases i
  · exact (hrod 0).symm.trans ((hrod 1).trans ((hrod 18).symm.trans ((hrod 20).trans ((hrod 74).symm.trans (hground 5)))))
  · exact (hrod 18).symm.trans ((hrod 20).trans ((hrod 74).symm.trans (hground 5)))
  · exact (hrod 24).symm.trans ((hrod 26).trans ((hrod 78).symm.trans (hground 10)))
  · exact (hrod 30).symm.trans ((hrod 32).trans ((hrod 64).symm.trans (hground 1)))
  · exact (hrod 39).symm.trans ((hrod 41).trans ((hrod 82).symm.trans (hground 12)))
  · exact (hrod 25).symm.trans ((hrod 26).trans ((hrod 78).symm.trans (hground 10)))
  · exact (hrod 31).symm.trans ((hrod 32).trans ((hrod 64).symm.trans (hground 1)))
  · exact (hrod 19).symm.trans ((hrod 20).trans ((hrod 74).symm.trans (hground 5)))
  · exact (hrod 60).symm.trans (hground 13)
  · exact (hrod 64).symm.trans (hground 1)
  · exact (hrod 68).symm.trans (hground 7)
  · exact (hrod 69).symm.trans (hground 7)
  · exact (hrod 74).symm.trans (hground 5)
  · exact (hrod 78).symm.trans (hground 10)
  · exact (hrod 82).symm.trans (hground 12)
  · exact (hrod 61).symm.trans (hground 13)
  · exact (hrod 65).symm.trans (hground 1)
  · exact (hrod 87).symm.trans (hground 2)
  · exact (hrod 63).symm.trans (hground 14)
  · exact (hrod 73).symm.trans (hground 6)
  · exact (hrod 79).symm.trans (hground 10)
  · exact (hrod 77).symm.trans (hground 4)
  · exact (hrod 71).symm.trans (hground 8)
  · exact (hrod 1).trans ((hrod 18).symm.trans ((hrod 20).trans ((hrod 74).symm.trans (hground 5))))
  · exact (hrod 4).trans ((hrod 24).symm.trans ((hrod 26).trans ((hrod 78).symm.trans (hground 10))))
  · exact (hrod 7).trans ((hrod 30).symm.trans ((hrod 32).trans ((hrod 64).symm.trans (hground 1))))
  · exact (hrod 10).trans ((hrod 30).symm.trans ((hrod 32).trans ((hrod 64).symm.trans (hground 1))))
  · exact (hrod 13).trans ((hrod 39).symm.trans ((hrod 41).trans ((hrod 82).symm.trans (hground 12))))
  · exact (hrod 16).trans ((hrod 39).symm.trans ((hrod 41).trans ((hrod 82).symm.trans (hground 12))))
  · exact (hrod 20).trans ((hrod 74).symm.trans (hground 5))
  · exact (hrod 22).trans ((hrod 69).symm.trans (hground 7))
  · exact (hrod 26).trans ((hrod 78).symm.trans (hground 10))
  · exact (hrod 28).trans ((hrod 68).symm.trans (hground 7))
  · exact (hrod 32).trans ((hrod 64).symm.trans (hground 1))
  · exact (hrod 35).trans ((hrod 87).symm.trans (hground 2))
  · exact (hrod 37).trans ((hrod 64).symm.trans (hground 1))
  · exact (hrod 41).trans ((hrod 82).symm.trans (hground 12))
  · exact (hrod 44).trans ((hrod 60).symm.trans (hground 13))
  · exact (hrod 46).trans ((hrod 60).symm.trans (hground 13))
  · exact (hrod 49).trans ((hrod 78).symm.trans (hground 10))
  · exact (hrod 52).trans ((hrod 60).symm.trans (hground 13))
  · exact (hrod 55).trans ((hrod 64).symm.trans (hground 1))
  · exact (hrod 58).trans ((hrod 74).symm.trans (hground 5))

end DiskCovering.N24.Lower.Candidate
