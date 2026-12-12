module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block021
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (336, #[.triangle 0 1 15, .empty, .triangle 0 13 22, .empty, .triangle 1 2 15, .triangle 2 3 16, .triangle 2 15 16, .empty, .empty, .triangle 4 16 17, .triangle 5 6 17, .empty, .triangle 6 17 18, .triangle 7 8 19, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .triangle 10 11 20, .empty, .triangle 11 20 21, .triangle 12 13 21, .empty, .triangle 15 16 24, .triangle 15 22 24, .empty, .empty, .empty, .empty, .triangle 19 20 24, .empty, .triangle 20 21 24, .triangle 21 22 24]),
  (337, #[.triangle 0 1 15, .edge 0 13, .edge 0 13, .empty, .empty, .triangle 2 3 16, .triangle 2 15 16, .empty, .empty, .triangle 4 16 17, .triangle 5 6 17, .empty, .empty, .triangle 7 8 19, .empty, .empty, .empty, .triangle 9 19 20, .triangle 10 11 20, .empty, .triangle 11 20 21, .triangle 12 13 21, .empty, .triangle 15 16 24, .empty, .triangle 16 17 23, .edge 16 23, .empty, .empty, .triangle 19 20 23, .triangle 20 21 24, .edge 20 24, .empty]),
  (338, #[.empty, .empty, .triangle 0 13 22, .triangle 0 15 22, .empty, .triangle 2 3 16, .triangle 2 15 16, .empty, .empty, .triangle 4 16 17, .triangle 5 6 17, .empty, .empty, .triangle 7 8 19, .empty, .empty, .triangle 9 10 20, .triangle 9 19 20, .triangle 10 11 20, .empty, .triangle 11 20 21, .triangle 12 13 21, .empty, .single 15, .empty, .triangle 16 17 23, .empty, .empty, .empty, .triangle 19 20 23, .triangle 20 21 23, .triangle 21 22 23, .empty]),
  (339, #[.triangle 0 1 15, .empty, .triangle 0 13 22, .empty, .empty, .triangle 2 3 16, .triangle 2 15 16, .triangle 3 4 16, .empty, .triangle 4 16 17, .triangle 5 6 17, .empty, .empty, .triangle 7 8 19, .empty, .empty, .triangle 9 10 20, .triangle 9 19 20, .triangle 10 11 20, .empty, .triangle 11 20 21, .triangle 12 13 21, .empty, .triangle 15 16 24, .triangle 15 22 24, .triangle 16 17 24, .empty, .empty, .empty, .triangle 19 20 24, .empty, .triangle 20 21 24, .triangle 21 22 24]),
  (340, #[.empty, .empty, .triangle 0 13 22, .triangle 0 15 22, .empty, .empty, .triangle 2 15 16, .empty, .empty, .triangle 4 16 17, .triangle 5 6 17, .empty, .triangle 6 17 18, .triangle 7 8 19, .triangle 7 18 19, .empty, .triangle 9 10 20, .triangle 9 19 20, .triangle 10 11 20, .triangle 11 12 21, .triangle 11 20 21, .triangle 12 13 21, .empty, .empty, .empty, .empty, .triangle 17 18 23, .empty, .empty, .triangle 19 20 23, .empty, .triangle 21 22 23, .empty]),
  (341, #[.triangle 0 1 15, .empty, .triangle 0 13 22, .triangle 0 15 22, .empty, .empty, .triangle 2 15 16, .empty, .empty, .triangle 4 16 17, .triangle 5 6 17, .empty, .triangle 6 17 18, .triangle 7 8 19, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .triangle 12 13 21, .triangle 13 21 22, .empty, .triangle 15 22 24, .triangle 16 17 24, .triangle 17 18 24, .triangle 18 19 23, .triangle 18 23 24, .triangle 19 20 23, .empty, .triangle 21 22 23, .triangle 22 23 24])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block021
