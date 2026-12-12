module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block003
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (48, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (49, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (50, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (51, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (52, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (53, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (54, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 7 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]),
  (55, #[.edge 0 16, .triangle 2 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (56, #[.edge 0 16, .triangle 2 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (57, #[.edge 0 16, .triangle 3 16 17, .empty, .edge 4 17, .empty, .edge 5 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (58, #[.edge 0 16, .edge 3 16, .empty, .empty, .empty, .edge 5 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (59, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (60, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (61, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (62, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (63, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .edge 0 22])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block003
