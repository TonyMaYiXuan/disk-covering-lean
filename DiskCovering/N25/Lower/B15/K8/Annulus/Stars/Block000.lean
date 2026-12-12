module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block000
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (0, #[.empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 8 21, .triangle 12 21 22, .edge 0 22]),
  (1, #[.empty, .empty, .empty, .empty, .empty, .empty, .edge 6 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (2, #[.empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (3, #[.empty, .empty, .empty, .edge 3 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (4, #[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (5, #[.edge 0 16, .edge 3 16, .empty, .empty, .empty, .edge 5 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (6, #[.edge 0 16, .edge 3 16, .empty, .empty, .empty, .edge 5 19, .triangle 7 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (7, #[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (8, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 13 21 22, .edge 0 22]),
  (9, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]),
  (10, #[.empty, .empty, .edge 1 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (11, #[.empty, .empty, .edge 1 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (12, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 7 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (13, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 9 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (14, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (15, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block000
