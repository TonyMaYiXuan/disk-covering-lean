module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block002
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (32, #[.empty, .empty, .empty, .edge 3 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (33, #[.empty, .edge 2 17, .edge 4 18, .empty, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (34, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (35, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 13 21 22, .edge 0 22]),
  (36, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 7 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (37, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (38, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (39, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (40, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (41, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 13 21 22, .edge 0 22]),
  (42, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (43, #[.triangle 0 15 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (44, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .edge 0 22]),
  (45, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (46, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]),
  (47, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block002
