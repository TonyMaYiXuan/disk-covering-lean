module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block004
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (64, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .empty, .empty, .triangle 10 20 21, .empty, .empty, .triangle 12 21 22, .empty, .empty, .triangle 14 0 22, .empty]),
  (65, #[.empty, .triangle 0 1 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .empty, .empty, .triangle 10 20 21, .empty, .empty, .triangle 12 21 22, .edge 0 22]),
  (66, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 21 22, .empty, .empty, .triangle 23 16 17]),
  (67, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 18 19, .triangle 23 19 20, .empty, .triangle 23 21 22]),
  (68, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 16 17, .empty, .triangle 23 18 19, .triangle 23 19 20]),
  (69, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]),
  (70, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 20 21, .triangle 23 21 22, .empty, .edge 23 16]),
  (71, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]),
  (72, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (73, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]),
  (74, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (75, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (76, #[.edge 0 16, .triangle 3 16 17, .edge 5 17, .empty, .empty, .empty, .edge 7 20, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (77, #[.edge 0 16, .triangle 3 16 17, .edge 5 17, .empty, .empty, .empty, .edge 7 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (78, #[.edge 0 16, .triangle 3 16 17, .edge 5 17, .empty, .empty, .empty, .edge 7 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (79, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block004
