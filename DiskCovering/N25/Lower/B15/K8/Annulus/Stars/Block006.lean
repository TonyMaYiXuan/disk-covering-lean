module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block006
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (96, #[.empty, .single 16, .empty, .triangle 2 16 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 7 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (97, #[.empty, .empty, .empty, .edge 2 16, .edge 4 17, .empty, .edge 5 19, .triangle 7 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (98, #[.empty, .empty, .empty, .empty, .empty, .empty, .edge 5 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (99, #[.empty, .empty, .empty, .empty, .empty, .empty, .edge 5 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (100, #[.empty, .empty, .empty, .empty, .empty, .empty, .edge 5 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (101, #[.empty, .empty, .empty, .empty, .empty, .empty, .edge 5 19, .triangle 9 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (102, #[.empty, .single 1, .empty, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (103, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (104, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 13 21 22, .edge 0 22]),
  (105, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (106, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (107, #[.empty, .triangle 1 15 16, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 11 20 21, .triangle 13 21 22, .triangle 0 22 15]),
  (108, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (109, #[.empty, .single 15, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .edge 0 22]),
  (110, #[.empty, .empty, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 21 22, .empty, .empty, .triangle 23 16 17]),
  (111, #[.empty, .empty, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 16 17, .triangle 23 17 18, .empty, .triangle 23 19 20])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block006
