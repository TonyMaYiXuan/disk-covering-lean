module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block008
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (128, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (129, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (130, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (131, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (132, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 7 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]),
  (133, #[.empty, .empty, .empty, .edge 2 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (134, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .triangle 0 22 15]),
  (135, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 12 21 22, .triangle 0 22 15]),
  (136, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 13 21 22, .triangle 0 22 15]),
  (137, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15]),
  (138, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 11 21 22, .triangle 0 22 15]),
  (139, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 12 21 22, .triangle 0 22 15]),
  (140, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 13 21 22, .triangle 0 22 15]),
  (141, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .triangle 0 22 15]),
  (142, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 21 22, .empty, .triangle 23 15 16, .triangle 23 16 17]),
  (143, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 16 17, .empty, .triangle 23 18 19, .triangle 23 19 20])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block008
