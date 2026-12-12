module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block001
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (16, #[.empty, .empty, .empty, .edge 2 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (17, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (18, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (19, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 19 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (20, #[.edge 0 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .empty, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (21, #[.edge 0 16, .triangle 2 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (22, #[.edge 0 16, .triangle 2 16 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 7 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (23, #[.triangle 0 15 16, .triangle 2 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]),
  (24, #[.empty, .empty, .edge 1 17, .triangle 3 17 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (25, #[.empty, .empty, .edge 1 17, .triangle 3 17 18, .triangle 5 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (26, #[.empty, .empty, .edge 1 17, .triangle 3 17 18, .triangle 5 18 19, .triangle 9 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (27, #[.edge 0 16, .triangle 2 16 17, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 13 21 22, .edge 0 22]),
  (28, #[.empty, .single 17, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (29, #[.single 16, .single 2, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (30, #[.empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (31, #[.empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 9 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block001
