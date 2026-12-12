module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block005
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (80, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .edge 0 22]),
  (81, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (82, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (83, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .edge 7 18, .empty, .empty, .empty, .edge 9 21, .triangle 11 21 22, .edge 0 22]),
  (84, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .edge 7 18, .empty, .empty, .empty, .edge 9 21, .triangle 12 21 22, .edge 0 22]),
  (85, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .edge 0 22]),
  (86, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (87, #[.edge 0 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .edge 9 19, .empty, .empty, .empty, .edge 11 22, .edge 0 22]),
  (88, #[.empty, .empty, .empty, .single 17, .empty, .triangle 3 17 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 13 21 22, .edge 0 22]),
  (89, #[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (90, #[.empty, .empty, .empty, .single 2, .empty, .edge 3 18, .triangle 5 18 19, .triangle 7 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22]),
  (91, #[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 5 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22]),
  (92, #[.empty, .empty, .empty, .empty, .empty, .edge 3 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22]),
  (93, #[.empty, .empty, .empty, .single 17, .empty, .empty, .edge 5 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 11 21 22, .edge 0 22]),
  (94, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .empty, .triangle 5 18 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 12 21 22, .edge 0 22]),
  (95, #[.empty, .empty, .empty, .empty, .empty, .empty, .edge 5 19, .triangle 7 19 20, .triangle 9 20 21, .triangle 13 21 22, .edge 0 22])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block005
