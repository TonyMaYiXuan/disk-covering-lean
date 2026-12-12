module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block007
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (112, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 18 19, .triangle 23 19 20, .empty, .triangle 23 21 22]),
  (113, #[.empty, .triangle 1 15 16, .empty, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]),
  (114, #[.empty, .triangle 1 15 16, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]),
  (115, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 18 19, .empty, .triangle 23 20 21, .triangle 23 21 22]),
  (116, #[.triangle 0 1 15, .triangle 1 15 16, .empty, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 15 16, .empty, .triangle 23 17 18, .triangle 23 18 19]),
  (117, #[.empty, .triangle 1 15 16, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]),
  (118, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 17 18, .triangle 23 18 19, .empty, .triangle 23 20 21]),
  (119, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .edge 0 22, .empty, .empty, .triangle 17 18 24, .empty, .empty, .empty, .triangle 21 22 24, .empty, .empty, .empty]),
  (120, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .edge 0 22]),
  (121, #[.empty, .empty, .empty, .empty, .triangle 2 3 17, .empty, .triangle 4 17 18, .empty, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 13 21, .triangle 13 21 22, .empty, .triangle 14 0 22, .empty]),
  (122, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 17 18, .empty, .triangle 23 19 20, .triangle 23 20 21]),
  (123, #[.triangle 0 1 15, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 22 15, .empty, .empty, .triangle 23 17 18]),
  (124, #[.triangle 0 1 15, .triangle 1 15 16, .empty, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 19 20, .empty, .triangle 23 21 22, .triangle 23 22 15]),
  (125, #[.empty, .triangle 1 15 16, .triangle 1 2 16, .triangle 2 16 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 16 17, .triangle 23 17 18, .empty, .triangle 23 19 20]),
  (126, #[.empty, .empty, .triangle 1 2 16, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .edge 0 22, .triangle 23 21 22, .empty, .empty, .triangle 23 16 17]),
  (127, #[.empty, .empty, .empty, .edge 2 17, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block007
