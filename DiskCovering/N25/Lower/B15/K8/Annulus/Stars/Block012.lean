module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block012
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (192, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 17 18, .empty, .triangle 23 19 20, .triangle 23 20 21]),
  (193, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]),
  (194, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .edge 11 20, .empty, .edge 12 22, .triangle 0 22 15, .triangle 23 19 20, .empty, .empty, .triangle 23 22 15]),
  (195, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 22 15, .empty, .triangle 23 16 17, .triangle 23 17 18]),
  (196, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 17 18, .empty, .triangle 23 19 20, .triangle 23 20 21]),
  (197, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 20 21, .empty, .triangle 23 22 15, .triangle 23 15 16]),
  (198, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]),
  (199, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 17 18, .triangle 23 18 19, .empty, .triangle 23 20 21]),
  (200, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]),
  (201, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]),
  (202, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 18 19, .triangle 23 19 20, .empty, .triangle 23 21 22]),
  (203, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 22 15, .empty, .triangle 23 16 17, .triangle 23 17 18]),
  (204, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 21 22, .triangle 23 22 15, .empty, .triangle 23 16 17]),
  (205, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 16 17, .triangle 23 17 18, .empty, .triangle 23 19 20]),
  (206, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 19 20, .empty, .triangle 23 21 22, .triangle 23 22 15]),
  (207, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .empty, .triangle 16 17 24, .triangle 17 18 24, .triangle 18 19 23, .empty, .triangle 20 21 23, .triangle 21 22 23, .triangle 22 15 24, .triangle 18 23 24, .triangle 22 23 24])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block012
