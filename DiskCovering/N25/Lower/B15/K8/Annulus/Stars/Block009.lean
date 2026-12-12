module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block009
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (144, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]),
  (145, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]),
  (146, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 17 18, .triangle 23 18 19, .empty, .triangle 23 20 21]),
  (147, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .empty, .triangle 16 17 24, .triangle 17 18 24, .triangle 18 19 23, .triangle 19 20 23, .empty, .triangle 21 22 23, .triangle 22 15 24, .triangle 18 23 24, .triangle 22 23 24]),
  (148, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .empty, .empty, .empty, .triangle 18 19 24, .triangle 19 20 24, .triangle 20 21 24, .triangle 21 22 24, .triangle 22 15 24, .empty, .empty]),
  (149, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]),
  (150, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]),
  (151, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 22 15, .empty, .triangle 23 16 17, .triangle 23 17 18]),
  (152, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 16 17, .empty, .triangle 23 18 19, .triangle 23 19 20]),
  (153, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 19 20, .empty, .triangle 23 21 22, .triangle 23 22 15]),
  (154, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 15 16 23, .empty, .triangle 17 18 24, .triangle 18 19 24, .triangle 19 20 24, .triangle 20 21 24, .triangle 21 22 24, .empty, .empty, .empty]),
  (155, #[.empty, .empty, .triangle 1 2 16, .empty, .triangle 3 16 17, .triangle 3 4 17, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .triangle 13 21 22, .empty, .triangle 14 0 22, .empty, .empty, .triangle 16 17 24, .triangle 17 18 23, .triangle 18 19 23, .empty, .triangle 20 21 23, .triangle 21 22 24, .empty, .empty, .triangle 21 23 24]),
  (156, #[.empty, .empty, .triangle 1 2 16, .empty, .triangle 3 16 17, .triangle 3 4 17, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 12 21, .triangle 12 13 21, .triangle 13 21 22, .empty, .triangle 14 0 22, .empty, .empty, .triangle 16 17 24, .triangle 17 18 23, .triangle 18 19 23, .empty, .triangle 20 21 23, .triangle 21 22 24, .empty, .empty, .triangle 21 23 24]),
  (157, #[.empty, .empty, .triangle 1 2 16, .empty, .triangle 3 16 17, .triangle 3 4 17, .triangle 4 17 18, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .empty, .triangle 11 12 21, .triangle 12 13 21, .triangle 13 21 22, .empty, .triangle 14 0 22, .empty, .empty, .triangle 16 17 24, .triangle 17 18 23, .triangle 18 19 23, .empty, .triangle 20 21 23, .triangle 21 22 24, .empty, .triangle 17 23 24, .empty]),
  (158, #[.empty, .empty, .triangle 1 2 16, .empty, .triangle 3 16 17, .triangle 3 4 17, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .empty, .triangle 11 12 21, .triangle 12 13 21, .triangle 13 21 22, .empty, .triangle 14 0 22, .empty, .empty, .triangle 16 17 24, .triangle 17 18 23, .triangle 18 19 23, .empty, .triangle 20 21 23, .triangle 21 22 24, .empty, .empty, .triangle 21 23 24]),
  (159, #[.empty, .triangle 1 15 16, .triangle 1 2 16, .empty, .triangle 3 16 17, .triangle 3 4 17, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .empty, .triangle 11 12 21, .triangle 12 13 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 15 16 24, .triangle 16 17 24, .triangle 17 18 23, .triangle 18 19 23, .empty, .triangle 20 21 23, .triangle 21 22 24, .empty, .empty, .triangle 21 23 24])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block009
