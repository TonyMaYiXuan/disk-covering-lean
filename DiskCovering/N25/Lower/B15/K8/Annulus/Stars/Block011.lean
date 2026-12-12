module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block011
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (176, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 21 22, .triangle 23 22 15, .empty, .triangle 23 16 17]),
  (177, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 16 17, .empty, .triangle 23 18 19, .triangle 23 19 20]),
  (178, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]),
  (179, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .empty, .triangle 16 17 24, .triangle 17 18 24, .triangle 18 19 23, .triangle 19 20 23, .empty, .triangle 21 22 23, .triangle 22 15 24, .triangle 18 23 24, .triangle 22 23 24]),
  (180, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 17 18, .empty, .triangle 23 19 20, .triangle 23 20 21]),
  (181, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .empty, .triangle 16 17 24, .empty, .triangle 18 19 24, .empty, .empty, .empty, .triangle 22 15 24, .edge 19 23, .empty]),
  (182, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .empty, .empty, .empty, .triangle 18 19 24, .triangle 19 20 24, .empty, .triangle 21 22 24, .triangle 22 15 24, .empty, .empty]),
  (183, #[.empty, .triangle 1 15 16, .triangle 1 2 16, .empty, .triangle 3 16 17, .empty, .triangle 4 5 17, .empty, .empty, .empty, .triangle 6 7 19, .empty, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .empty, .empty, .triangle 12 21 22, .triangle 0 22 15, .empty, .triangle 16 17 23, .empty, .empty, .triangle 19 20 24, .empty, .triangle 21 22 24, .triangle 22 15 24, .triangle 15 23 24, .triangle 19 23 24]),
  (184, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 5 17, .empty, .empty, .empty, .triangle 6 7 19, .empty, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .empty, .empty, .triangle 12 21 22, .triangle 12 13 22, .empty, .triangle 14 0 22, .triangle 0 22 15, .empty, .triangle 16 17 23, .empty, .empty, .triangle 19 20 24, .empty, .triangle 21 22 24, .triangle 22 15 24, .triangle 15 23 24, .triangle 19 23 24]),
  (185, #[.empty, .triangle 1 15 16, .triangle 1 2 16, .empty, .triangle 3 16 17, .empty, .triangle 4 5 17, .empty, .empty, .empty, .triangle 6 7 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 10 11 21, .empty, .triangle 12 21 22, .triangle 12 13 22, .empty, .triangle 14 0 22, .triangle 0 22 15, .triangle 15 16 23, .triangle 16 17 23, .empty, .empty, .triangle 19 20 24, .empty, .triangle 21 22 24, .triangle 22 15 24, .empty, .triangle 19 23 24]),
  (186, #[.empty, .triangle 1 15 16, .triangle 1 2 16, .empty, .triangle 3 16 17, .empty, .triangle 4 5 17, .empty, .empty, .empty, .triangle 6 7 19, .empty, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 12 13 22, .empty, .triangle 14 0 22, .triangle 0 22 15, .empty, .triangle 16 17 23, .empty, .empty, .triangle 19 20 24, .empty, .triangle 21 22 24, .triangle 22 15 24, .triangle 15 23 24, .triangle 19 23 24]),
  (187, #[.empty, .triangle 1 15 16, .empty, .empty, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 6 7 19, .empty, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .empty, .empty, .triangle 12 21 22, .triangle 12 13 22, .empty, .triangle 14 0 22, .triangle 0 22 15, .triangle 15 16 23, .triangle 16 17 23, .empty, .triangle 18 19 23, .triangle 19 20 24, .empty, .triangle 21 22 24, .triangle 22 15 24, .triangle 15 23 24, .triangle 19 23 24]),
  (188, #[.empty, .triangle 1 15 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 5 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .empty, .empty, .triangle 12 21 22, .triangle 12 13 22, .triangle 13 14 22, .triangle 14 0 22, .triangle 0 22 15, .empty, .triangle 16 17 23, .empty, .triangle 18 19 23, .triangle 19 20 24, .empty, .triangle 21 22 24, .triangle 22 15 24, .triangle 15 23 24, .triangle 19 23 24]),
  (189, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 16 17, .empty, .triangle 23 18 19, .triangle 23 19 20]),
  (190, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 19 20, .empty, .triangle 23 21 22, .triangle 23 22 15]),
  (191, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 22 15, .empty, .triangle 23 16 17, .triangle 23 17 18])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block011
