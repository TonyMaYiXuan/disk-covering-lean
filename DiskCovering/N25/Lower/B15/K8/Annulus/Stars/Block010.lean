module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block010
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (160, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 3 4 17, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .triangle 8 9 20, .empty, .triangle 10 20 21, .empty, .triangle 11 12 21, .triangle 12 13 21, .triangle 13 21 22, .empty, .triangle 14 0 22, .triangle 0 22 15, .triangle 15 16 24, .triangle 16 17 24, .triangle 17 18 23, .triangle 18 19 23, .empty, .triangle 20 21 23, .triangle 21 22 24, .empty, .triangle 17 23 24, .empty]),
  (161, #[.empty, .triangle 1 15 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .single 7, .empty, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 12 13 22, .empty, .triangle 14 0 22, .triangle 0 22 15]),
  (162, #[.empty, .triangle 1 15 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .empty, .triangle 8 19 20, .empty, .empty, .triangle 10 11 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15]),
  (163, #[.empty, .triangle 1 15 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .empty, .empty, .triangle 10 11 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 12 13 22, .empty, .triangle 14 0 22, .triangle 0 22 15]),
  (164, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]),
  (165, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 18 19, .single 20, .edge 20 21, .triangle 23 21 22]),
  (166, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 8 19 20, .triangle 11 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 16 17, .empty, .triangle 23 18 19, .triangle 23 19 20]),
  (167, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15]),
  (168, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15]),
  (169, #[.empty, .triangle 1 15 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .triangle 9 19 20, .empty, .triangle 10 11 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 12 13 22, .empty, .triangle 14 0 22, .triangle 0 22 15]),
  (170, #[.empty, .triangle 1 15 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .triangle 7 8 19, .empty, .triangle 9 19 20, .empty, .triangle 10 11 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15]),
  (171, #[.empty, .triangle 1 15 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 6 18 19, .empty, .triangle 7 8 19, .empty, .triangle 9 19 20, .empty, .triangle 10 11 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 12 13 22, .empty, .triangle 14 0 22, .triangle 0 22 15]),
  (172, #[.empty, .triangle 1 15 16, .empty, .empty, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 4 5 18, .empty, .triangle 6 18 19, .empty, .triangle 7 8 19, .empty, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 12 13 22, .empty, .triangle 14 0 22, .triangle 0 22 15]),
  (173, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15]),
  (174, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .empty, .triangle 4 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15]),
  (175, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .empty, .triangle 6 18 19, .triangle 8 19 20, .triangle 10 20 21, .empty, .triangle 11 21 22, .triangle 0 22 15])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block010
