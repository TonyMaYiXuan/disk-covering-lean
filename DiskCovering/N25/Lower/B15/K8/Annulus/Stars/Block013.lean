module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block013
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (208, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 17 18, .empty, .triangle 23 19 20, .triangle 23 20 21]),
  (209, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]),
  (210, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 16 17, .triangle 23 17 18, .empty, .triangle 23 19 20]),
  (211, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 19 20, .single 21, .edge 23 22, .triangle 23 22 15]),
  (212, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 10 20 21, .triangle 13 21 22, .triangle 0 22 15, .triangle 23 17 18, .triangle 23 18 19, .empty, .triangle 23 20 21]),
  (213, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 18 19, .triangle 23 19 20, .empty, .triangle 23 21 22]),
  (214, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .single 17, .triangle 23 18 19]),
  (215, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .empty, .triangle 8 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 17 18, .empty, .triangle 23 19 20, .triangle 23 20 21]),
  (216, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .edge 0 22, .triangle 23 21 22, .empty, .empty, .triangle 23 16 17]),
  (217, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 18 19, .triangle 23 19 20, .empty, .triangle 23 21 22]),
  (218, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 15 16, .triangle 23 16 17, .empty, .triangle 23 18 19]),
  (219, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 20 21, .triangle 23 21 22, .empty, .triangle 23 15 16]),
  (220, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .empty, .triangle 10 20 21, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 17 18, .triangle 23 18 19, .empty, .triangle 23 20 21]),
  (221, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 18 19, .triangle 23 19 20, .empty, .triangle 23 21 22]),
  (222, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 16 17, .edge 23 18, .single 23, .triangle 23 19 20]),
  (223, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 15 16 23, .triangle 16 17 23, .empty, .triangle 18 19 23, .triangle 19 20 24, .empty, .triangle 21 22 24, .triangle 22 15 24, .empty, .triangle 19 23 24])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block013
