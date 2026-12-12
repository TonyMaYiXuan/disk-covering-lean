module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block016
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (256, #[.empty, .triangle 0 14 22, .empty, .empty, .edge 2 4, .edge 2 4, .empty, .empty, .empty, .empty, .triangle 6 7 18, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 13 14 22, .empty, .edge 18 22]),
  (257, #[.empty, .triangle 0 14 22, .empty, .empty, .empty, .triangle 2 4 16, .empty, .empty, .triangle 4 16 17, .empty, .empty, .triangle 6 17 18, .empty, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 22 16]),
  (258, #[.triangle 0 1 15, .empty, .triangle 0 15 22, .triangle 1 2 15, .single 4, .edge 2 4, .empty, .triangle 4 5 17, .empty, .triangle 5 6 17, .empty, .triangle 6 17 18, .triangle 7 8 19, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 15 17]),
  (259, #[.empty, .empty, .triangle 0 15 22, .empty, .empty, .triangle 2 4 16, .triangle 2 15 16, .empty, .empty, .empty, .triangle 6 7 18, .empty, .empty, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 16 18]),
  (260, #[.empty, .empty, .triangle 0 15 22, .empty, .edge 2 4, .edge 2 4, .triangle 2 15 16, .empty, .triangle 4 16 17, .triangle 5 6 17, .empty, .empty, .triangle 7 8 19, .empty, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 17 19]),
  (261, #[.empty, .empty, .triangle 0 15 22, .empty, .edge 2 4, .edge 2 4, .triangle 2 15 16, .empty, .triangle 4 16 17, .empty, .triangle 6 7 18, .triangle 6 17 18, .empty, .empty, .empty, .triangle 9 10 20, .empty, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 18 20]),
  (262, #[.empty, .empty, .triangle 0 15 22, .empty, .edge 2 4, .edge 2 4, .triangle 2 15 16, .empty, .triangle 4 16 17, .empty, .empty, .triangle 6 17 18, .triangle 7 8 19, .triangle 7 18 19, .triangle 8 9 19, .empty, .empty, .empty, .triangle 11 12 21, .empty, .triangle 12 13 21, .empty, .triangle 13 21 22, .edge 19 21]),
  (263, #[.empty, .triangle 0 14 22, .triangle 0 15 22, .empty, .edge 2 4, .edge 2 16, .triangle 2 15 16, .empty, .triangle 4 16 17, .empty, .empty, .triangle 6 17 18, .triangle 7 8 19, .triangle 7 18 19, .empty, .triangle 9 10 20, .triangle 9 19 20, .triangle 10 11 20, .empty, .empty, .empty, .triangle 13 14 22, .empty, .edge 20 22]),
  (264, #[.triangle 0 1 15, .empty, .empty, .triangle 1 2 15, .edge 2 4, .edge 4 16, .triangle 2 15 16, .empty, .triangle 4 16 17, .empty, .empty, .triangle 6 17 18, .triangle 7 8 19, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .triangle 12 13 21, .empty, .empty, .edge 21 15]),
  (265, #[.empty, .empty, .triangle 0 15 22, .triangle 1 2 15, .empty, .triangle 2 15 16, .triangle 3 4 16, .single 4, .triangle 4 6 17, .triangle 4 16 17, .empty, .triangle 6 17 18, .triangle 7 8 19, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22]),
  (266, #[.triangle 0 1 15, .single 0, .edge 0 13, .triangle 0 15 22, .triangle 1 2 15, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 6 7 18, .empty, .empty, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .triangle 13 21 22, .edge 15 18]),
  (267, #[.empty, .edge 0 13, .triangle 0 13 22, .triangle 0 15 22, .empty, .triangle 2 3 16, .triangle 2 15 16, .triangle 3 4 16, .empty, .empty, .empty, .empty, .empty, .triangle 7 8 19, .empty, .triangle 8 9 19, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .triangle 13 21 22, .edge 16 19]),
  (268, #[.empty, .empty, .triangle 0 13 22, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 7 8 19, .empty, .triangle 8 9 19, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 19 22]),
  (269, #[.triangle 0 1 15, .edge 0 13, .edge 0 13, .empty, .triangle 1 2 15, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 9 10 20, .empty, .triangle 10 11 20, .empty, .empty, .empty, .empty, .edge 20 15]),
  (270, #[.triangle 0 1 15, .edge 0 13, .edge 0 13, .empty, .triangle 1 2 15, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 7 8 19, .empty, .triangle 8 9 19, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 15 19]),
  (271, #[.empty, .edge 0 13, .edge 0 13, .empty, .empty, .triangle 2 3 16, .empty, .triangle 3 4 16, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 9 10 20, .empty, .triangle 10 11 20, .empty, .empty, .empty, .empty, .edge 16 20])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block016
