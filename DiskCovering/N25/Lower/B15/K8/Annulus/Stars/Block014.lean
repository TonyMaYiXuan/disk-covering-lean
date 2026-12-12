module

public import DiskCovering.N25.Lower.B15.K8.Annulus.Model
public import DiskCovering.N25.Lower.B15.K8.Annulus.Data
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Model
meta import DiskCovering.N25.Lower.B15.K8.Annulus.Data

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block014
open DiskCovering.N25.Lower.B15.K8.Annulus.EightAnnulus (Star catalog check)

open K9.Exterior.NineExterior

def rows : List (Fin 342 × Array Star) := [
  (224, #[.empty, .triangle 1 15 16, .triangle 3 16 17, .triangle 5 17 18, .triangle 7 18 19, .triangle 9 19 20, .triangle 11 20 21, .empty, .triangle 12 21 22, .triangle 0 22 15, .triangle 23 20 21, .edge 23 21, .edge 23 22, .triangle 23 15 16]),
  (225, #[.empty, .triangle 0 2 15, .empty, .triangle 0 15 22, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 6 7 18, .empty, .empty, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 15 18]),
  (226, #[.single 2, .edge 0 2, .empty, .triangle 0 15 22, .triangle 2 3 16, .triangle 2 15 16, .triangle 3 4 16, .empty, .empty, .empty, .empty, .empty, .triangle 7 8 19, .empty, .triangle 8 9 19, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 16 19]),
  (227, #[.edge 0 2, .edge 0 2, .empty, .triangle 0 15 22, .empty, .triangle 2 15 16, .empty, .triangle 4 5 17, .triangle 4 16 17, .triangle 5 6 17, .empty, .empty, .empty, .empty, .empty, .triangle 9 10 20, .empty, .triangle 10 11 20, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 17 20]),
  (228, #[.edge 0 2, .edge 0 2, .empty, .single 22, .empty, .single 16, .empty, .empty, .edge 4 16, .empty, .triangle 6 7 18, .single 17, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 11 12 21, .empty, .triangle 12 13 21, .empty, .edge 13 22, .edge 18 21]),
  (229, #[.edge 0 2, .edge 0 2, .triangle 0 14 22, .empty, .empty, .empty, .empty, .single 5, .empty, .empty, .empty, .empty, .triangle 7 8 19, .empty, .triangle 8 9 19, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 13 14 22, .empty, .edge 19 22]),
  (230, #[.empty, .triangle 0 2 15, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 9 10 20, .empty, .triangle 10 11 20, .empty, .empty, .empty, .empty, .empty, .edge 20 15]),
  (231, #[.single 0, .triangle 0 2 15, .empty, .empty, .triangle 2 3 16, .empty, .triangle 3 4 16, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .single 20, .empty, .triangle 11 12 21, .single 11, .triangle 12 13 21, .empty, .empty, .edge 21 16]),
  (232, #[.edge 0 2, .edge 0 2, .triangle 0 14 22, .empty, .empty, .empty, .empty, .triangle 4 5 17, .empty, .triangle 5 6 17, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 13 14 22, .empty, .edge 22 17]),
  (233, #[.empty, .triangle 0 2 15, .empty, .empty, .single 2, .empty, .single 16, .empty, .empty, .empty, .empty, .empty, .triangle 7 8 19, .empty, .triangle 8 9 19, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .edge 15 19]),
  (234, #[.single 0, .edge 0 2, .empty, .empty, .triangle 2 3 16, .empty, .triangle 3 4 16, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 9 10 20, .empty, .triangle 10 11 20, .empty, .empty, .empty, .empty, .empty, .edge 16 20]),
  (235, #[.edge 0 2, .edge 0 2, .empty, .empty, .empty, .empty, .empty, .triangle 4 5 17, .empty, .triangle 5 6 17, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 11 12 21, .empty, .triangle 12 13 21, .empty, .empty, .edge 17 21]),
  (236, #[.edge 0 2, .edge 0 2, .triangle 0 14 22, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 6 7 18, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .empty, .triangle 13 14 22, .empty, .edge 18 22]),
  (237, #[.edge 0 2, .edge 0 2, .triangle 0 14 22, .empty, .triangle 2 3 16, .empty, .triangle 3 4 16, .empty, .triangle 4 16 17, .empty, .empty, .triangle 6 17 18, .empty, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .triangle 13 14 22, .triangle 13 21 22, .edge 22 16]),
  (238, #[.empty, .triangle 0 2 15, .empty, .triangle 0 15 22, .empty, .empty, .empty, .triangle 4 5 17, .empty, .triangle 5 6 17, .empty, .triangle 6 17 18, .empty, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 15 17]),
  (239, #[.edge 0 2, .edge 0 2, .empty, .triangle 0 15 22, .empty, .triangle 2 15 16, .triangle 3 4 16, .empty, .empty, .empty, .triangle 6 7 18, .empty, .empty, .triangle 7 18 19, .empty, .empty, .triangle 9 19 20, .empty, .empty, .triangle 11 20 21, .empty, .empty, .triangle 13 21 22, .edge 16 18])]

def allRows (rs : List (Fin 342 × Array Star)) : Bool :=
  rs.all fun p => check (catalog p.1).val p.2

theorem actual_check : (allRows) (rows) = true := by
  native_decide

attribute [irreducible] rows

end DiskCovering.N25.Lower.B15.K8.Annulus.Stars.EightAnnulus.Block014
