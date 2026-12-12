module

public import DiskCovering.N25.Lower.B16.EdgeEnvelope.Catalog
public import DiskCovering.N25.Lower.Classification.B16CandidateSource

@[expose] public section

/-! Each sign-oriented shell edge obtains its E price from the two rods of
its own exterior face, with its original owner and shell endpoint labels. -/

namespace DiskCovering.N25.Lower.B16.EdgeEnvelope

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity DiskCovering.N25.Lower.Geometry.SupportCapacityGeometry DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry

variable {ρ : ℝ} {C : Prepared25 ρ} {n : Nat} {hB : C.boundary.count=n}
    {frame : Classification.EightHub.Source C n} (P : CatalogPlacement C hB frame)

noncomputable def rimHalf (i : Fin 8) : ℝ :=
  normalizedLength Residual.Capacity.upper (C.center (P.shell i)) (C.center (P.shell (nextShell i)))/2

theorem price (k : Fin 27) (i : Fin 8) :
    P.X i+P.Y i+((entry k).p:ℝ)*P.arc i-((entry k).m:ℝ)*rimHalf P i≤((entry k).b:ℝ) := by
  let U := Residual.Capacity.upper
  let f := P.outside i
  have m₀ : P.shell i∈f.val := by rw [show f=P.outside i from rfl,P.outside_vertices]; simp
  have m₁ : P.shell (nextShell i)∈f.val := by rw [show f=P.outside i from rfl,P.outside_vertices]; simp
  have hn := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.normalizedLength_mem Residual.Capacity.upper_pos
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) (Classification.CapacityGeometry.cover_upper C) C.general_position.no_three m₀)
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) (Classification.CapacityGeometry.cover_upper C) C.general_position.no_three m₁)
  have edge := boundary_face_capacity C.boundary C.normalizedCover (Classification.CapacityGeometry.radius_lt_half C)
    (Classification.CapacityGeometry.cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq
    (P.ownerIndex i) f (by rw [show f=P.outside i from rfl,P.outside_vertices]; simp)
    _ _ m₀ m₁ .E
  have h : P.X i+P.Y i≤viewShare (C.center (P.shell i)) (C.center (P.shell (nextShell i))) := by
    dsimp only [Classification.B16CandidateSource.CatalogPlacement.X,Classification.B16CandidateSource.CatalogPlacement.Y,Classification.B16CandidateSource.CatalogPlacement.A,Classification.B16CandidateSource.CatalogPlacement.B]
    rw [←mul_add,P.halfsteps_eq]
    cases rev : P.reversed
    · simpa only [Classification.B16CandidateSource.CatalogPlacement.orientation,rev,Bool.false_eq_true,ite_false,one_mul,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,viewShare]
        using le_abs_self (DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))))
    · simpa only [Classification.B16CandidateSource.CatalogPlacement.orientation,rev,ite_true,neg_one_mul,DiskCovering.Geometry.Basic.SignedAngle.abs_turn,viewShare]
        using neg_le_abs (DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (P.shell i)) (C.center (P.shell (nextShell i))))
  have actual := (entry k).sound (checked k) (P.arc_physical i) (x:=rimHalf P i)
    (show rimHalf P i∈Set.Icc (0:ℝ) 1 by
      dsimp only [rimHalf]
      exact ⟨by linarith [hn.1],by linarith [hn.2]⟩)
  have len : 2*rimHalf P i=normalizedLength U (C.center (P.shell i)) (C.center (P.shell (nextShell i))) := by
    dsimp only [rimHalf,U]; ring
  rw [len] at actual
  have le := (h.trans edge).trans actual
  change P.X i+P.Y i≤((entry k).b:ℝ)-((entry k).p:ℝ)*P.arc i+((entry k).m:ℝ)*rimHalf P i at le
  linarith only [le]

end DiskCovering.N25.Lower.B16.EdgeEnvelope
