module

public import DiskCovering.N22.Lower.Certificates.ActualNetworkTransport

@[expose] public section

/-! Finite endpoint labels may use either side of the original one-turn
cut. Congruence modulo the original owner count proves equality of physical
pins and hence the original endpoint rod. No numerical angle is supplied. -/

namespace DiskCovering.N22.Lower.Certificates.BoundaryPinTransport

open DiskCovering.N22.Lower.Classification Geometry.UnitDiskVoronoi DiskCovering.N22.Lower.Certificates.ActualNetworkTransport
noncomputable section

variable (D : StrictVoronoiCover)

def residue (p : Fin (D.B+1)) : Fin D.B :=
  ⟨p.val%D.B,Nat.mod_lt _ D.boundary.count_pos⟩

theorem pin_eq_residue (p : Fin (D.B+1)) :
    boundaryPoint (D.boundary.turns p)=
      boundaryPoint (D.boundary.turns (residue D p).castSucc) := by
  by_cases hp : p.val<D.B
  · have he : (residue D p).castSucc=p := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hp
    rw [he]
  · have he : p=Fin.last D.B := by apply Fin.ext; have h := p.isLt; simp; omega
    subst p
    have hr : residue D (Fin.last D.B)=⟨0,D.boundary.count_pos⟩ := by
      apply Fin.ext
      simp [residue]
    rw [hr,D.boundary.period]
    have hzero : (⟨0,D.boundary.count_pos⟩ : Fin D.B).castSucc = ⟨0,by omega⟩ := Fin.ext rfl
    rw [hzero]
    simpa only [Int.cast_one] using
      Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift
        (D.boundary.turns ⟨0,by omega⟩) (1 : ℤ)

theorem endpoint_of_residue (p : Fin (D.B+1)) (o : Fin D.B)
    (h : p.val%D.B=o.val ∨ p.val%D.B=(o.val+1)%D.B) :
    EndpointOf D p (D.boundary.owner o) := by
  refine ⟨o,rfl,?_⟩
  rcases h with h | h
  · left
    have he : residue D p=o := Fin.ext h
    rw [pin_eq_residue,he]
  · right
    have he : residue D p=D.boundary.next o := by
      apply Fin.ext
      exact h
    rw [pin_eq_residue,he]
    exact (D.boundary.switch_eq_next_start o).symm

end
end DiskCovering.N22.Lower.Certificates.BoundaryPinTransport
