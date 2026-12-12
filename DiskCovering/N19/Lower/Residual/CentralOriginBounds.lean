module

public import DiskCovering.N19.Lower.Classification.HexagonFaces
public import DiskCovering.N19.Lower.Residual.RawCapacity
public import DiskCovering.N19.Lower.Energy.Scalar.RadialResource
public import DiskCovering.N19.Lower.Energy.Scalar.Foundation
public import DiskCovering.N19.Lower.Geometry.BarycenterWitnessRadius

@[expose] public section

/-!
The small central circumcenter is an actual nearest-triple witness.
Its bounds come from the ORIGINAL positive barycentric origin weights,
the true rods and the actual interior-radius lower bound; they are not
asserted as a condition of the six-point finite theorem.
-/

namespace DiskCovering.N19.Lower.Residual.Hexagon.CentralOriginBounds
open Root (radius radius_pos)
open DiskCovering.Geometry.Basic (length)

open Classification.Model Classification.HexagonFaces
noncomputable section

theorem inner_length_lower {ρ : ℝ} (raw : RawCircle ρ)
    (i : Fin (raw.B + raw.I)) (hi : raw.B ≤ i.val) :
    3*radius/5 < length (raw.sites i) := by
  obtain ⟨j, rfl⟩ := Classification.RawGeometry.cycleSiteIndex_surjective raw
    (Classification.NumericalActual.census raw).1 i ((Classification.RawGeometry.interior_iff raw i).mpr hi)
  have h := DiskCovering.N19.Lower.Energy.Scalar.RadialResource.cycle_radius_lower raw j
  have hh := (lt_div_iff₀ radius_pos).mp h
  change _ < length (raw.cycleNode j)
  nlinarith

theorem face_small {ρ : ℝ} (raw : RawCircle ρ)
    {f : Face (raw.B + raw.I)} (hf : f ∈ innerFaces raw.faces)
    (horigin : PositiveOrigin raw.sites f) :
    length (raw.faceWitness f) < 4*radius/5 ∧
      ∀ i ∈ faceVertices f, length (raw.sites i) < 9*radius/5 := by
  classical
  obtain ⟨l₁,l₂,l₃,h₁,h₂,h₃,hs,hx,hy⟩ := horigin
  let a : Fin 3 → Point := ![raw.sites f.1, raw.sites f.2.1, raw.sites f.2.2]
  let lam : Fin 3 → ℝ := ![l₁,l₂,l₃]
  have hinner := (Finset.mem_filter.mp hf).2
  change raw.B ≤ f.1.val ∧ raw.B ≤ f.2.1.val ∧ raw.B ≤ f.2.2.val at hinner
  have hr := raw.face_witness f (Finset.mem_filter.mp hf).1
  have hrods (j : Fin 3) : sqDist (raw.faceWitness f) (a j) ≤ radius^2 := by
    fin_cases j
    · exact hr.2.2.2.1.trans (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.rho_sq_le raw)
    · change sqDist (raw.faceWitness f) (raw.sites f.2.1) ≤ radius^2
      rw [← hr.2.1]
      exact hr.2.2.2.1.trans (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.rho_sq_le raw)
    · change sqDist (raw.faceWitness f) (raw.sites f.2.2) ≤ radius^2
      rw [← hr.2.2.1]
      exact hr.2.2.2.1.trans (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.rho_sq_le raw)
  have hlen (j : Fin 3) : 3*radius/5 < length (a j) := by
    fin_cases j
    · exact inner_length_lower raw _ hinner.1
    · exact inner_length_lower raw _ hinner.2.1
    · exact inner_length_lower raw _ hinner.2.2
  have h := DiskCovering.N19.Lower.Geometry.BarycenterWitnessRadius.three_fifths Finset.univ lam a
    (raw.faceWitness f) radius_pos (by simp)
    (fun j _ => by
      fin_cases j
      · exact h₁
      · exact h₂
      · exact h₃)
    (by simpa [lam, Fin.sum_univ_succ, add_assoc] using hs)
    (by simpa [lam, a, Fin.sum_univ_succ, add_assoc] using hx)
    (by simpa [lam, a, Fin.sum_univ_succ, add_assoc] using hy)
    (fun j _ => hlen j) (fun j _ => hrods j)
  refine ⟨h.1, ?_⟩
  intro i hi
  simp only [faceVertices, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl
  · exact h.2 0 (Finset.mem_univ _)
  · exact h.2 1 (Finset.mem_univ _)
  · exact h.2 2 (Finset.mem_univ _)

theorem central_small {ρ : ℝ} (raw : RawCircle ρ) (filled : FilledCircle raw)
    {hk : raw.k = 6} (role : FaceRole raw hk) (hkind : role.kind = .central) :
    length (raw.faceWitness (actualFace raw hk role.kind role.start role.reverse 0)) <
        4*radius/5 ∧
      ∀ i ∈ faceVertices (actualFace raw hk role.kind role.start role.reverse 0),
        length (raw.sites i) < 9*radius/5 :=
  face_small raw (role.face_mem 0) (role.central_origin DiskCovering.N19.Lower.Energy.Scalar.Foundation.actual filled hkind)

end
end DiskCovering.N19.Lower.Residual.Hexagon.CentralOriginBounds
