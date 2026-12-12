module

public import DiskCovering.N30.Lower.Candidate.Embeddings.Block000
public import DiskCovering.N30.Lower.Candidate.Angles.PhysicalExit
meta import DiskCovering.N30.Lower.Candidate.Embeddings.Block000
meta import DiskCovering.N30.Lower.Candidate.Angles.PhysicalExit

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Embeddings
open Root (radius)

open DiskCovering.N30.Lower.Candidate.Angles Angles.DataShards DiskCovering.N30.Lower.Candidate.Bernstein DiskCovering.N30.Lower.Candidate.Stress Force.Stress
open scoped Matrix

def targetFaces (r : Row) : List Face := r.originalFaces.map (translateFace r.images)
def chain (r : Row) : FaceChain :=
  fun j => if allowedFaces.getD j.val (30,30,30) ∈ targetFaces r then 1 else 0

theorem embedded_chains : allRows.all (fun r =>
    (List.finRange 80).all (fun j => decide ((boundaryMatrix *ᵥ chain r) j=ownerCycle j))) = true := by
  native_decide

theorem embedded_boundary {r : Row} (hr : r ∈ allRows) : boundaryMatrix *ᵥ chain r = ownerCycle := by
  funext j
  have hh := List.all_eq_true.mp embedded_chains r hr
  exact of_decide_eq_true (List.all_eq_true.mp hh j (List.mem_finRange j))

/-- The full 42 physical face witnesses from each registered installation give a relative
filling of precisely the same outer cycle after the advertised bijection. -/
theorem installed_exit {r : Row} (hr : r ∈ allRows) (c : Fin 30 → Point) (φ : Anchor → ℝ)
    (ρ : ℝ) (hρ : 0≤ρ) (hlo : ∀ j, 0≤cyclicGap φ j) (hφ : Capped φ) (hrim : Rim c φ ρ)
    (hfaces : ∀ f ∈ r.originalFaces, Cech c ρ (translateFace r.images f)) : radius≤ρ := by
  apply complete_angle_cech_exit c φ ρ hρ hlo hφ hrim (chain r) (embedded_boundary hr)
  intro j hj
  have hf : allowedFaces.getD j.val (30,30,30) ∈ targetFaces r := by
    by_contra h
    have hz : chain r j = 0 := ite_eq_right h
    exact zero_ne_one (hz.symm.trans hj)
  obtain ⟨f,hm,he⟩ := List.mem_map.mp hf
  exact he ▸ hfaces f hm

end DiskCovering.N30.Lower.Candidate.Embeddings
