module

public import DiskCovering.N26.Upper.Transport

@[expose] public section

namespace DiskCovering.N26.Upper
open DiskCovering.N26.Root (centersAt anchorsAt configuration)
open Geometry.Basic (sqNorm)
noncomputable section

def base (s : Fin 4) : Fin 16 := ⟨s.val,by omega⟩

theorem boundary_routes : ∀ i : Fin 16, ∃ s : Fin 4, ∃ g : Fin 4,
    anchorPerm g (base s) = i ∧
    owner i ∈ [perm g (owner (base s)), perm g (owner (next (base s)))] ∧
    owner (next i) ∈ [perm g (owner (base s)), perm g (owner (next (base s)))] :=
  by decide +kernel

theorem boundary_geometry_exact (z : Root.Variables) (hz : z ∈ Root.box)
    (hh : Root.residual z = 0) :
    (∀ i : Fin 16, sqNorm (anchorsAt z i) = 1) ∧ ∀ i : Fin 16,
      sqDist (anchorsAt z i) (centersAt z (owner i)) = z 2 ∧
      sqDist (anchorsAt z i) (centersAt z (owner (next i))) = z 2 := by
  have h := (quarter_facts z hz hh).1
  have quarter (s : Fin 4) :
      sqNorm (anchorsAt z (base s)) = 1 ∧
      sqDist (anchorsAt z (base s)) (centersAt z (owner (base s))) = z 2 ∧
      sqDist (anchorsAt z (base s)) (centersAt z (owner (next (base s)))) = z 2 := by
    fin_cases s
    · exact ⟨h.unit0,h.e00,h.e01⟩
    · exact ⟨h.unit1,h.e11,h.e12⟩
    · exact ⟨h.unit2,h.e22,h.e23⟩
    · exact ⟨h.unit3,h.e33,h.e34⟩
  have each (i : Fin 16) :
      sqNorm (anchorsAt z i) = 1 ∧
      sqDist (anchorsAt z i) (centersAt z (owner i)) = z 2 ∧
      sqDist (anchorsAt z i) (centersAt z (owner (next i))) = z 2 := by
    obtain ⟨s,g,hi,h0,h1⟩ := boundary_routes i
    have rod (j : Fin 26)
        (hj : j ∈ [perm g (owner (base s)), perm g (owner (next (base s)))]) :
        sqDist (anchorsAt z i) (centersAt z j) = z 2 := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl
      · rw [←hi,perm_anchor,perm_center,act_dist]
        exact (quarter s).2.1
      · rw [←hi,perm_anchor,perm_center,act_dist]
        exact (quarter s).2.2
    exact ⟨by rw [←hi,perm_anchor,act_norm]; exact (quarter s).1,rod _ h0,rod _ h1⟩
  exact ⟨fun i => (each i).1,fun i => (each i).2⟩

theorem boundary_geometry (z : Root.Variables) (hz : z ∈ Root.box)
    (hh : Root.residual z = 0) :
    (∀ i : Fin 16, sqNorm (anchorsAt z i) = 1) ∧ Endpoints z (Real.sqrt (z 2)) := by
  obtain ⟨hu,he⟩ := boundary_geometry_exact z hz hh
  have ht := (enclose z hz).1.t.1
  norm_num [ib] at ht
  have r2 := Real.sq_sqrt (show 0 ≤ z 2 by linarith)
  refine ⟨hu,fun i => ?_⟩
  rw [r2]
  exact ⟨(he i).1.le,(he i).2.le⟩

/-- The closed-disk upper cover uses the actual circle construction throughout.
The geometric argument needs only the remaining circumradius equation on the box. -/
theorem covers_at (z : Root.Variables) (hz : z ∈ Root.box) (hh : Root.residual z = 0) :
    covers 26 (centersAt z) (Real.sqrt (z 2)) := by
  obtain ⟨hu,he⟩ := boundary_geometry z hz hh
  have ht := (enclose z hz).1.t
  obtain ⟨hl,hh'⟩ := ht
  norm_num [ib] at hl hh'
  have hsmall : (Real.sqrt (z 2))^2 < 1 := by rw [Real.sq_sqrt (by linarith : 0 ≤ z 2)]; linarith
  exact covers_of_geometric_data z _ (Real.sqrt_nonneg _) hsmall he hu
    (fun i => rayPos_sound hz (adjacent_checked i))
    (rayPos_sound hz surrounding_checked.1) (rayPos_sound hz surrounding_checked.2.1)
    (rayPos_sound hz surrounding_checked.2.2) (steps_valid z hz) (inner_witness z hz hh)

theorem covers_of_isolation (isolated : ∃! x, Root.IsRoot x) :
    covers 26 configuration radius := by
  have hx := Root.coordinates_isRoot isolated
  exact covers_at Root.coordinates hx.1 (Root.residual_eq_zero hx)

end
end DiskCovering.N26.Upper
