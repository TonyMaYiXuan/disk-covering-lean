module

public import DiskCovering.Energy.SupportCapacity.PolygonRayCover

@[expose] public section

namespace DiskCovering.N24.Lower.B14.OrientedSectorCover
open Geometry.FiniteComplex.FiniteCircularCaps Geometry.CentralPatch.DiskRayCone
open scoped BigOperators Classical

/-- A positive lift shorter than half a turn cannot cross between two
different integer translates of the same closed cap of width at most one half. -/
theorem between {c w x y t : ℝ} (hw : w≤1/2) (short : y-x<1/2)
    (xt : x<t) (ty : t≤y)
    (hl : PeriodicCap c w x) (hr : PeriodicCap c w y) : PeriodicCap c w t := by
  obtain ⟨k,hk⟩ := hl
  obtain ⟨l,hℓ⟩ := hr
  obtain ⟨kx,xk⟩ := abs_le.mp hk
  obtain ⟨ly,yl⟩ := abs_le.mp hℓ
  have eq : k=l := by
    rcases lt_trichotomy k l with h|e|h
    · have sep : (k:ℝ)+1≤(l:ℝ) := by exact_mod_cast (show k+1≤l by omega)
      linarith
    · exact e
    · have sep : (l:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show l+1≤k by omega)
      linarith
  subst l
  exact ⟨k,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- Only upcrossings spend directional width. A single-use edge may
therefore charge its actual positive turn; an entire repeated guard can
continue charging its one common original disk. -/
theorem one_le_sum {n : ℕ} {ι : Type*} [Fintype ι] (v : ℕ → ℝ)
    (owner : Fin n → ι) (center width : ι → ℝ)
    (full : v 0+1≤v n)
    (size : ∀ j,width j∈Set.Icc (0:ℝ) (1/2))
    (short : ∀ i : Fin n,v (i.val+1)-v i.val<1/2)
    (ends : ∀ i : Fin n,v i.val<v (i.val+1) →
      PeriodicCap (center (owner i)) (width (owner i)) (v i.val) ∧
      PeriodicCap (center (owner i)) (width (owner i)) (v (i.val+1))) :
    1≤∑ j,width j := by
  apply Geometry.FiniteComplex.FiniteCircularCaps.one_le_sum_widths (fun j=>normalizeCenter (center j)) width
    (fun j => normalizeCenter_mem _) (fun j=>⟨(size j).1,(size j).2.trans (by norm_num)⟩)
  intro t _ht
  let k : ℤ := ⌊v 0-t⌋+1
  have k₁ : v 0<t+(k:ℝ) := by
    have := Int.lt_floor_add_one (v 0-t)
    dsimp only [k]
    push_cast
    linarith
  have k₂ : t+(k:ℝ)≤v n := by
    have := Int.floor_le (v 0-t)
    dsimp only [k]
    push_cast
    linarith
  obtain ⟨u,hu,l,h⟩ := Energy.SupportCapacity.PolygonRayCover.upcross v (t+k) n k₁ k₂
  let i : Fin n := ⟨u,hu⟩
  obtain ⟨pl,pr⟩ := ends i (l.trans_le h)
  obtain ⟨j,hit⟩ := between (size (owner i)).2 (short i) l h pl pr
  refine ⟨owner i,(periodicCap_normalize_iff _ _ _).mpr ⟨j-k,?_⟩⟩
  rw [Int.cast_sub]
  rwa [show t-center (owner i)-((j:ℝ)-(k:ℝ))=t+(k:ℝ)-center (owner i)-(j:ℝ) by ring]

end DiskCovering.N24.Lower.B14.OrientedSectorCover
