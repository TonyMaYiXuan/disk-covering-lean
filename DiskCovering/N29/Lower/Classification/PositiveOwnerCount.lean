module

public import DiskCovering.N29.Lower.Classification.BoundaryOwners
public import DiskCovering.N29.Lower.Classification.NineDisk

@[expose] public section

namespace DiskCovering.N29.Lower.Classification
open Geometry.Basic (length sqNorm sqNorm_scale unitDisk_iff vsmul)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open Set DiskCovering.N29.Lower.Classification.NineDisk
open scoped Classical

noncomputable def positiveOwners {n : ℕ} (d : Fin n → Point) : Finset (Fin n) :=
  Finset.univ.filter (StrictOwner d)

@[simp] theorem mem_positiveOwners {n : ℕ} {d : Fin n → Point} {i : Fin n} :
    i ∈ positiveOwners d ↔ StrictOwner d i := by simp [positiveOwners]

/-- The closed union of full-plane cells of the positive owners contains every
exterior point. Its radial limit thus also covers every boundary tie, including
points with additional labels whose individual responsibility is a singleton. -/
theorem positive_owner_at_boundary {M n : ℕ} {r : ℝ} {d : Fin n → Point}
    (hm : CappedMinimum M n r d) (u : Rim) :
    ∃ i ∈ positiveOwners d, ∀ j, sqDist u.val (d i) ≤ sqDist u.val (d j) := by
  classical
  let P := positiveOwners d
  let good : Set ℝ := ⋃ i : P, ⋂ j : Fin n,
    {t : ℝ | sqDist (vsmul t u.val) (d i.val) ≤ sqDist (vsmul t u.val) (d j)}
  have closed : IsClosed good := by
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iInter
    intro j
    apply isClosed_le <;> fun_prop [sqDist,vsmul]
  have exterior : Ioi (1:ℝ) ⊆ good := by
    intro t ht
    have ht' : 1 < t := ht
    let v := vsmul t u.val
    have hv : 1 < sqNorm v := by
      rw [show sqNorm v = t^2*sqNorm u.val from sqNorm_scale _ _, u.property, mul_one]
      nlinarith [mul_pos (sub_pos.mpr ht') (show 0 < t+1 by linarith)]
    let zero : Fin n := ⟨0, hm.count_pos⟩
    obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun j => sqDist v (d j))
      ⟨zero, Finset.mem_univ _⟩
    have hn j := hmin j (Finset.mem_univ _)
    have hi : i ∈ P := mem_positiveOwners.mpr
      (strictOwner_of_exterior (by linarith [hm.radial_wall i,sq_pos_of_pos (cover_radius_pos hm.covering)])
        hm.distinct hv hn)
    exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, Set.mem_iInter.mpr hn⟩
  have hx : (1:ℝ) ∈ closure (Ioi (1:ℝ)) := by simp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((closed.closure_subset_iff.mpr exterior) hx)
  refine ⟨i.val,i.property,fun j => ?_⟩
  simpa [vsmul] using (Set.mem_iInter.mp hi j)

theorem positive_subset_touch {M n : ℕ} {r : ℝ} {d : Fin n → Point}
    (h : CappedMinimum M n r d) : positiveOwners d ⊆ touches d r := by
  intro i hi
  obtain ⟨p, hp⟩ := StrictOwner.weak (mem_positiveOwners.mp hi)
  exact mem_touches.mpr ⟨p.val, p.property,
    cell_distance_le h.covering ⟨(unitDisk_iff _).mpr p.property.le,hp⟩⟩

theorem fifteen_positiveOwners {M n : ℕ} {r : ℝ} {d : Fin n → Point}
    (h : CappedMinimum M n r d) (hu : r ≤ (Root.cap : ℝ)) : 15 ≤ (positiveOwners d).card := by
  let P := positiveOwners d
  have h1 : r < 1 := hu.trans_lt (by norm_num [Root.cap])
  have hp (i : P) : 0 < length (d i.val) := by
    linarith [NineDisk.far h.covering.1 i.val (positive_subset_touch h i.property)]
  have hfull : ∀ u, sqNorm u = (1:ℝ)^2 → ∃ i : P, sqDist u (d i.val) ≤ r^2 := by
    intro u hu'
    have hunit : sqNorm u = 1 := by simpa using hu'
    obtain ⟨i,hi,hnear⟩ := positive_owner_at_boundary h ⟨u,hunit⟩
    exact ⟨⟨i,hi⟩,cell_distance_le h.covering ⟨(unitDisk_iff _).mpr hunit.le,hnear⟩⟩
  have hs := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths (fun i : P => d i.val) 1 r (by norm_num) hp hfull
  have hh : (1:ℝ) ≤ ∑ _i : P, Real.arcsin r / Real.pi := hs.trans
    (Finset.sum_le_sum (fun i _ => NineDisk.width_le h.covering.1 h1 (hp i)))
  have hmass : Real.pi ≤ ((positiveOwners d).card : ℝ)*Real.arcsin r := by
    have h' : 1 ≤ ((positiveOwners d).card : ℝ)*Real.arcsin r/Real.pi := by
      simpa [P,nsmul_eq_mul,mul_div_assoc] using hh
    simpa using (le_div_iff₀ Real.pi_pos).mp h'
  by_contra! hsmall
  have h14 : ((positiveOwners d).card : ℝ) ≤ 14 := by exact_mod_cast (by omega : (positiveOwners d).card ≤ 14)
  have ht := mul_le_mul_of_nonneg_right h14 (Real.arcsin_nonneg.mpr h.covering.1)
  linarith [Real.arcsin_le_arcsin hu,NineDisk.asin_upper14]

end DiskCovering.N29.Lower.Classification
