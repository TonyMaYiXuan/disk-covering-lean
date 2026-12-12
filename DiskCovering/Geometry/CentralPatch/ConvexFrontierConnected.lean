module

public import DiskCovering.Geometry.CentralPatch.StarBoundaryCover
public import DiskCovering.Geometry.UnitDiskVoronoi.Boundary
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
The frontier of a compact convex planar set with an interior point is
connected.  The proof constructs the radial correspondence with the
ordinary unit circle.  Compact images of closed frontier pieces transport
the closed-cover definition of connectedness; no inverse map is assumed.
-/

namespace DiskCovering.Geometry.CentralPatch.ConvexFrontierConnected
open DiskCovering.Geometry.Basic (blend length length_nonneg length_sq sqDist_pos sqNorm vadd vsmul vsub)
noncomputable section

def direction (u x : Point) : Point :=
  vsmul (1/length (vsub x u)) (vsub x u)

theorem radial_length_pos {u x : Point} (hx : x ≠ u) : 0 < length (vsub x u) :=
  Real.sqrt_pos.mpr (sqDist_pos hx)

theorem direction_sqNorm {u x : Point} (hx : x ≠ u) : sqNorm (direction u x) = 1 := by
  have hl := radial_length_pos hx
  have hid : sqNorm (direction u x) =
      (1/length (vsub x u))^2*sqNorm (vsub x u) := by
    dsimp [direction, vsmul, sqNorm]
    ring
  rw [hid, ← length_sq]
  field_simp [hl.ne']

theorem direction_reconstruct {u x : Point} (hx : x ≠ u) :
    vadd u (vsmul (length (vsub x u)) (direction u x)) = x := by
  have hl := radial_length_pos hx
  have hinv : length (vsub x u) * (1 / length (vsub x u)) = 1 := by
    field_simp [hl.ne']
  apply Prod.ext
  · change u.1 + length (vsub x u) * ((1 / length (vsub x u)) * (x.1-u.1)) = x.1
    rw [← mul_assoc, hinv, one_mul]
    ring
  · change u.2 + length (vsub x u) * ((1 / length (vsub x u)) * (x.2-u.2)) = x.2
    rw [← mul_assoc, hinv, one_mul]
    ring

theorem direction_continuousOn (u : Point) (S : Set Point) (hu : u ∉ S) :
    ContinuousOn (direction u) S := by
  intro x hx
  have hxu : x ≠ u := by intro he; exact hu (he ▸ hx)
  have hl := radial_length_pos hxu
  have hlen : ContinuousAt (fun y : Point => length (vsub y u)) x := by
    fun_prop [length, vsub, sqNorm]
  have hinv : ContinuousAt (fun y : Point => 1/length (vsub y u)) x :=
    continuousAt_const.div hlen hl.ne'
  have h1 : ContinuousAt (fun y : Point => (1/length (vsub y u))*(y.1-u.1)) x :=
    hinv.mul (by fun_prop)
  have h2 : ContinuousAt (fun y : Point => (1/length (vsub y u))*(y.2-u.2)) x :=
    hinv.mul (by fun_prop)
  exact (h1.prodMk h2).continuousWithinAt

theorem direction_on_ray {u d : Point} {t : ℝ} (hd : sqNorm d = 1) (ht : 0 < t) :
    direction u (vadd u (vsmul t d)) = d := by
  have hsq : sqNorm (vsub (vadd u (vsmul t d)) u) = t^2 := by
    calc
      _ = t^2*sqNorm d := by dsimp [sqNorm, vsub, vadd, vsmul]; ring
      _ = _ := by rw [hd, mul_one]
  have hlen : length (vsub (vadd u (vsmul t d)) u) = t := by
    have hs := length_sq (vsub (vadd u (vsmul t d)) u)
    have hn := length_nonneg (vsub (vadd u (vsmul t d)) u)
    rw [hsq] at hs
    nlinarith only [hs, hn, ht]
  unfold direction
  rw [hlen]
  apply Prod.ext <;> dsimp [vsmul, vsub, vadd]
  all_goals field_simp [ht.ne']; ring

theorem frontier_direction_surjective {K : Set Point} (hK : IsCompact K)
    {u : Point} (hu : u ∈ interior K) {d : Point} (hd : sqNorm d = 1) :
    ∃ x ∈ frontier K, direction u x = d := by
  let ray : ℝ → Point := fun t => vadd u (vsmul t d)
  have hcont : Continuous ray := by
    dsimp [ray, vadd, vsmul]
    fun_prop
  let T : Set ℝ := ray ⁻¹' interior K
  have hT : IsOpen T := isOpen_interior.preimage hcont
  have h0 : (0 : ℝ) ∈ T := by simpa [T, ray, vadd, vsmul] using hu
  obtain ⟨delta, hd0, _, hdelta⟩ :=
    Circle.CircleArcConvexity.exists_right_mem_open hT h0 (by norm_num : (0 : ℝ) < 1)
  let z : Point := ray delta
  have hzK : z ∈ K := interior_subset hdelta
  have hzsq : sqDist z u = delta^2 := by
    calc
      _ = delta^2*sqNorm d := by dsimp [z, ray, sqDist, vadd, vsmul, sqNorm]; ring
      _ = _ := by rw [hd, mul_one]
  have hzu : z ≠ u := by
    intro he
    rw [he] at hzsq
    simp only [sqDist, sub_self] at hzsq
    nlinarith only [hzsq, sq_pos_of_pos hd0]
  obtain ⟨t, ht, hfront⟩ := DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray_frontier hK u z hzK hzu
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ht
  have he : DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray u z t = vadd u (vsmul (t*delta) d) := by
    apply Prod.ext <;> dsimp [DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray, z, ray, vadd, vsmul, vsub] <;> ring
  refine ⟨DiskCovering.Geometry.CentralPatch.StarBoundaryCover.ray u z t, hfront, ?_⟩
  rw [he]
  exact direction_on_ray hd (mul_pos ht0 hd0)

/-- A compact convex set with an interior center meets each positive ray
in only one frontier point. -/
theorem frontier_direction_injective {K : Set Point} (hK : IsCompact K)
    (hconv : Convex ℝ K) {u : Point} (hu : u ∈ interior K) :
    Set.InjOn (direction u) (frontier K) := by
  have hne {x : Point} (hx : x ∈ frontier K) : x ≠ u := by
    intro he
    exact hx.2 (he.symm ▸ hu)
  have hmem {x : Point} (hx : x ∈ frontier K) : x ∈ K := by
    have hh := hx.1
    rwa [hK.isClosed.closure_eq] at hh
  have hsmaller {x y : Point} (hx : x ∈ frontier K) (hy : y ∈ frontier K)
      (hdir : direction u x = direction u y)
      (hlt : length (vsub x u) < length (vsub y u)) : False := by
    let A := length (vsub x u)
    let B := length (vsub y u)
    have hA : 0 < A := radial_length_pos (hne hx)
    have hB : 0 < B := radial_length_pos (hne hy)
    have hfrac0 : 0 ≤ A/B := div_nonneg hA.le hB.le
    have hfrac1 : A/B < 1 := (div_lt_iff₀ hB).2 (by simpa [A, B] using hlt)
    have hxrec : x = vadd u (vsmul A (direction u x)) := (direction_reconstruct (hne hx)).symm
    have hyrec : y = vadd u (vsmul B (direction u x)) := by
      rw [hdir]
      exact (direction_reconstruct (hne hy)).symm
    have hblend : x = blend (1-A/B) u y := by
      calc
        x = vadd u (vsmul A (direction u x)) := hxrec
        _ = blend (1-A/B) u (vadd u (vsmul B (direction u x))) := by
          apply Prod.ext <;> dsimp [blend, vadd, vsmul]
          all_goals field_simp [hB.ne']; ring
        _ = _ := by rw [← hyrec]
    have hint := hconv.combo_interior_self_mem_interior hu (hmem hy)
      (sub_pos.mpr hfrac1) hfrac0 (show (1-A/B)+A/B=1 by ring)
    have hid : (1-A/B) • u+(A/B) • y = blend (1-A/B) u y := by
      apply Prod.ext <;> simp [blend]
    rw [hid, ← hblend] at hint
    exact hx.2 hint
  intro x hx y hy hdir
  rcases lt_trichotomy (length (vsub x u)) (length (vsub y u)) with hlt | he | hgt
  · exact (hsmaller hx hy hdir hlt).elim
  · calc
      x = vadd u (vsmul (length (vsub x u)) (direction u x)) :=
        (direction_reconstruct (hne hx)).symm
      _ = vadd u (vsmul (length (vsub y u)) (direction u y)) := by rw [he, hdir]
      _ = y := direction_reconstruct (hne hy)
  · exact (hsmaller hy hx hdir.symm hgt).elim

theorem unit_circle_isConnected : IsConnected {d : Point | sqNorm d = 1} := by
  have he : Set.range DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint = {d : Point | sqNorm d = 1} := by
    ext d
    constructor
    · rintro ⟨t, rfl⟩
      exact DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm t
    · intro hd
      obtain ⟨t, _, ht⟩ := DiskCovering.Geometry.UnitDiskVoronoi.exists_boundary_turn_param hd
      exact ⟨t, ht⟩
  rw [← he]
  exact isConnected_range (by fun_prop [DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint])

/-- A complete planar convex-frontier connectedness theorem, with the
interior point used only to construct the radial correspondence. -/
theorem frontier_isConnected {K : Set Point} (hK : IsCompact K)
    (hconv : Convex ℝ K) {u : Point} (hu : u ∈ interior K) :
    IsConnected (frontier K) := by
  have hF : IsCompact (frontier K) := by
    apply hK.of_isClosed_subset isClosed_frontier
    intro x hx
    have hh := hx.1
    rwa [hK.isClosed.closure_eq] at hh
  have huF : u ∉ frontier K := fun h => h.2 hu
  have hdir := direction_continuousOn u (frontier K) huF
  have hinj := frontier_direction_injective hK hconv hu
  refine ⟨DiskCovering.Geometry.CentralPatch.StarBoundaryCover.frontier_nonempty hK ⟨u, interior_subset hu⟩, ?_⟩
  rw [isPreconnected_closed_iff]
  intro A B hA hB hcover hAnonempty hBnonempty
  let DA : Set Point := direction u '' (frontier K ∩ A)
  let DB : Set Point := direction u '' (frontier K ∩ B)
  have hDA : IsCompact DA := (hF.inter_right hA).image_of_continuousOn
    (hdir.mono Set.inter_subset_left)
  have hDB : IsCompact DB := (hF.inter_right hB).image_of_continuousOn
    (hdir.mono Set.inter_subset_left)
  have hunit {x : Point} (hx : x ∈ frontier K) : sqNorm (direction u x) = 1 := by
    apply direction_sqNorm
    intro he
    exact huF (he ▸ hx)
  have hcoverD : {d : Point | sqNorm d = 1} ⊆ DA ∪ DB := by
    intro d hd
    obtain ⟨x, hx, hxd⟩ := frontier_direction_surjective hK hu hd
    rcases hcover hx with hxA | hxB
    · exact Or.inl ⟨x, ⟨hx,hxA⟩, hxd⟩
    · exact Or.inr ⟨x, ⟨hx,hxB⟩, hxd⟩
  have hDAne : ({d : Point | sqNorm d = 1} ∩ DA).Nonempty := by
    obtain ⟨x, hx, hxA⟩ := hAnonempty
    exact ⟨direction u x, hunit hx, ⟨x, ⟨hx,hxA⟩, rfl⟩⟩
  have hDBne : ({d : Point | sqNorm d = 1} ∩ DB).Nonempty := by
    obtain ⟨x, hx, hxB⟩ := hBnonempty
    exact ⟨direction u x, hunit hx, ⟨x, ⟨hx,hxB⟩, rfl⟩⟩
  obtain ⟨d, _, hdA, hdB⟩ := (isPreconnected_closed_iff.mp unit_circle_isConnected.2)
    DA DB hDA.isClosed hDB.isClosed hcoverD hDAne hDBne
  obtain ⟨x, hx, hxd⟩ := hdA
  obtain ⟨y, hy, hyd⟩ := hdB
  have hxy : x = y := hinj hx.1 hy.1 (hxd.trans hyd.symm)
  exact ⟨x, hx.1, hx.2, hxy.symm ▸ hy.2⟩

end
end DiskCovering.Geometry.CentralPatch.ConvexFrontierConnected
