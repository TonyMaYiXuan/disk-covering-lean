module

public import DiskCovering.N25.Lower.B14.ShortEndpoint
public import DiskCovering.N25.Lower.B14.SupportTangents
public import DiskCovering.N25.Lower.Classification.CentralCountAlternatives
public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle
public import DiskCovering.Energy.Analytic.RadialEndpointCapacity
public import DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups
public import DiskCovering.Geometry.Circle.CircleSampleCount
public import DiskCovering.Geometry.Wheel.PolarChordDistance

@[expose] public section

/-! Actual-source reduction for the eight-shell role. Three equilateral test
points can be rotated together, so the sharp circle obstruction requires
neither finitely sampled directions nor an angular measure approximation. -/

namespace DiskCovering.N25.Lower.Classification.B14LowShell
open Root (radius_lt_upper)
open DiskCovering.Geometry.Basic (length length_sq length_vsub_swap length_vsub_triangle sqDist_eq sqNorm)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical

noncomputable section

private theorem triangle_separation {R r t u : ℝ} (h : 4*r^2 < 3*R^2)
    (hc : Real.cos (u-t) = -1/2) :
    4*r^2 < sqDist (polarPoint R t) (polarPoint R u) := by
  rw [sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,hc]
  linarith only [h]

/-- A radius-R circle covered by at most three disks has 3R² ≤ 4r².
The continuous circle cannot split between disjoint closed portions. -/
theorem three_cover {n : ℕ} (c : Fin n → Point) (S : Finset (Fin n)) {R r : ℝ}
    (hcard : S.card ≤ 3) (hc : ∀ t, ∃ i ∈ S, sqDist (polarPoint R t) (c i) ≤ r^2) :
    3*R^2 ≤ 4*r^2 := by
  classical
  by_contra! h
  let α := 2*Real.pi/3
  have hα : Real.cos α = -1/2 := by
    have he : α=Real.pi-Real.pi/3 := by dsimp [α]; ring
    rw [he,Real.cos_pi_sub,Real.cos_pi_div_three]; ring
  have hα2 : Real.cos (2*α) = -1/2 := by
    have he : 2*α=2*Real.pi-α := by dsimp [α]; ring
    rw [he,Real.cos_two_pi_sub,hα]
  have far (t : ℝ) : 4*r^2 < sqDist (polarPoint R t) (polarPoint R (t+α)) :=
    triangle_separation h (by rw [show t+α-t=α by ring,hα])
  have far2 (t : ℝ) : 4*r^2 < sqDist (polarPoint R t) (polarPoint R (t+α+α)) :=
    triangle_separation h (by rw [show t+α+α-t = 2*α by ring,hα2])
  have distinct {x y : Point} {i j : Fin n} (hd : 4*r^2<sqDist x y)
      (hx : sqDist x (c i) ≤ r^2) (hy : sqDist y (c j) ≤ r^2) : i≠j := by
    rintro rfl
    exact (not_lt_of_ge (DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance hx hy)) hd
  obtain ⟨a,ha,h0⟩ := hc 0
  obtain ⟨b,hb,h1⟩ := hc (0+α)
  have hab := distinct (far 0) h0 h1
  let K := Set.range (polarPoint R)
  let A := diskUnion c r {a}
  let B := diskUnion c r (S.erase a)
  have hK : IsConnected K := isConnected_range (by fun_prop [polarPoint])
  have coverK : K ⊆ A ∪ B := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨i,hi,hit⟩ := hc t
    by_cases e : i=a
    · exact Or.inl ⟨i,Finset.mem_singleton.mpr e,hit⟩
    · exact Or.inr ⟨i,Finset.mem_erase.mpr ⟨e,hi⟩,hit⟩
  obtain ⟨x,⟨t,rfl⟩,hA,hB⟩ := isPreconnected_closed_iff.mp hK.2 A B
    (diskUnion_closed c r {a}) (diskUnion_closed c r (S.erase a)) coverK
    ⟨polarPoint R 0,⟨0,rfl⟩,a,Finset.mem_singleton_self _,h0⟩
    ⟨polarPoint R (0+α),⟨0+α,rfl⟩,b,Finset.mem_erase.mpr ⟨hab.symm,hb⟩,h1⟩
  obtain ⟨a',ha',hta⟩ := hA
  have hlabel : a'=a := Finset.mem_singleton.mp ha'
  subst a'
  obtain ⟨j,hj,htj⟩ := hB
  obtain ⟨hja,hjS⟩ := Finset.mem_erase.mp hj
  obtain ⟨k,hk,htk⟩ := hc (t+α)
  obtain ⟨l,hl,htl⟩ := hc (t+α+α)
  have hak := distinct (far t) hta htk
  have hal := distinct (far2 t) hta htl
  have hjk := distinct (far t) htj htk
  have hjl := distinct (far2 t) htj htl
  have hkl := distinct (far (t+α)) htk htl
  have inclusion : ({a,j,k,l} : Finset (Fin n)) ⊆ S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ha
    · exact hjS
    · exact hk
    · exact hl
  have hfour := Finset.card_le_card inclusion
  have hfour' : 4 ≤ S.card := by
    simpa [Ne.symm hja,hak,hal,hjk,hjl,hkl] using hfour
  omega

/-- If the true shell has eight vertices, one of them must be near the origin.
The other interior sites number at most three, even in a non-full block. -/
theorem actual_small_shell {ρ : ℝ} (C : Prepared25 ρ) (hs : C.centralShell.card=8) :
    ∃ i ∈ C.centralShell, length (C.center i) ≤ 515289/1000000 := by
  classical
  let : NeZero C.m := ⟨ne_of_gt C.positive⟩
  by_contra! hfar
  let S := interiorSites C.center \ C.centralShell
  have hsub : C.centralShell ⊆ interiorSites C.center := by
    intro i hi
    exact C.centralCutData.interior (Finset.mem_inter.mp hi).1
  have hbudget := Finset.card_sdiff_add_card_eq_card hsub
  have hcount : S.card ≤ 3 := by
    have h := C.interior_at_most_eleven
    change S.card+C.centralShell.card=(interiorSites C.center).card at hbudget
    omega
  let L : ℝ := 2761426/10000000
  have hL0 : 0<L := by norm_num [L]
  have hu : ρ < 23914631173811/100000000000000 := C.radius_lt.trans radius_lt_upper
  have hρ0 := C.cover.1
  have ht (t : ℝ) : length (polarPoint L t) = L := by
    rw [length,sqNorm_polarPoint,Real.sqrt_sq hL0.le]
  have hcov (t : ℝ) : ∃ i ∈ S, sqDist (polarPoint L t) (C.center i) ≤ ρ^2 := by
    have hregion := DiskCovering.Geometry.CentralPatch.CentralBarrier.central_disk_subset C.cover (show L≤1 by norm_num [L])
      (show L+2*ρ<1 by dsimp [L]; linarith) (ht t).le
    obtain ⟨i,hi,hcell⟩ := DiskCovering.Geometry.CentralPatch.CentralBarrier.mem_interiorRegion.mp hregion
    have hr := cell_distance_le C.cover hcell
    have hn : i ∉ C.centralShell := by
      intro hmem
      have hd := length_le_radius_of_sqDist_le hρ0 hr
      have htri := length_vsub_triangle (C.center i) (polarPoint L t) (0,0)
      rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (C.center i) (polarPoint L t),ht] at htri
      have hlen := hfar i hmem
      dsimp only [L] at hd htri
      linarith only [hd, htri, hlen, hu]
    exact ⟨i,Finset.mem_sdiff.mpr ⟨mem_interiorSites.mpr hi,hn⟩,hr⟩
  have h := three_cover C.center S hcount hcov
  have hr2 := mul_self_le_mul_self hρ0 hu.le
  dsimp [L] at h
  nlinarith only [hr2,h]

/-- Keep the true eight-edge source order. The boundary rotation commutes
with transport of the proved cardinal equality, including at the seam. -/
def supporter {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (hs : D.size=8) (i : Fin 8) : Fin C.boundary.count := C.centralSupporter D (Fin.cast hs.symm i)

private theorem cast_eight_step {n : ℕ} (hn : n=8) (i : Fin 8) :
    Fin.cast hn.symm (DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.next i) = finRotate n (Fin.cast hn.symm i) := by
  subst n
  apply Fin.ext
  exact (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm

theorem actual_support_quota {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (hs : D.size=8) : DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.Quota (supporter C D hs) := by
  classical
  intro a ha
  let T := DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.fiber (supporter C D hs) a
  let E := DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.endpoints T
  let N := C.centralShell.filter (VoronoiAdjacent C.center (C.boundary.owner a))
  let label := fun i : Fin 8 => D.vertex (Fin.cast hs.symm i)
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha
  have houter : C.boundary.owner a ∈ unitBoundaryCells C.center := by
    rw [← hi]
    change C.boundary.owner (C.centralSupporter D _) ∈ _
    rw [C.centralSupporter_owner]
    exact D.support_outer _
  have hquota := C.block_outer_neighbor_quota C.centralCutData houter
  change N.card+5 ≤ C.centralShell.card at hquota
  have hcard : C.centralShell.card=8 := D.size_eq_shell_card.symm.trans hs
  have left (j : Fin 8) (member : j∈T) : label j ∈ N := by
    have he := (DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.mem_fiber (supporter C D hs) a j).mp member
    have he' : D.support (Fin.cast hs.symm j)=C.boundary.owner a :=
      (C.centralSupporter_owner D _).symm.trans (congrArg C.boundary.owner he)
    exact Finset.mem_filter.mpr ⟨D.vertex_mem _,he' ▸ C.central_support_left_adj D _⟩
  have right (j : Fin 8) (member : j∈T) : label (DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.next j) ∈ N := by
    have he := (DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.mem_fiber (supporter C D hs) a j).mp member
    change D.vertex (Fin.cast hs.symm (DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.next j)) ∈ N
    rw [cast_eight_step hs]
    have he' : D.support (Fin.cast hs.symm j)=C.boundary.owner a :=
      (C.centralSupporter_owner D _).symm.trans (congrArg C.boundary.owner he)
    exact Finset.mem_filter.mpr ⟨D.vertex_mem _,he' ▸ C.central_support_right_adj D _⟩
  have sub : E.image label ⊆ N := by
    intro v hv
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    rcases Finset.mem_union.mp hj with hm | hm
    · exact left j hm
    · obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hm
      exact right l hl
  have hinj : Function.Injective label := by
    intro i j hij
    exact (Fin.cast_inj hs.symm).mp (D.vertex.injective hij)
  have hsize := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hinj] at hsize
  change E.card ≤ 3
  omega

theorem actual_support_shapes {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (hs : D.size=8)
    {a : Fin C.boundary.count} (ha : a∈DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.supports (supporter C D hs)) :
    (∃ i, DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.fiber (supporter C D hs) a={i}) ∨
      ∃ i, DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.fiber (supporter C D hs) a={i,DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.next i} :=
  DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups.fiber_shape _ (actual_support_quota C D hs) ha

open DiskCovering.N25.Lower.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry DiskCovering.N25.Lower.Classification.CapacityGeometry
open DiskCovering.Energy.SupportCapacity.AngleIncrement DiskCovering.Geometry.Basic.AngleIncrement

private theorem capacity_lines {a : ℝ} (ha : a ∈ physicalDomain Residual.Capacity.upper) :
    F Residual.Capacity.upper a ≤ 9647613/50000000-(50297/50000)*a ∧
    G Residual.Capacity.upper a ≤ 25508141/100000000-(50297/50000)*a ∧
    F Residual.Capacity.upper a ≤ 10066211/50000000-(56491/50000)*a :=
  DiskCovering.N25.Lower.Classification.B14SupportPrice.lines (B14.SupportTangents.Block000.row_checked 0) ha

private theorem physical_arc_bound {a : ℝ} (ha : a ∈ physicalDomain Residual.Capacity.upper) :
    a ≤ 768676/10000000 := by
  have cap : (Residual.CapacityWheel.arcCap : ℝ) ≤ 768676/10000000 := by
    norm_num [Residual.CapacityWheel.arcCap, DiskCovering.N25.Lower.Classification.AngularCaps.cap]
  exact ha.2.trans (Residual.CentralSevenCapacity.maxArc_le.trans cap)

def arc {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (i : Fin D.size) : ℝ := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (C.centralSupporter D i)

def rimTurn {ρ : ℝ} (C : Prepared25 ρ) (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock)
    (i : Fin D.size) : ℝ :=
  DiskCovering.Geometry.Basic.SignedAngle.turn (C.center (D.vertex i)) (C.center (D.vertex (finRotate D.size i)))

theorem single_prices {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (i : Fin D.size) :
    rimTurn C D i ≤ 9647613/50000000-(50297/50000)*arc C D i ∧
    rimTurn C D i ≤ 10066211/50000000-(56491/50000)*arc C D i := by
  let k := C.centralSupporter D i
  let a := arc C D i
  have hs : C.boundary.owner k ∈ (D.outsideFace i).val := by
    rw [C.centralSupporter_owner,D.outside_vertices]
    simp
  have hl : D.vertex i ∈ (D.outsideFace i).val := by rw [D.outside_vertices]; simp
  have hr : D.vertex (finRotate D.size i) ∈ (D.outsideFace i).val := by rw [D.outside_vertices]; simp
  have hF := boundary_face_basic_F C.boundary C.normalizedCover (radius_lt_half C)
    (cover_upper C) Residual.Capacity.upper_pos Residual.Capacity.upper_sq k (D.outsideFace i) hs _ _ hl hr
  have hphysical : a ∈ physicalDomain Residual.Capacity.upper :=
    (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (radius_lt_half C) (cover_upper C) k
  have hh := le_abs_self (rimTurn C D i)
  rw [rimTurn,DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at hh
  have bound : rimTurn C D i ≤ F Residual.Capacity.upper a := hh.trans hF
  have lines := capacity_lines hphysical
  exact ⟨bound.trans lines.1,bound.trans lines.2.2⟩

/-- Two actual successive edges in the same owner's radius-2U disk. The
middle vertex cancels in the same lifted angular chart. -/
private theorem common_owner_turn {r a : ℝ} {o p q v : Point}
    (hr : 0<r) (hR : 17*r^2≤1) (ha : a∈physicalDomain r)
    (ho : r*radialT r a ≤ length o)
    (hp : sqDist p o ≤ (2*r)^2) (hq : sqDist q o ≤ (2*r)^2)
    (hv : sqDist v o ≤ (2*r)^2) :
    DiskCovering.Geometry.Basic.SignedAngle.turn p q+DiskCovering.Geometry.Basic.SignedAngle.turn q v ≤ G r a := by
  have ht := (radial_bounds hr hR ha).2.2.2.2
  have htwo : 2*r < length o := by
    have hm := mul_lt_mul_of_pos_left ht hr
    nlinarith only [hm,ho,hr]
  have hO : 0<length o := by linarith
  have hwr : (2*r)^2 < sqNorm o := by
    rw [← length_sq]
    nlinarith only [mul_pos (sub_pos.mpr htwo) (show 0<length o+2*r by linarith)]
  have h0 : 0 ≤ 2*r := by positivity
  have near {z : Point} (h : sqDist z o ≤ (2*r)^2) := DiskCovering.Geometry.Rod.AngularWitness.endpoint_length_pos h0 htwo h
  have hprice (z : Point) (h : sqDist z o ≤ (2*r)^2) :
      |signedIncrement o z| ≤ Real.arcsin (2/radialT r a) := by
    rw [abs_signedIncrement hO (near h)]
    apply (DiskCovering.Energy.Analytic.RadialEndpointCapacity.rod_angle_cap h0 htwo h).trans
    apply Real.arcsin_le_arcsin
    apply (div_le_div_iff₀ hO (by linarith : 0<radialT r a)).mpr
    nlinarith only [ho]
  have h1 := signedIncrement_common_disk hwr hp hq
  have h2 := signedIncrement_common_disk hwr hq hv
  change signedIncrement p q = signedIncrement o q-signedIncrement o p at h1
  change signedIncrement q v = signedIncrement o v-signedIncrement o q at h2
  simp only [DiskCovering.Geometry.Basic.SignedAngle.turn,signed_value_eq_increment (near hp) (near hq),
    signed_value_eq_increment (near hq) (near hv),h1,h2]
  have cap : G r a = Real.arcsin (2/radialT r a)/Real.pi := by
    norm_num [basicCapacity, DiskCovering.Energy.SupportCapacity.BasicKind.shift, DiskCovering.Energy.SupportCapacity.BasicKind.span, profile]
  rw [cap,← add_div]
  apply (div_le_div_iff₀ (show 0<2*Real.pi by positivity) Real.pi_pos).mpr
  have hdiff := sub_le_sub (abs_le.mp (hprice v hv)).2 (abs_le.mp (hprice p hp)).1
  nlinarith only [mul_le_mul_of_nonneg_right hdiff Real.pi_pos.le]

theorem double_price {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (i : Fin D.size)
    (hs : D.support (finRotate D.size i) = D.support i) :
    rimTurn C D i+rimTurn C D (finRotate D.size i) ≤
      25508141/100000000-(50297/50000)*arc C D i := by
  let k := C.centralSupporter D i
  have ho : C.boundary.owner k = D.support i := C.centralSupporter_owner D i
  have physical := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover
    (radius_lt_half C) (cover_upper C) k
  have ends := boundary_arc_endpoint_bounds C.boundary (cover_upper C) k
  have radial := arc_center_norm (boundaryPoint_sqNorm _) ends.1 ends.2
  rw [ho] at radial
  have hr : Residual.Capacity.upper*radialT Residual.Capacity.upper (arc C D i) ≤ length (C.center (D.support i)) := by
    change Residual.Capacity.upper*(outerRadius Residual.Capacity.upper ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) k)/Residual.Capacity.upper) ≤ _
    have he : Residual.Capacity.upper*(outerRadius Residual.Capacity.upper ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) k)/Residual.Capacity.upper) =
        outerRadius Residual.Capacity.upper ((DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) k) := by field_simp [Residual.Capacity.upper_pos.ne']
    rw [he]
    exact radial
  have dist {u : Fin C.m} (h : VoronoiAdjacent C.center (D.support i) u) :
      sqDist (C.center u) (C.center (D.support i)) ≤ (2*Residual.Capacity.upper)^2 := by
    obtain ⟨_,w,hw1,hw2⟩ := h
    have d := DiskCovering.Geometry.Circle.CircleSampleCount.same_disk_distance
      (p := C.center u) (q := C.center (D.support i)) (c := w) (r := Residual.Capacity.upper)
      (by simpa only [sqDist_swap] using cell_distance_le (cover_upper C) hw2)
      (by simpa only [sqDist_swap] using cell_distance_le (cover_upper C) hw1)
    linarith only [d]
  have side := C.central_support_right_adj D (finRotate D.size i)
  rw [hs] at side
  have raw := common_owner_turn Residual.Capacity.upper_pos Residual.Capacity.upper_sq physical hr
    (dist (C.central_support_left_adj D i)) (dist (C.central_support_right_adj D i)) (dist side)
  exact raw.trans (capacity_lines physical).2.1

open DiskCovering.N25.Lower.Combinatorics.CyclicSupportGroups

/-- Eight actual shell edges force eight distinct original boundary arcs.
A repeated owner services two successive turns in its own polar chart,
for which the intermediate shell endpoint cancels. -/
theorem grouped_price {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (hs : D.size=8) :
    1+(50297/50000)*(∑ a∈supports (supporter C D hs),(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) a)≤
      (1242583/20000000)*8+((supports (supporter C D hs)).card:ℝ)*(13082311/100000000) := by
  classical
  let o := supporter C D hs
  let t (i : Fin 8) := rimTurn C D (Fin.cast hs.symm i)
  have pointwise (a) (ha : a∈supports o) :
      (∑ i∈fiber o a,t i)+(50297/50000)*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) a ≤
        (1242583/20000000)*(fiber o a).card+13082311/100000000 := by
    rcases fiber_shape o (actual_support_quota C D hs) ha with ⟨i,hi⟩ | ⟨i,hi⟩
    · have hm : i∈fiber o a := by rw [hi]; simp
      have hb := (single_prices C D (Fin.cast hs.symm i)).1
      change t i ≤ 9647613/50000000-(50297/50000)*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (o i) at hb
      rw [(mem_fiber o a i).mp hm] at hb
      rw [hi]
      simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,mul_one]
      linarith only [hb]
    · have hm : i∈fiber o a := by rw [hi]; simp
      have hn : next i∈fiber o a := by rw [hi]; simp
      have hmi := (mem_fiber o a i).mp hm
      have hni := (mem_fiber o a (next i)).mp hn
      have he := congrArg C.boundary.owner (hni.trans hmi.symm)
      change C.boundary.owner (C.centralSupporter D (Fin.cast hs.symm (next i)))=
        C.boundary.owner (C.centralSupporter D (Fin.cast hs.symm i)) at he
      rw [cast_eight_step hs i] at he
      simp only [C.centralSupporter_owner] at he
      have hb := double_price C D (Fin.cast hs.symm i) he
      rw [←cast_eight_step hs i] at hb
      change t i+t (next i) ≤ 25508141/100000000-
        (50297/50000)*(DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare C.boundary) (o i) at hb
      rw [hmi] at hb
      rw [hi,Finset.sum_pair (next_ne i),Finset.card_pair (next_ne i)]
      norm_num at hb ⊢; linarith only [hb]
  have regroup (v : Fin 8 → ℝ) : (∑ a∈supports o,∑ i∈fiber o a,v i)=∑ i,v i := by
    simp only [fiber,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [owner_mem o i]
  have sumPoints := Finset.sum_le_sum pointwise
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
    regroup] at sumPoints
  have hc : (∑ a∈supports o,((fiber o a).card : ℝ))=8 := by
    simpa using regroup (fun _ => (1:ℝ))
  have hw : (∑ i,t i)=1 :=
    (Equiv.sum_comp (finCongr hs.symm) (rimTurn C D)).trans (C.central_boundary_turn_one D)
  rw [hw,hc,Finset.sum_const,nsmul_eq_mul] at sumPoints
  exact sumPoints

theorem distinct_supports {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=14)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (hs : D.size=8) :
    (supports (supporter C D hs)).card=8 := by
  classical
  let o := supporter C D hs
  have sumPoints := grouped_price C D hs
  have hres := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.subset_arc_lower C.boundary (supports o) (A:=(768676/10000000:ℝ))) (fun i _ => by
    have hp := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (radius_lt_half C) (cover_upper C) i
    exact physical_arc_bound hp)
  have hcount : (C.boundary.count:ℝ)=14 := by exact_mod_cast hB
  rw [hcount] at hres
  have hupper := (counts o (actual_support_quota C D hs)).2.1
  by_contra hn
  change (supports o).card≠8 at hn
  have small : (supports o).card≤7 := by omega
  have smallR : ((supports o).card:ℝ)≤7 := by exact_mod_cast small
  linarith only [sumPoints,hres,smallR]

private theorem short_price {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (i : Fin D.size)
    (hsmall : length (C.center (D.vertex i))≤515289/1000000 ∨
      length (C.center (D.vertex (finRotate D.size i)))≤515289/1000000) :
    rimTurn C D i+(56491/50000)*arc C D i≤2003/10000 := by
  let k := C.centralSupporter D i
  let f := D.outsideFace i
  have ho : C.boundary.owner k∈f.val := by
    rw [C.centralSupporter_owner,D.outside_vertices]
    simp
  have h1 : D.vertex i∈f.val := by rw [D.outside_vertices]; simp
  have h2 : D.vertex (finRotate D.size i)∈f.val := by rw [D.outside_vertices]; simp
  have rods (j) (h : j∈f.val) := cell_distance_le (cover_upper C)
    (f.witness_mem C.normalizedCover.no_three_collinear j h)
  have ha := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (radius_lt_half C) (cover_upper C) k
  have ends := boundary_arc_endpoint_bounds C.boundary (cover_upper C) k
  have hw := arc_witness_norm (boundaryPoint_sqNorm _) Residual.Capacity.upper_pos.le ends.1 ends.2 (rods _ ho)
  have hx : sqDist (C.center (D.vertex i)) f.witness≤Residual.Capacity.upper^2 := by
    rw [sqDist_swap]; exact rods _ h1
  have hy : sqDist (C.center (D.vertex (finRotate D.size i))) f.witness≤Residual.Capacity.upper^2 := by
    rw [sqDist_swap]; exact rods _ h2
  have hs : length (C.center (D.vertex i))≤(DiskCovering.N25.Lower.Classification.B14Clipped.short:ℝ) ∨
      length (C.center (D.vertex (finRotate D.size i)))≤(DiskCovering.N25.Lower.Classification.B14Clipped.short:ℝ) := by
    simpa [DiskCovering.N25.Lower.Classification.B14Clipped.short] using hsmall
  have hb := DiskCovering.N25.Lower.Classification.B14Clipped.sound (B14.ShortEndpoint.Block000.row_checked 0) ha hw hx hy hs
  simpa only [rimTurn,arc,k,DiskCovering.N25.Lower.Classification.B14Clipped.q,DiskCovering.N25.Lower.Classification.B14Clipped.p,Rat.cast_div,Rat.cast_ofNat] using hb

/-- The two edges incident to the same short shell vertex count twice against
the mixed price. The remaining six consume their own distinct original arcs. -/
theorem at_least_nine {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=14) :
    9≤C.centralShell.card := by
  classical
  let D := C.centralBoundary
  by_contra hn
  have hshell : C.centralShell.card=8 := by have := C.central_shell_at_least_eight; omega
  have hs : D.size=8 := D.size_eq_shell_card.trans hshell
  have hactual := distinct_supports C hB D hs
  let o := supporter C D hs
  have hc : (Finset.univ.image o).card=(Finset.univ : Finset (Fin 8)).card := by
    change (supports o).card = _
    simpa only [Finset.card_univ,Fintype.card_fin] using hactual
  have hinj : Function.Injective o := fun _ _ h => (Finset.card_image_iff.mp hc)
    (Finset.mem_univ _) (Finset.mem_univ _) h
  have hinj' : Function.Injective (C.centralSupporter D) := by
    intro i j hij
    have h : o (Fin.cast hs i)=o (Fin.cast hs j) := by
      simpa [o,supporter] using hij
    exact (Fin.cast_inj hs).mp (hinj h)
  have harcs := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.selected_arc_lower C.boundary (C.centralSupporter D) hinj'
    (A:=(768676/10000000:ℝ))) (fun i => by
      have hp := (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical C.boundary) C.normalizedCover (radius_lt_half C) (cover_upper C) i
      exact physical_arc_bound hp)
  change 1-((C.boundary.count:ℝ)-(D.size:ℝ))*(768676/10000000)≤∑ i,arc C D i at harcs
  have countR : (C.boundary.count : ℝ) = 14 := by exact_mod_cast hB
  have sizeR : (D.size : ℝ) = 8 := by exact_mod_cast hs
  rw [countR,sizeR] at harcs
  obtain ⟨z,hz,hshort⟩ := actual_small_shell C hshell
  change z∈C.centralBlock∩DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites C.center at hz
  rw [←D.vertex_image] at hz
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hz
  have hsmall : length (C.center (D.vertex j))≤515289/1000000 := by rw [hj]; exact hshort
  let k := (finRotate D.size).symm j
  have hnext : finRotate D.size k=j := (finRotate D.size).apply_symm_apply j
  have hne : j≠k := by
    intro he
    apply D.consecutive_ne C.normalizedCover j
    exact congrArg D.vertex (by simpa only [←he] using hnext.symm)
  let b : ℝ := 10066211/50000000
  let delta : ℝ := 2003/10000-b
  have edgePrice (i : Fin D.size) :
      rimTurn C D i+(56491/50000)*arc C D i ≤
        b+(if i=j then delta else 0)+(if i=k then delta else 0) := by
    by_cases h1 : i=j
    · subst i
      simp only [ite_true,ite_eq_right hne,add_zero,b,delta]
      linarith only [short_price C D j (Or.inl hsmall)]
    · by_cases h2 : i=k
      · subst i
        simp only [ite_eq_right hne.symm,ite_true,add_zero,b,delta]
        have hc := short_price C D k (Or.inr (by simpa only [hnext] using hsmall))
        linarith only [hc]
      · simp only [ite_eq_right h1,ite_eq_right h2,add_zero]
        have h := (single_prices C D i).2
        dsimp only [b]
        linarith only [h]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => edgePrice i)
  have hw : (∑ i,rimTurn C D i)=1 := C.central_boundary_turn_one D
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,hw] at total
  simp [hs,b,delta] at total
  norm_num at harcs
  linarith only [total,harcs]

end
end DiskCovering.N25.Lower.Classification.B14LowShell
