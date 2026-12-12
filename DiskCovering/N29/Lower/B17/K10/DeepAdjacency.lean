module

public import DiskCovering.N29.Lower.B17.K10.Product

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos normalized_edges positiveOwners)
open Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vadd vsmul vsub)
open K11.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

private theorem far_strict (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    {x y : Fin n} (full : Q=Finset.univ \ positiveOwners d)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) {i : Fin n} (ix : i≠x) (iy : i≠y) :
    (shellR:ℝ)<length (scaled d i) := by
  have hr := cover_radius_pos M.covering
  have scale := (lt_div_iff₀ hr).mp (scaled_target hr cap)
  have low : 1-3*r≤length (d i) := by
    by_cases owner : i∈positiveOwners d
    · linarith only [DiskCovering.N29.Lower.Classification.NineDisk.far hr.le i (W.positive_touch owner),hr]
    apply shell_lower D M.covering W
    have iq : i∈Q := full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,owner⟩
    by_contra absent
    have tag : i∈({x,y}:Finset (Fin n)) := deep ▸ Finset.mem_sdiff.mpr ⟨iq,absent⟩
    simp [ix,iy] at tag
  have qp : 0<(B18.Classification.Eighteen.Chord.q:ℝ) := by norm_num [B18.Classification.Eighteen.Chord.q]
  have v := mul_le_mul_of_nonneg_left low qp.le
  rw [radial]
  norm_num [shellR,B18.Classification.Eighteen.Chord.q] at scale v ⊢
  linarith only [scale,v]

/-- The midpoint of the two corresponding *approximating* sites witnesses
an actual edge of the stabilized labels. This also handles coincident
Voronoi vertices of other faces in the original configuration. -/
private theorem small_adjacent (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    {x y : Fin n} (ne : x≠y) (full : Q=Finset.univ \ positiveOwners d)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (cx : length (scaled d x)≤(eccentricity:ℝ)) (cy : length (scaled d y)≤(eccentricity:ℝ)) :
    y∈neighbors D.labels.1 x := by
  obtain ⟨ε,ep,es,e,C,H,hρ,faces,_⟩ := D.incidences.recurs (1/100) (by norm_num)
  have near (i : Fin n) (h : length (scaled d i)≤(eccentricity:ℝ)) : length (e i)≤1/8 := by
    have tr := length_vsub_triangle (e i) (d i) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (e i) _] at tr
    rw [radial] at h
    norm_num [eccentricity,B18.Classification.Eighteen.Chord.q] at h
    linarith only [h,tr,H.moved i,es]
  have far' (i : Fin n) (ix : i≠x) (iy : i≠y) : 1/4<length (e i) := by
    have orig := far_strict M W cap full deep ix iy
    have tr := length_vsub_triangle (d i) (e i) (0,0)
    rw [radial] at orig;rw [length_vsub_zero,length_vsub_zero] at tr
    norm_num [shellR,B18.Classification.Eighteen.Chord.q] at orig
    linarith only [orig,tr,H.moved i,es]
  let m : Point := (((e x).1+(e y).1)/2,((e x).2+(e y).2)/2)
  have same : sqDist m (e x)=sqDist m (e y) := by dsimp [m,sqDist];ring
  have eq : sqNorm m+sqDist m (e x)=(sqNorm (e x)+sqNorm (e y))/2 := by dsimp [m,sqNorm,sqDist];ring
  have rad (i : Fin n) (small : length (scaled d i)≤(eccentricity:ℝ)) : sqNorm (e i)≤(1/8:ℝ)^2 := by
    simpa only [length_sq] using pow_le_pow_left₀ (length_nonneg _) (near i small) 2
  have m0 : 0≤sqNorm m := length_sq m ▸ sq_nonneg (length m)
  have m1 : 0≤sqDist m (e x) := by change 0≤sqNorm (vsub m (e x)); rw [←length_sq]; positivity
  have inner : length m≤1/8 := (sq_le_sq₀ (length_nonneg _) (by norm_num : (0:ℝ)≤1/8)).mp (by rw [length_sq];linarith only [rad x cx,rad y cy,m1,eq])
  have side : length (vsub m (e x))≤1/8 := (sq_le_sq₀ (length_nonneg _) (by norm_num : (0:ℝ)≤1/8)).mp (by rw [length_sq];change sqDist m (e x)≤_;linarith only [rad x cx,rad y cy,m0,eq])
  have ge (i : Fin n) : sqDist m (e x)≤sqDist m (e i) := by
    by_cases ix : i=x
    · simp [ix]
    by_cases iy : i=y
    · simp [iy,same]
    have tr := length_vsub_triangle (e i) m (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (e i) m] at tr
    have large : length (vsub m (e x))≤length (vsub m (e i)) := by linarith only [tr,far' i ix iy,inner,side]
    simpa only [sqDist,sqNorm,vsub,length_sq] using pow_le_pow_left₀ (length_nonneg _) large 2
  have disk : inUnitDisk m := (unitDisk_iff _).mpr (by have h := pow_le_pow_left₀ (length_nonneg _) inner 2;rw [length_sq] at h;linarith only [h])
  apply mem_neighbors.mpr
  rw [←faces,normalized_edges C H.normalized hρ]
  exact (pair_mem_voronoiEdges_iff e x y).mpr ⟨ne,m,⟨disk,ge⟩,disk,fun i => same ▸ ge i⟩

/-- The unit circle centered at either original deep point meets the
central observation disk in its direction towards the origin. The
opposite original deep point is its only possible graph neighbour there. -/
private theorem middle_adjacent (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    {x y : Fin n} (full : Q=Finset.univ \ positiveOwners d) (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (lo : (eccentricity:ℝ)<length (scaled d y)) (hi : length (scaled d y)≤(shellR:ℝ)) : y∈neighbors D.labels.1 x := by
  let Y := scaled d y
  have pos : 0<length Y := (by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q] : (0:ℝ)<(eccentricity:ℝ)).trans lo
  let u := vsmul (-(length Y)⁻¹) Y
  have unit : sqNorm u=1 := by dsimp only [u]; rw [sqNorm_scale,←length_sq];field_simp [pos.ne']
  have mid : length (vadd Y u)≤(testR:ℝ) := by
    have eq : vadd Y u=vsmul (1-(length Y)⁻¹) Y := by ext <;> dsimp [vadd,u,vsmul] <;> ring
    rw [eq,length,sqNorm_scale,←length_sq Y,←mul_pow,Real.sqrt_sq_eq_abs]
    have cancel : (1-(length Y)⁻¹)*length Y=length Y-1 := by field_simp [pos.ne']
    rw [cancel,abs_le]
    change (eccentricity:ℝ)<length Y at lo;change length Y≤(shellR:ℝ) at hi
    norm_num [eccentricity,shellR,testR,B18.Classification.Eighteen.Chord.q] at lo hi ⊢;constructor <;> linarith only [lo,hi]
  have yQ : y∈Q := (Finset.mem_sdiff.mp (deep.symm ▸ (by simp : y∈({x,y}:Finset (Fin n))))).1
  have yn := (Finset.mem_sdiff.mp (full ▸ yQ)).2
  obtain ⟨i,near,dist⟩ := neighbors_cover D M.covering cap yn unit
  have eq : i=x := by
    by_contra ix
    have iy : i≠y := fun h => not_self _ y (h ▸ near)
    have high := far_strict M W cap full deep ix iy
    have tr := length_vsub_triangle (scaled d i) (vadd Y u) (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (scaled d i) _] at tr
    norm_num [shellR,testR,B18.Classification.Eighteen.Chord.q] at high mid
    change length (vsub (vadd Y u) (scaled d i))≤1 at dist
    linarith only [high,mid,tr,dist]
  exact neighbor_symm (eq ▸ near)

theorem nonedge_radii (M : CappedMinimum 29 n r d) (W : CountWindow d r) (cap : r≤(Root.cap:ℝ))
    {x y : Fin n} (ne : x≠y) (full : Q=Finset.univ \ positiveOwners d)
    (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y}) (p : Pair d D.labels.1 x y)
    (no : y∉neighbors D.labels.1 x) : length (scaled d x)≤(eccentricity:ℝ) ∧ (shellR:ℝ)<length (scaled d y) := by
  have xc : length (scaled d x)≤(eccentricity:ℝ) := not_lt.mp (fun h => no (p.2.2.2 h).1)
  refine ⟨xc,?_⟩
  by_contra! bound
  by_cases high : (eccentricity:ℝ)<length (scaled d y)
  · exact no (middle_adjacent M W cap full deep high bound)
  · exact no (small_adjacent M W cap ne full deep xc (le_of_not_gt high))

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
