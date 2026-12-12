module

public import DiskCovering.N26.Lower.B16.Ring.AttachmentDomain
public import DiskCovering.N26.Lower.Residual.StarCircleCheck

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain
open DiskCovering.N26.Lower.Exact (workingUpper_pos workingUpper noStrictCover_of_le_count)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle restrictCenters sqNorm sqNorm_scale unitDisk_iff vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le unitBoundaryCells)
open Classification.ActualCentral DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.N26.Lower.Residual.Star
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)

/-- The original root block itself covers the entire closed test disk of
physical radius 1−2U, including when there is an exterior attachment. -/
theorem block_disk (cap : R≤workingUpper) {x : Point} (hx : sqNorm x≤(1-2*workingUpper)^2) :
    ∃ i∈originalBlock A.root, sqDist x (D.center i)≤D.rho^2 := by
  let : NeZero D.m := ⟨D.positive.ne'⟩
  let C := cutData A.root A.rootCell (deep_bypass D.normalizedCover)
  have hr := D.rho_lt.trans_le cap
  have hit := centralDisk_subset_region C D.covering (L:=1-2*workingUpper)
    (by norm_num [workingUpper]) (by norm_num [workingUpper]) (by linarith)
    (fun i hi => by have far := shell_far D.covering hi; norm_num [workingUpper] at hr; linarith) hx
  rcases hit with ⟨i,hi,hcell⟩|⟨_,i,hi,hx'⟩
  · exact ⟨i,hi,cell_distance_le D.covering hcell⟩
  · exact ⟨i,(Finset.mem_inter.mp hi).1,hx'⟩

/-- Removing any disk from a nine-site original block violates the eight-disk
bound on the scaled central disk. Hence all nine centers lie inside 1−U. -/
theorem nine_site_radius (cap : R≤workingUpper) (nine : (originalBlock A.root).card=9)
    (i : Fin D.m) (hi : i∈originalBlock A.root) : length (D.center i)<1-workingUpper := by
  by_contra! far
  let L := 1-2*workingUpper
  let Q := (originalBlock A.root).erase i
  have hL : 0<L := by norm_num [L,workingUpper]
  have hρ := D.rho_lt.trans_le cap
  have hQ : Q.card≤8 := by
    dsimp only [Q]
    rw [Finset.card_erase_of_mem hi,nine]
  have cov : covers Q.card (fun j => vsmul (1/L) (restrictCenters D.center Q j)) (D.rho/L) := by
    refine ⟨div_nonneg D.radius_nonneg hL.le,?_⟩
    intro p hp
    let x := vsmul L p
    have hx : sqNorm x≤L^2 := by
      rw [show sqNorm x=L^2*sqNorm p from sqNorm_scale L p]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ((unitDisk_iff p).mp hp) (sq_nonneg L)
    obtain ⟨j,hj,rod⟩ := block_disk D A cap hx
    have nj : j≠i := by
      intro same
      rw [same] at rod
      have a := length_le_of_sq_le hL.le hx
      have b := length_le_radius_of_sqDist_le D.radius_nonneg rod
      have t := length_vsub_triangle (D.center i) x (0,0)
      rw [length_vsub_zero,length_vsub_zero,length_vsub_swap (D.center i) x] at t
      dsimp [L] at a
      linarith only [a,b,t,far,hρ]
    have incl : j∈Q := Finset.mem_erase.mpr ⟨nj,hj⟩
    let k := Q.equivFin ⟨j,incl⟩
    refine ⟨k,?_⟩
    have label : restrictCenters D.center Q k=D.center j := by simp [restrictCenters,k]
    change sqDist p (vsmul (1/L) (restrictCenters D.center Q k))≤(D.rho/L)^2
    rw [label]
    have sc : sqDist p (vsmul (1/L) (D.center j))=sqDist x (D.center j)/L^2 := by
      dsimp [x,sqDist,vsmul]; field_simp [hL.ne']
    rw [sc,div_pow]
    exact div_le_div_of_nonneg_right rod (sq_nonneg L)
  have ratio : D.rho/L<4/9 := (div_lt_iff₀ hL).mpr (by norm_num [L,workingUpper] at hρ ⊢; linarith)
  exact noStrictCover_of_le_count hQ DiskCovering.N26.Lower.Minimality.noStrictCover_eight_four_ninths _ _ cov ratio

private theorem aperture_nonneg {r t : ℝ} : 0≤testAperture r t := by
  unfold testAperture
  split
  · exact le_refl _
  · exact Real.arccos_nonneg _

/-- A disk centered at any radial distance can subtend at most this half-angle
on a test circle of radius r in units of the working upper bound. -/
theorem aperture_max {r t : ℝ} (hr : 1<r) (ht : 0≤t) :
    testAperture r t≤Real.arcsin (1/r) := by
  have rp : 0<r := by linarith
  have inv : 0≤1/r := one_div_nonneg.mpr rp.le
  by_cases zero : t=0
  · simp only [testAperture,ite_eq_left zero]
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin inv
  have small : 1/r≤1 := (div_le_iff₀ rp).mpr (by linarith)
  have rr : 0≤1-(1/r)^2 := by nlinarith only [sq_nonneg (1-1/r),mul_self_le_mul_self inv small]
  let s := Real.sqrt (1-(1/r)^2)
  have ss : (r*s)^2=r^2-1 := by
    rw [mul_pow,show s^2=1-(1/r)^2 from Real.sq_sqrt rr]
    field_simp [rp.ne']
  rw [testAperture,ite_eq_right zero,Real.arcsin_eq_arccos inv]
  apply Real.antitone_arccos
  apply (le_div_iff₀ (mul_pos (mul_pos (by norm_num) rp) (lt_of_le_of_ne ht (Ne.symm zero)))).mpr
  change s*(2*r*t)≤r^2+t^2-1
  nlinarith only [sq_nonneg (t-r*s),ss]

/-- All original test circles are charged against the same block and owners.
An exterior site incurs its maximal aperture only outside the central disk. -/
theorem attached_circle {u : Fin D.m} (extra : interiorSites D.center\originalBlock A.root={u})
    (cap : R≤workingUpper) {r : ℝ} (hr : 1<r) (inside : workingUpper*r≤1) :
    let cost := fun i => testAperture r (length (scaledSite D.center i))
    Real.pi≤(∑ i∈originalBlock A.root,cost i)+(∑ i∈unitBoundaryCells D.center,cost i)+
      (if 1/workingUpper-2<r then Real.arcsin (1/r) else 0) := by
  let f := fun i => testAperture r (length (scaledSite D.center i))
  by_cases outer : 1/workingUpper-2<r
  · simp only [ite_eq_left outer]
    have whole := test_circle D cap hr inside
    have partition := Finset.sum_sdiff (f:=f) (Finset.subset_univ (unitBoundaryCells D.center))
    have original := Finset.sum_sdiff (f:=f) (originalBlock_subset A.root)
    have diff : (Finset.univ : Finset (Fin D.m))\unitBoundaryCells D.center=interiorSites D.center := by
      ext i
      simp [interiorSites]
    rw [diff] at partition
    rw [extra,Finset.sum_singleton] at original
    have fee := aperture_max hr (length_nonneg (scaledSite D.center u))
    change Real.pi≤∑ i,f i at whole
    change f u≤_ at fee
    change Real.pi≤(∑ i∈originalBlock A.root,f i)+(∑ i∈unitBoundaryCells D.center,f i)+_
    linarith only [whole,partition,original,fee]
  · simp only [ite_eq_right outer,add_zero]
    have capR := mul_le_mul_of_nonneg_left (le_of_not_gt outer) workingUpper_pos.le
    have up : workingUpper*r≤1-2*workingUpper := by
      rw [mul_sub,mul_one_div_cancel workingUpper_pos.ne'] at capR
      linarith only [capR]
    have block := covered_test_circle D cap hr (originalBlock A.root) (fun θ => by
      apply block_disk D A cap
      rw [sqNorm_polarPoint]
      exact pow_le_pow_left₀ (mul_nonneg workingUpper_pos.le (by linarith)) up 2)
    have rest : 0≤∑ i∈unitBoundaryCells D.center,f i := Finset.sum_nonneg (fun _ _ => aperture_nonneg)
    exact le_trans block (le_add_of_nonneg_right rest)

def shellMass (b c : ℝ) (j : Fin A.rim.size) : ℝ :=
  let p := A.rim.vertex j
  let z := A.root.val
  if p∈neighbors D.center z then capMass b c (length (scaledSite D.center p))
    (length (vsub (scaledSite D.center p) (scaledSite D.center z))) (sqNorm (scaledSite D.center z))
  else 0

/-- Genuine neighbors of the unique deep center all belong to the rim of its
original block, even in the presence of the single exterior attachment.
Consequently one and the same harmonic density bounds their entire star. -/
theorem attached_star (cap : R≤workingUpper) (single : deepSites D.center={A.root.val})
    {b c h : ℝ} (hc : 0<c) (hh : 0≤h) (hx : length (scaledSite D.center A.root.val)≤h)
    (pad : 0≤1-c*h^2-b^2/(8*c)) :
    Real.pi≤∑ j : Fin A.rim.size,shellMass D A b c j := by
  let z := A.root.val
  let S := Finset.univ.image A.rim.vertex
  let F := fun i => if i∈neighbors D.center z then capMass b c (length (scaledSite D.center i))
    (length (vsub (scaledSite D.center i) (scaledSite D.center z))) (sqNorm (scaledSite D.center z)) else 0
  have onRim : neighbors D.center z⊆S := by
    intro i hi
    have adj := mem_neighbors.mp hi
    have inside := block_deep_neighbors A.root (deep_bypass D.normalizedCover) (origin_mem A.root) A.rootDeep adj
    have shell : i∈shellSites D.center := by
      by_contra off
      have deep : i∈deepSites D.center := Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root inside,off⟩
      rw [single,Finset.mem_singleton] at deep
      exact adj.1 deep.symm
    change i∈Finset.univ.image A.rim.vertex
    rw [A.rim.vertex_image]
    exact Finset.mem_inter.mpr ⟨inside,shell⟩
  have dsq : sqNorm (scaledSite D.center z)≤h^2 := by
    rw [←length_sq]
    exact pow_le_pow_left₀ (length_nonneg _) hx 2
  let m := minimumPoint b c h
  have alg : 2*c*(m+b/(4*c))^2=2*c*m^2+b*m+b^2/(8*c) := by
    field_simp [hc.ne']; ring
  have dpos : 0≤densityMinimum b c h := by
    change 0≤1-c*h^2+b*m+2*c*m^2
    linarith only [pad,alg,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hc.le) (sq_nonneg (m+b/(4*c)))]
  have original := neighbor_mass D cap (mem_interiorSites.mp A.root.property) hc hh dsq dpos
  have eq : (∑ i∈neighbors D.center z,F i)=
      ∑ i∈neighbors D.center z,capMass b c (length (scaledSite D.center i))
        (length (vsub (scaledSite D.center i) (scaledSite D.center z))) (sqNorm (scaledSite D.center z)) :=
    Finset.sum_congr rfl (fun i hi => ite_eq_left hi)
  have trim : (∑ i∈neighbors D.center z,F i)=∑ i∈S,F i :=
    Finset.sum_subset onRim (fun i _ off => ite_eq_right off)
  change Real.pi≤∑ j : Fin A.rim.size,F (A.rim.vertex j)
  rw [←Finset.sum_image A.rim.vertex.injective.injOn,←trim,eq]
  exact original

def paidCircles : Prop :=
  (deepSites D.center={A.root.val} → ∀ b c h : ℝ, 0<c → 0≤h →
    length (scaledSite D.center A.root.val)≤h → 0≤1-c*h^2-b^2/(8*c) →
    Real.pi≤∑ j : Fin A.rim.size,shellMass D A b c j) ∧
  ((originalBlock A.root).card=9 → ∀i∈originalBlock A.root, length (D.center i)<1-workingUpper) ∧
  (∀ u : Fin D.m, interiorSites D.center\originalBlock A.root={u} →
    ∀ r : ℝ, 1<r → workingUpper*r≤1 →
      let f := fun i => testAperture r (length (scaledSite D.center i))
      Real.pi≤(∑ i∈originalBlock A.root,f i)+(∑ i∈unitBoundaryCells D.center,f i)+
        (if 1/workingUpper-2<r then Real.arcsin (1/r) else 0))

theorem actual_paid_circles (cap : R≤workingUpper) : paidCircles D A :=
  ⟨fun single _ _ _ hc hh hx pad => attached_star D A cap single hc hh hx pad,
    fun nine i hi => nine_site_radius D A cap nine i hi,
    fun _ extra _ hr inside => attached_circle D A extra cap hr inside⟩

end
end DiskCovering.N26.Lower.B16.Ring.Residual.B16Ring.AttachmentDomain
