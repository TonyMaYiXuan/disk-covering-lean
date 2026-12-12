module

public import DiskCovering.N30.Lower.B17.OneDeep.Degree
public import DiskCovering.N30.Lower.B17.OneDeep.HarmonicWindow
public import DiskCovering.N30.Lower.Classification.TwoFanAttachments

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Eleven
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover length_vsmul_nonneg)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators Classical
noncomputable section

def E : ℝ := 11274645/27254929
def A : ℝ := upperRadius⁻¹-3
def b : ℝ := -253/100
def c : ℝ := 163/100

theorem u_pos : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]

theorem scaled_length {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (i : Fin D.m) :
    length (scaledSite D i)=length (D.center i)/upperRadius := by
  rw [scaledSite,length_vsmul_nonneg _ _ (inv_nonneg.mpr u_pos.le),div_eq_inv_mul]

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) {z : Fin M.diagram.m}

theorem z_bound (single : deepSites M.diagram.center={z}) : length (scaledSite M.diagram z)≤E := by
  rw [scaled_length]
  apply (div_le_iff₀ u_pos).mpr
  have ecc:=Classification.ProtectedCore.eccentricity M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius) single
  exact ecc.trans_eq (by norm_num [E,upperRadius,upperRadiusQ])

theorem shell_lower (i : Fin P.size) : A≤length (scaledSite M.diagram (P.vertex i)) := by
  have hs:=shell_far M.diagram.covering (Finset.mem_inter.mp (P.vertex_mem i)).2
  rw [scaled_length]
  apply (le_div_iff₀ u_pos).mpr
  have cancel : A*upperRadius=1-3*upperRadius := by
    dsimp [A];field_simp [u_pos.ne']
  rw [cancel]
  linarith only [hs,M.diagram.rho_lt.trans radius_lt_upperRadius]

def near {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {Q : Finset (Fin D.m)}
    (P : Data D.center Q) (z : Fin D.m) := Finset.univ.filter (fun i : Fin P.size=>P.vertex i∈neighbors D.center z)

/-- A pendant site outside the original block cannot subscribe to the unique deep star. -/
theorem image_near (single : deepSites M.diagram.center={z}) :
    (near M.diagram P z).image P.vertex=neighbors M.diagram.center z := by
  let D:=M.diagram
  have rootdeep : M.root.val∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨M.root.property,M.deep⟩
  have eq : M.root.val=z:=by dsimp only [D] at rootdeep; simpa only [single,Finset.mem_singleton] using rootdeep
  have zdeep : z∈deepSites D.center:=by rw [single];simp
  have contains : deepSites D.center⊆originalBlock M.root:=by
    rw [single,Finset.singleton_subset_iff,←eq]
    exact origin_mem M.root
  have closed:=Classification.TwoFanAttachments.root_closed D M.root contains
  ext v
  constructor
  · rintro hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp hi).2
  · intro hv
    have adj:=mem_neighbors.mp hv
    have vin:=closed.neighbors z zdeep v adj
    have shell : v∈shellSites D.center:=by
      by_contra h
      have vd : v∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨originalBlock_subset M.root vin,h⟩
      rw [single,Finset.mem_singleton] at vd
      exact adj.1 vd.symm
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp (P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨vin,shell⟩ :
      v∈Finset.univ.image P.vertex)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hv⟩,eq⟩

theorem star_count (single : deepSites M.diagram.center={z}) :
    5≤(near M.diagram P z).card ∧ (near M.diagram P z).card=(neighbors M.diagram.center z).card := by
  have card:=congrArg Finset.card (image_near M P single)
  rw [Finset.card_image_of_injective _ P.vertex.injective] at card
  exact ⟨card.symm ▸ five_le M single,card⟩

/-- The two endpoint values are at the minimum and the maximum feasible squared eccentricity. -/
def endCap (t s : ℝ) : ℝ := max (capMass b c t s ((t-s)^2)) (capMass b c t s (E^2))

theorem star_envelope (single : deepSites M.diagram.center={z}) :
    Real.pi≤∑ i∈near M.diagram P z,endCap (length (scaledSite M.diagram (P.vertex i)))
      (length (vsub (scaledSite M.diagram (P.vertex i)) (scaledSite M.diagram z))) := by
  let D:=M.diagram
  let Z:=scaledSite D z
  have zdeep : z∈deepSites D.center:=by rw [single];simp
  have sqz : sqNorm Z≤E^2 := by
    simpa only [length_sq] using pow_le_pow_left₀ (length_nonneg Z) (z_bound M single) 2
  have density : 0≤densityMinimum b c E:=by norm_num [densityMinimum,minimumPoint,b,c,E]
  have pay:=harmonic_mass D z (Finset.mem_sdiff.mp zdeep).1 b c E (by norm_num [c]) (by norm_num [E]) sqz density
  rw [←image_near M P single,Finset.sum_image (fun _ _ _ _ eq=>P.vertex.injective eq)] at pay
  apply pay.trans (Finset.sum_le_sum (fun i hi=>?_))
  let S:=scaledSite D (P.vertex i)
  let t:=length S
  let s:=length (vsub S Z)
  have valid:=neighbor_range D z (P.vertex i) (Finset.mem_filter.mp hi).2
  have lit:=length_vsub_triangle S Z (0,0)
  rw [length_vsub_zero,length_vsub_zero] at lit
  have rit:=length_vsub_triangle S (0,0) Z
  rw [length_vsub_zero,length_vsub_swap (0,0) Z,length_vsub_zero] at rit
  have lower : (t-s)^2≤sqNorm Z := by
    rw [←length_sq]
    have left : -(length Z)≤t-s:=by linarith only [rit]
    have right : t-s≤length Z:=by linarith only [lit]
    nlinarith only [mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr left)]
  exact DiskCovering.Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (by norm_num [c]) valid.1
    ⟨lower,sqz⟩ (le_max_left _ _) (le_max_right _ _)

end
end DiskCovering.N30.Lower.B17.OneDeep.Eleven
