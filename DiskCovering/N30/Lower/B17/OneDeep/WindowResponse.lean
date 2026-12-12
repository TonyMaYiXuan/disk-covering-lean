module

public import DiskCovering.N30.Lower.B17.OneDeep.GroupMass

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.DiskMass
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (dot length length_sq length_vsub_swap length_vsub_triangle sqNorm vsmul vsub)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
open scoped BigOperators Classical
noncomputable section

def cosine (r s : ℝ):ℝ:=(s^2+1-r^2)/(2*s)

def response (b c r t s y : ℝ):ℝ:=
  let k:=cosine r s
  let w:=(t^2-s^2-y)/(2*s)
  Real.arccos k+Real.sqrt (1-k^2)*(b*w+c*k*(2*w^2-y))

/-- Closed radial expression for a window of arbitrary radius. The arccos
and square root give zero sine also on a tangent, empty, or full cap. -/
theorem half_eq_response (b c r : ℝ) (X S : Point) (hs : 0<length (vsub S X)) :
    half b c X S r=response b c r (length S) (length (vsub S X)) (sqNorm X):=by
  let v:=vsub S X
  let s:=length v
  let t:=length S
  let y:=sqNorm X
  let φ:=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase v
  let k:=cosine r s
  let w:=(t^2-s^2-y)/(2*s)
  have rep : v=polarPoint s φ:=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ hs
  have dot_eq : dot X v=s*dot X (unitPoint φ):=by rw [rep];dsimp [unitPoint,polarPoint,dot];ring
  have identity : t^2-s^2-y=2*dot X v:=by
    dsimp [t,s,y,v]
    rw [length_sq,length_sq]
    dsimp [sqNorm,dot,vsub]
    ring
  have projection : dot X (unitPoint φ)=w:=by dsimp only [w];rw [identity,dot_eq];field_simp [(show 0<s from hs).ne']
  change (primitive b c X (φ+Real.arccos k)-primitive b c X (φ-Real.arccos k))/2=
    Real.arccos k+Real.sqrt (1-k^2)*(b*w+c*k*(2*w^2-y))
  rw [halfMass_formula,projection,Real.sin_two_mul,Real.sin_arccos]
  by_cases lo : -1≤k
  · by_cases hi : k≤1
    · rw [Real.cos_arccos lo hi]
      dsimp only [y]
      ring
    · have sq : 1-k^2≤0:=by nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hi)) (show 0≤k+1 by linarith)]
      simp only [Real.sqrt_eq_zero_of_nonpos sq,mul_zero,zero_mul,add_zero]
  · have sq : 1-k^2≤0:=by nlinarith only [mul_nonneg (show 0≤-k-1 by linarith) (show 0≤1-k by linarith)]
    simp only [Real.sqrt_eq_zero_of_nonpos sq,mul_zero,zero_mul,add_zero]

theorem response_le_endpoints (b c r t s l h y : ℝ) (hs : 0<s) (hc : 0≤c)
    (mode : 0≤cosine r s) (bounds : y∈Set.Icc l h) :
    response b c r t s y≤max (response b c r t s l) (response b c r t s h):=by
  let k:=cosine r s
  let v:=Real.sqrt (1-k^2)
  let A:=v*c*k/(2*s^2)
  let B:=v*(-b/(2*s)-c*k*((t^2-s^2)/s^2+1))
  let C:=response b c r t s 0
  have form (z : ℝ) : response b c r t s z=A*z^2+B*z+C:=by
    unfold A B C v k response
    dsimp only
    field_simp [hs.ne']; ring
  have nn : 0≤A:=div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc) mode) (by positivity)
  rw [form y]
  apply DiskCovering.Geometry.Circle.HarmonicCapEnvelope.quadratic_le_of_endpoints nn bounds
  · rw [←form l];exact le_max_left _ _
  · rw [←form h];exact le_max_right _ _

theorem eccentricity_range (X S : Point) {h : ℝ} (bound : sqNorm X≤h^2) :
    sqNorm X∈Set.Icc ((length S-length (vsub S X))^2) (h^2):=by
  have left:=length_vsub_triangle S X (0,0)
  have right:=length_vsub_triangle S (0,0) X
  rw [length_vsub_zero,length_vsub_zero] at left
  rw [length_vsub_zero,length_vsub_swap (0,0) X,length_vsub_zero] at right
  have ab : |length S-length (vsub S X)|≤length X:=abs_le.mpr ⟨by linarith only [right],by linarith only [left]⟩
  exact ⟨by simpa only [sq_abs,length_sq X] using pow_le_pow_left₀ (abs_nonneg _) ab 2,bound⟩

def envelope (b c r t s h : ℝ):ℝ:=
  max (response b c r t s ((t-s)^2)) (response b c r t s (h^2))

variable {ρ : ℝ} (M : StrictModel ρ) {z : Fin M.diagram.m}

/-- All physical owner windows have nonnegative cosine: even the nearest
point in the allowed eccentricity range stays farther than sqrt eight. -/
theorem owner_envelope (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B) (b c h : ℝ)
    (hc : 0≤c) (bound : sqNorm (scaledSite M.diagram z)≤h^2) :
    let X:=scaledSite M.diagram z
    let S:=scaledSite M.diagram (M.diagram.boundary.owner o)
    half b c X S 3≤envelope b c 3 (length S) (length (vsub S X)) h:=by
  let D:=M.diagram
  let X:=scaledSite D z
  let S:=scaledSite D (D.boundary.owner o)
  let s:=length (vsub S X)
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have ecc:=Classification.ProtectedCore.eccentricity D (D.rho_lt.trans radius_lt_upperRadius) single
  have zle : length X≤0.42:=by
    change length (vsmul upperRadius⁻¹ (D.center z))≤0.42
    rw [length_vsmul_nonneg _ _ (inv_nonneg.mpr u.le)]
    norm_num [upperRadius,upperRadiusQ] at ecc ⊢
    linarith only [ecc]
  have tri:=length_vsub_triangle S X (0,0)
  rw [length_vsub_zero,length_vsub_zero] at tri
  have wall:=DiskCovering.N30.Lower.B17.OneDeep.SupportCount.owner_lower M o
  have far : 3≤s:=by linarith only [tri,wall,zle]
  have pos : 0<s:=by linarith only [far]
  have k : 0≤cosine 3 s:=by
    unfold cosine
    exact div_nonneg (by nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) far 2]) (by positivity)
  change half b c X S 3≤envelope b c 3 (length S) s h
  rw [half_eq_response b c 3 X S pos]
  exact response_le_endpoints _ _ _ _ _ _ _ _ pos hc k (eccentricity_range X S bound)

/-- A radial upper tariff for the entire grouped source budget.  The two
possible eccentricity values enter only as endpoints of a convex quadratic. -/
theorem radial_mixed_mass (P : Data M.diagram.center (originalBlock M.root))
    (full : originalBlock M.root=M.diagram.interiorSites) (single : deepSites M.diagram.center={z})
    (q : Fin M.diagram.B→ℝ) (bounds : ∀o,q o∈Set.Icc (0:ℝ) 1)
    (b c h : ℝ) (hc : 0<c) (hh : 0≤h) (rad : sqNorm (scaledSite M.diagram z)≤h^2)
    (dens : 0≤densityMinimum b c h) :
    let D:=M.diagram
    let X:=scaledSite D z
    2*Real.pi≤∑ o,(q o*(∑ i,if P.vertex i∈DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center z then
      (DiskCovering.N30.Lower.B17.OneDeep.GroupWindow.legs D P o i:ℝ)*capMass b c (length (scaledSite D (P.vertex i)))
        (length (vsub (scaledSite D (P.vertex i)) X)) (sqNorm X) else 0)+
      (1-q o)*(DiskCovering.N30.Lower.B17.OneDeep.GroupWindow.peak D P z o:ℝ)*envelope b c 3 (length (scaledSite D (D.boundary.owner o)))
        (length (vsub (scaledSite D (D.boundary.owner o)) X)) h):=by
  refine (DiskCovering.N30.Lower.B17.OneDeep.GroupWindow.mixed_mass M P full single q bounds b c h hc hh rad dens).trans (Finset.sum_le_sum fun o _=>?_)
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (owner_envelope M single o b c h hc.le rad)
    (mul_nonneg (sub_nonneg.mpr (bounds o).2) (Nat.cast_nonneg _)))

end
end DiskCovering.N30.Lower.B17.OneDeep.DiskMass
