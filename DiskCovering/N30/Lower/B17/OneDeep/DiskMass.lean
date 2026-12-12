module

public import DiskCovering.N30.Lower.B17.OneDeep.FractionalArcs
public import DiskCovering.N30.Lower.B17.OneDeep.HarmonicWindow

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.DiskMass
open DiskCovering.Geometry.Basic (length sqNorm vsmul vsub)
open DiskCovering.Geometry.Circle.HarmonicCircleMass DiskCovering.Geometry.Circle.CircleDiskCapacity DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

def angle (v : Point) (R : ℝ) : ℝ:=Real.arccos ((length v^2+1-R^2)/(2*length v))

def half (b c : ℝ) (X S : Point) (R : ℝ) : ℝ:=
  let v:=vsub S X
  let f:=primitive b c X
  (f (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase v+angle v R)-f (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase v-angle v R))/2

theorem unit_half {b c : ℝ} {X S : Point} (hs : 0<length (vsub S X)) (cap : length (vsub S X)≤2) :
    half b c X S 1=capMass b c (length S) (length (vsub S X)) (sqNorm X):=by
  have eq : angle (vsub S X) 1=Real.arccos (length (vsub S X)/2):=by
    apply congrArg Real.arccos
    field_simp [hs.ne']; ring
  dsimp only [half]
  rw [eq]
  exact (capMass_eq_halfMass hs (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_rep _ hs) cap).symm

private theorem ray {x R : ℝ} {v : Point} (hs : 0<length v)
    (leg : sqDist (boundaryPoint (x/(2*Real.pi))) v≤R^2) :
    DiskCovering.N30.Lower.B17.OneDeep.FractionalArcs.hit (2*Real.pi) (DiskCovering.Geometry.CentralPatch.DiskRayCone.phase v) (angle v R) x:=by
  let τ:=2*Real.pi
  have pos : 0<τ:=by unfold τ;positivity
  have one : vsmul 1 (boundaryPoint (x/τ))=boundaryPoint (x/τ):=by ext <;> simp [vsmul]
  obtain ⟨j,h⟩:=disk_footprint (q:=1) (by norm_num) hs (one.symm ▸ leg)
  have w : width 1 R (length v)=angle v R/Real.pi:=by simp [width,angle]
  change |x/τ-DiskCovering.Geometry.CentralPatch.DiskRayCone.phase v/τ-(j:ℝ)|≤width 1 R (length v)/2 at h
  rw [w] at h
  refine ⟨j,?_⟩
  change |x-(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase v+(j:ℝ)*τ)|≤angle v R
  have d : x-(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase v+(j:ℝ)*τ)=τ*(x/τ-DiskCovering.Geometry.CentralPatch.DiskRayCone.phase v/τ-(j:ℝ)):=by field_simp [pos.ne']; ring
  rw [d,abs_mul,abs_of_pos pos]
  calc
    _≤τ*(angle v R/Real.pi/2):=mul_le_mul_of_nonneg_left h pos.le
    _=_:=by dsimp [τ];field_simp [Real.pi_ne_zero]

/-- Exact half mass of every original disk on one translated source circle.
Centers and radii can differ, and each disk receives its given real weight. -/
theorem budget {ι : Type*} [Fintype ι] (b c h : ℝ) (X : Point) (S : ι→Point) (R w : ι→ℝ)
    (hc : 0<c) (hh : 0≤h) (rad : sqNorm X≤h^2) (dens : 0≤densityMinimum b c h)
    (nonneg : ∀i,0≤w i) (sep : ∀i,0<w i → 0<length (vsub (S i) X)) {bill : ℝ}
    (paid : ∀a,bill≤∑ i,if sqDist (boundaryPoint a) (vsub (S i) X)≤(R i)^2 then w i else 0) :
    bill*Real.pi≤∑ i,w i*half b c X (S i) (R i):=by
  let f:=primitive b c X
  let v (i : ι):=vsub (S i) X
  let center (i : ι):=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (v i)
  let r (i : ι):=angle (v i) (R i)
  have cont : Continuous f:=continuous_iff_continuousAt.mpr fun x=>(primitive_hasDeriv b c X x).continuousAt
  have cov (x : ℝ) (_ : x∈Set.Icc (0:ℝ) (2*Real.pi)) :
      bill≤∑ i,if DiskCovering.N30.Lower.B17.OneDeep.FractionalArcs.hit (2*Real.pi) (center i) (r i) x then w i else 0:=by
    refine (paid (x/(2*Real.pi))).trans (Finset.sum_le_sum fun i _=>?_)
    by_cases h : sqDist (boundaryPoint (x/(2*Real.pi))) (v i)≤(R i)^2
    · rw [ite_eq_left h]
      by_cases pos : 0<w i
      · rw [ite_eq_left (ray (sep i pos) h)]
      · simp [le_antisymm (le_of_not_gt pos) (nonneg i)]
    · rw [ite_eq_right h]
      split <;> first | exact nonneg i | exact le_rfl
  have all:=DiskCovering.N30.Lower.B17.OneDeep.FractionalArcs.budget f (primitive_monotone hc hh rad dens) cont
    (by positivity : 0<2*Real.pi) (primitive_period b c X) center r w
    (fun i=>⟨(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).1,(DiskCovering.Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩)
    (fun i=>⟨Real.arccos_nonneg _,by dsimp only [r,angle]; linarith only [Real.arccos_le_pi ((length (v i)^2+1-(R i)^2)/(2*length (v i)))]⟩) nonneg cov
  have twice : (∑ i,w i*(f (center i+r i)-f (center i-r i)))=
      2*∑ i,w i*half b c X (S i) (R i):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [half,f,center,r,v]
    ring
  rw [twice] at all
  linarith only [all]

end
end DiskCovering.N30.Lower.B17.OneDeep.DiskMass
