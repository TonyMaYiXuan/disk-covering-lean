module

public import DiskCovering.N28.Lower.Minimality.OwnerChords16

@[expose] public section

/-! The two actual short-side turns and the signed charge for the same
original cut chord in the 27-site sixteen-owner layer. -/
namespace DiskCovering.N28.Lower.Minimality.EarCut16
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqDist_eq vsmul)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.OwnerJensen DiskCovering.N28.Lower.Minimality.OwnerEdgeTax Geometry.Wheel.PolarChordDistance
open scoped Classical

noncomputable section

variable {d : Fin 27 → Point} (C : BoundaryCycle d)

def turn (i : Fin C.count) : ℝ := delta C i + delta C (C.next i)
def chordCost (i : Fin C.count) : ℝ :=
  cross (scaled upperRadius (d (C.owner i)))
    (scaled upperRadius (d (C.owner (C.next (C.next i))))) / 2
def chordSquare (i : Fin C.count) : ℝ :=
  sqDist (scaled upperRadius (d (C.owner i))) (scaled upperRadius (d (C.owner (C.next (C.next i)))))

private theorem increment_le (hn : NormalizedCover d upperRadius) (j : Fin C.count) :
    delta C j ≤ Real.pi/3 := by
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have h := (edge_domain C hn hu hh j).2
  change edgeTurn C j≤Real.arcsin upperRadius/Real.pi at h
  have ht := Real.arcsin_le_arcsin hh.le
  rw [←Real.sin_pi_div_six,Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at ht
  have hi := (le_div_iff₀ Real.pi_pos).mp h
  dsimp [delta]
  linarith only [ht,hi]

private theorem trig {x : ℝ} (h0 : 0≤x) (h1 : x≤3/5) :
    x+87/100*x^2 ≤ Real.sin x+2*(1-Real.cos x) := by
  have h3 : x^3≤(3/5)*x^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg x)]
  have h3' : x^3≤(9/25)*x := by
    have h2 := pow_le_pow_left₀ h0 h1 2
    nlinarith only [mul_le_mul_of_nonneg_right h2 h0]
  have s := Real.sin_ge_sub_cube h0
  have half := Real.sin_ge_sub_cube (show 0≤x/2 by linarith only [h0])
  have sh : (197/400)*x≤Real.sin (x/2) := by nlinarith only [h3',half]
  have sq := pow_le_pow_left₀ (show 0≤(197/400)*x by positivity) sh 2
  have c := Real.cos_two_mul (x/2)
  rw [show 2*(x/2)=x by ring] at c
  nlinarith only [s,h3,c,sq,Real.sin_sq_add_cos_sq (x/2),sq_nonneg x]

theorem cap_lower (hn : NormalizedCover d upperRadius) (i : Fin C.count)
    (hchord : chordSquare C i ≤ 4) :
    turn C i ∈ Set.Icc 0 (3/5) ∧
    (343/100)^2/2*(turn C i+87/100*(turn C i)^2) ≤ chordCost C i+chordSquare C i/2 := by
  let p (j : Fin C.count) := d (C.owner j)
  let ρ (j : Fin C.count) := upperRadius⁻¹ * length (p j)
  let x := turn C i
  let j := C.next i
  let k := C.next j
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have up (a : Fin C.count) : 0<delta C a :=
    mul_pos (by positivity) (Classification.OwnerPositive.turn_pos C hn hh a)
  have lower (a : Fin C.count) : 343/100≤ρ a := by
    have h := Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary a)
    have lt := mul_le_mul_of_nonneg_left h (inv_pos.mpr hu).le
    change upperRadius⁻¹*(1-upperRadius)≤ρ a at lt
    apply le_trans _ lt
    norm_num [upperRadius,upperRadiusQ]
  have len (a : Fin C.count) : 0<length (p a) := (owner_bounds C hn hu hh a).1
  have val (a : Fin C.count) : Geometry.Basic.SignedAngle.value (p a) (p (C.next a))=delta C a := by
    dsimp [delta,edgeTurn,Geometry.Basic.SignedAngle.turn,p]
    field_simp [Real.pi_ne_zero]
  obtain ⟨t,_,ht⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (len i)
  have pb := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p j) (len i) ht
  rw [show Geometry.Basic.SignedAngle.value (p i) (p j)=delta C i from val i] at pb
  have pc := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p k) (len j) pb
  rw [show Geometry.Basic.SignedAngle.value (p j) (p k)=delta C j from val j] at pc
  have scale (a : Fin C.count) (u : ℝ) (H : p a=polarPoint (length (p a)) u) :
      scaled upperRadius (p a)=polarPoint (ρ a) u := by
    change vsmul upperRadius⁻¹ (p a)=polarPoint _ u
    conv_lhs => rw [H]
    dsimp [vsmul,polarPoint,ρ]
    apply Prod.ext <;> ring
  have p₀ := scale i t ht
  have p₂ := scale k _ pc
  have delta_eq : t+delta C i+delta C j-t=x := by change _=delta C i+delta C j; ring
  have x0 : 0≤x := (add_pos (up i) (up j)).le
  have xbig : x≤2*Real.pi-3/5 := by
    have ab := increment_le C hn i
    have bc := increment_le C hn j
    change delta C i+delta C j≤_
    linarith only [ab,bc,Real.pi_gt_three]
  have xl : x≤3/5 := by
    by_contra! hbad
    have bad := sqDist_gt_of_radial_sum p₀ p₂ (eta:=x) (congrArg Real.cos delta_eq.symm)
      (r:=1) (by norm_num) (H:=343/100) (by norm_num) (by linarith only [lower i,lower k])
      (angleMin:=3/5) (by norm_num) (by linarith [Real.pi_gt_three]) ⟨hbad.le,xbig⟩
      (by have s := Real.sin_ge_sub_cube (show (0:ℝ)≤3/10 by norm_num)
          norm_num at s ⊢; linarith only [s])
    change _<chordSquare C i at bad
    linarith only [bad,hchord]
  refine ⟨⟨x0,xl⟩,?_⟩
  have area : chordCost C i=ρ i*ρ k*Real.sin x/2 := by
    change cross (scaled upperRadius (p i)) (scaled upperRadius (p k))/2=_
    rw [p₀,p₂,Geometry.FiniteComplex.FiniteSectorPacking.cross_polar,delta_eq]
  have z : chordSquare C i=(ρ i-ρ k)^2+2*ρ i*ρ k*(1-Real.cos x) := by
    change sqDist (scaled upperRadius (p i)) (scaled upperRadius (p k))=_
    rw [p₀,p₂,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,delta_eq]
    ring
  have wt := trig x0 xl
  have w0 : 0≤Real.sin x+2*(1-Real.cos x) := by nlinarith only [wt,x0,sq_nonneg x]
  have product := mul_le_mul (lower i) (lower k) (by norm_num) (by linarith only [lower i] : 0≤ρ i)
  rw [area,z]
  nlinarith only [wt,mul_le_mul_of_nonneg_right product w0,sq_nonneg (ρ i-ρ k)]

/-- Mix the two checked supports on ordinary boundary edges. The chord
charge is kept on the original chord and paid by its opposite face. -/
theorem scalar {x : ℝ} (_hx : 0≤x) (hh : x≤3/5) :
    34*A+1549/500 <
      (35/100*(139286/10000)+65/100*(961601/100000))*(2*Real.pi-x) -
        14*(35/100*(281446/100000-15218/100000)+65/100*(1257/1000-(A-940936/1000000))) +
        (343/100)^2/2*(x+87/100*x^2) := by
  have hA : A ≤ 129905/100000 := by
    have h : Real.sqrt 3 ≤ 173206/100000 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    unfold A
    linarith only [h]
  nlinarith only [sq_nonneg (x-512/1000),hA,hh,Real.pi_gt_d6]

end
end DiskCovering.N28.Lower.Minimality.EarCut16
