module

public import DiskCovering.N26.Lower.Residual.StarRepeatArc

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.GroupCircle
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_triangle sqDist_eq sqNorm vsub)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N26.Lower.Classification DiskCovering.N26.Lower.Minimality Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi.InteriorVoronoiDegree Geometry.Basic.VectorAngle Geometry.Circle.HarmonicCircleMass Geometry.Wheel.RelativeBoundaryAngle Geometry.Wheel.PolarChordDistance
open scoped Classical BigOperators
noncomputable section

/-- All guarded shell disks are inside the radius-three disk about the same
scaled owner. The angular halfwidth is on the actual translated unit circle. -/
def wideCos (s : ℝ) := (s^2-8)/(2*s)
def wideMass (b c o s y : ℝ) : ℝ :=
  let v := (o^2-s^2-y)/(2*s)
  let u := wideCos s
  Real.arccos u+Real.sqrt (1-u^2)*(b*v+2*c*u*(v^2-y/2))

theorem wide_formula {X O : Point} {b c φ : ℝ} (hs : 2<length (vsub O X))
    (rep : vsub O X=polarPoint (length (vsub O X)) φ) :
    let s := length (vsub O X)
    let a := Real.arccos (wideCos s)
    wideMass b c (length O) s (sqNorm X)=
      (primitive b c X (φ+a)-primitive b c X (φ-a))/2 := by
  let s := length (vsub O X)
  let u := wideCos s
  have p : 0<s := (by norm_num : (0:ℝ)<2).trans hs
  have dotp : dot X (vsub O X)=s*dot X (unitPoint φ) := by
    rw [rep]; dsimp [dot,unitPoint,polarPoint,s]; ring
  have geom : (length O)^2-s^2-sqNorm X=2*dot X (vsub O X) := by
    dsimp [s]; rw [length_sq,length_sq]; dsimp [sqNorm,dot,vsub]; ring
  have projection : ((length O)^2-s^2-sqNorm X)/(2*s)=dot X (unitPoint φ) := by
    rw [geom,dotp]; field_simp [p.ne']
  change wideMass b c (length O) s (sqNorm X)=
    (primitive b c X (φ+Real.arccos u)-primitive b c X (φ-Real.arccos u))/2
  rw [halfMass_formula]
  by_cases sat : 1≤u
  · have sqrt0 : Real.sqrt (1-u^2)=0 := Real.sqrt_eq_zero_of_nonpos
      (by nlinarith only [mul_self_le_mul_self zero_le_one sat])
    simp only [wideMass,show wideCos s=u from rfl,Real.arccos_of_one_le sat,Real.sin_zero,mul_zero,
      zero_mul,sqrt0,add_zero]
  · have lower : -1≤u := by
      apply (le_div_iff₀ (by positivity : 0<2*s)).2
      nlinarith only [hs,mul_self_lt_mul_self (by norm_num : (0:ℝ)≤2) hs]
    simp only [wideMass,projection,show wideCos s=u from rfl,Real.sin_two_mul,Real.sin_arccos,
      Real.cos_arccos lower (le_of_not_ge sat)]
    ring

theorem group_budget {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (cap : R≤workingUpper)
    {z : Fin D.m} (hz : z∉unitBoundaryCells D.center) (G : Finset (Fin D.m)) (O : Point)
    (distance : 2<length (vsub O (scaledSite D.center z)))
    (guards : ∀ i∈G,length (vsub (scaledSite D.center i) O)≤2)
    {b c h : ℝ} (hc : 0<c) (hh : 0≤h) (hx : sqNorm (scaledSite D.center z)≤h^2)
    (density : 0≤densityMinimum b c h) :
    Real.pi≤wideMass b c (length O) (length (vsub O (scaledSite D.center z))) (sqNorm (scaledSite D.center z))+
      ∑ i∈neighbors D.center z \ G,capMass b c (length (scaledSite D.center i))
        (length (vsub (scaledSite D.center i) (scaledSite D.center z))) (sqNorm (scaledSite D.center z)) := by
  let X := scaledSite D.center z
  let T := neighbors D.center z \ G
  let source : Option (Fin D.m) → Point := fun j => j.elim O (scaledSite D.center)
  let v := fun j => vsub (source j) X
  let phase := fun j => Geometry.CentralPatch.DiskRayCone.phase (v j)
  let cosine := fun j : Option (Fin D.m) => if j.isNone then wideCos (length (v j)) else length (v j)/2
  let aperture := fun j => Real.arccos (cosine j)
  let F := primitive b c X
  let family : Finset (Option (Fin D.m)) := insert none (T.image some)
  have valid (j : Option (Fin D.m)) (hj : j∈family) : 0<length (v j) := by
    cases j with
    | none => exact (by norm_num : (0:ℝ)<2).trans distance
    | some i =>
      have ht : i∈T := by simpa [family] using hj
      exact (neighbor_distance D cap (Finset.mem_sdiff.mp ht).1).1
  have hp (j : Option (Fin D.m)) : phase j∈Set.Icc (0:ℝ) (2*Real.pi) :=
    ⟨(Geometry.CentralPatch.DiskRayCone.phase_mem _).1,(Geometry.CentralPatch.DiskRayCone.phase_mem _).2.le⟩
  have mass := Geometry.Circle.WeightedCircularCaps.total_le_sum_caps family phase aperture F
    (period:=2*Real.pi) (total:=2*Real.pi) (by positivity)
    (primitive_monotone hc hh hx density) (primitive_period b c X) (fun j _ => hp j)
    (fun j _ => ⟨Real.arccos_nonneg _,by dsimp only [aperture]; linarith only [Real.arccos_le_pi (cosine j)]⟩)
    (by
      intro θ h0 h1
      obtain ⟨i,near,within⟩ := neighbor_direction D cap hz θ
      have choose : ∃ j∈family,sqDist (unitPoint θ) (v j)≤(if j.isNone then (9:ℝ) else 1) := by
        by_cases gi : i∈G
        · refine ⟨none,Finset.mem_insert_self _ _,?_⟩
          have rod := length_le_radius_of_sqDist_le (by norm_num : (0:ℝ)≤1)
            (show sqDist (unitPoint θ) (v (some i))≤(1:ℝ)^2 by
              rw [one_pow]
              exact within)
          have same : vsub (v (some i)) (v none)=vsub (scaledSite D.center i) O := by
            apply Prod.ext <;> dsimp [v,source,vsub] <;> ring
          have tri := length_vsub_triangle (unitPoint θ) (v (some i)) (v none)
          rw [same] at tri
          have bound : length (vsub (unitPoint θ) (v none))≤3 := by linarith only [guards i gi,rod,tri]
          have sq := mul_self_le_mul_self (length_nonneg _) bound
          change sqDist (unitPoint θ) (v none)≤9
          have eq : (length (vsub (unitPoint θ) (v none)))^2=sqDist (unitPoint θ) (v none) := length_sq _
          nlinarith only [sq,eq]
        · refine ⟨some i,?_,within⟩
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨near,gi⟩))
      obtain ⟨j,hj,hd⟩ := choose
      obtain ⟨k,dk⟩ := periodic_arccos ⟨h0.le,h1.le⟩ (hp j)
      refine ⟨j,hj,k,dk.trans_le (Real.antitone_arccos ?_)⟩
      have pos := valid j hj
      have rep := Geometry.CentralPatch.DiskRayCone.phase_rep (v j) pos
      have dotp : dot (unitPoint θ) (v j)=length (v j)*Real.cos (θ-phase j) := by
        conv_lhs => rw [rep]
        rw [show unitPoint θ=polarPoint 1 θ from rfl,dot_polarPoint,one_mul,
          show Geometry.CentralPatch.DiskRayCone.phase (v j)-θ= -(θ-phase j) by dsimp [phase]; ring,Real.cos_neg]
      rw [sqDist_eq,unitPoint_sqNorm,←length_sq,dotp] at hd
      cases j with
      | none =>
        change (length (v none)^2-8)/(2*length (v none))≤_
        apply (div_le_iff₀ (by positivity)).2
        change 1+length (v none)^2-2*(length (v none)*Real.cos (θ-phase none))≤9 at hd
        nlinarith only [hd]
      | some i =>
        change length (v (some i))/2≤_
        change 1+length (v (some i))^2-2*(length (v (some i))*Real.cos (θ-phase (some i)))≤1 at hd
        by_contra! bad
        nlinarith only [hd,mul_lt_mul_of_pos_left bad pos])
  let half := fun j => (F (phase j+aperture j)-F (phase j-aperture j))/2
  have total : Real.pi≤∑ j∈family,half j := by
    simp only [half,←Finset.sum_div]
    linarith only [mass]
  rw [show family=insert none (T.image some) from rfl,Finset.sum_insert (by simp),
    Finset.sum_image (by intro i _ j _ e; exact Option.some.inj e)] at total
  have own : half none=wideMass b c (length O) (length (v none)) (sqNorm X) :=
    (wide_formula distance (Geometry.CentralPatch.DiskRayCone.phase_rep _ ((by norm_num : (0:ℝ)<2).trans distance))).symm
  have other (i : Fin D.m) (hi : i∈T) : half (some i)=capMass b c (length (scaledSite D.center i))
      (length (v (some i))) (sqNorm X) := by
    have ⟨p,capped⟩ := neighbor_distance D cap (Finset.mem_sdiff.mp hi).1
    exact (capMass_eq_halfMass p (Geometry.CentralPatch.DiskRayCone.phase_rep _ p) capped).symm
  rw [own,Finset.sum_congr rfl other] at total
  exact total

end
end DiskCovering.N26.Lower.Residual.Star.GroupCircle
