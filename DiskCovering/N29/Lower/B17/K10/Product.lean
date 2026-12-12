module

public import DiskCovering.N29.Lower.B17.K10.Geometry

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross length length_nonneg length_sq)
open K11.Classification.SeventeenEleven B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

/-- An entire observed circle is covered by the two original unit disks.
Both centers are in the open annulus so their cap cosines are attained. -/
theorem radius_product {X Y : Point} {R : ℝ} (rp : 0<R) (small : R<1)
    (loX : 1-R<length X) (hiX : length X<1+R)
    (loY : 1-R<length Y) (hiY : length Y<1+R)
    (seen : ∀ p,length p=R → sqDist p X≤1 ∨ sqDist p Y≤1) :
    length X*length Y≤1-R^2 := by
  let x := length X
  let y := length Y
  let ratio := fun t : ℝ => (t^2+R^2-1)/(2*t*R)
  have xp : 0<x := by dsimp [x];linarith only [small,loX]
  have yp : 0<y := by dsimp [y];linarith only [small,loY]
  let points : Fin 2→Point := ![X,Y]
  have covered := Geometry.Circle.CircleDiskCapacity.one_le_sum_widths points R 1 rp
    (by intro k;fin_cases k <;> first | exact xp | exact yp) (by
      intro p h
      have hR : length p=R := by nlinarith only [length_sq p,length_nonneg p,rp,h]
      rcases seen p hR with a|b
      · exact ⟨0,by simpa [points] using a⟩
      · exact ⟨1,by simpa [points] using b⟩)
  have turns : 1≤Real.arccos (ratio x)/Real.pi+Real.arccos (ratio y)/Real.pi := by
    simpa [Fin.sum_univ_two,points,Geometry.Circle.CircleDiskCapacity.width,ratio,x,y] using covered
  rw [←add_div,le_div_iff₀ Real.pi_pos,one_mul] at turns
  have limits (t : ℝ) (lo : 1-R<t) (hi : t<1+R) : -1≤ratio t ∧ ratio t≤1 := by
    have z : 0<t := by linarith only [lo,small]
    have den : 0<2*t*R := by positivity
    constructor
    · apply (le_div_iff₀ den).mpr
      have h : 0<(t+R-1)*(t+R+1) := mul_pos (by linarith only [lo]) (by positivity)
      nlinarith only [h]
    · apply (div_le_iff₀ den).mpr
      have h : 0<(1+R-t)*(1+t-R) := mul_pos (by linarith only [hi]) (by linarith only [small,z])
      nlinarith only [h]
  have U := limits x loX hiX
  have V := limits y loY hiY
  have lower : 0≤Real.pi-Real.arccos (ratio x) := sub_nonneg.mpr (Real.arccos_le_pi _)
  have inequality := Real.cos_le_cos_of_nonneg_of_le_pi lower (Real.arccos_le_pi (ratio y))
    (by linarith only [turns] : Real.pi-Real.arccos (ratio x)≤Real.arccos (ratio y))
  rw [Real.cos_pi_sub,Real.cos_arccos U.1 U.2,Real.cos_arccos V.1 V.2] at inequality
  change (y^2+R^2-1)/(2*y*R)≤-((x^2+R^2-1)/(2*x*R)) at inequality
  rw [←neg_div] at inequality
  have cross := (div_le_div_iff₀ (show 0<2*y*R by positivity) (show 0<2*x*R by positivity)).mp inequality
  change x*y≤1-R^2
  by_contra! bad
  have pos := mul_pos (mul_pos (add_pos xp yp) (show 0<x*y+R^2-1 by linarith only [bad]))
    (show 0<2*R by positivity)
  nlinarith only [pos,cross]

theorem product_of_original {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} (L : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) {x y : Fin n}
    (full : Q=Finset.univ \ positiveOwners d) (deep : Q \ shell Q (positiveOwners d) D.labels.1={x,y})
    (original : Pair d D.labels.1 x y) (large : (eccentricity:ℝ)<length (scaled d x)) :
    length (scaled d x)*length (scaled d y)≤1-(testR:ℝ)^2 ∧ length (scaled d x)+length (scaled d y)<2 := by
  have eq : (1:ℝ)-(testR:ℝ)=(eccentricity:ℝ) := by norm_num [testR,eccentricity,B18.Classification.Eighteen.Chord.q]
  have se : (1:ℝ)+(testR:ℝ)=(shellR:ℝ) := by norm_num [testR,shellR,B18.Classification.Eighteen.Chord.q]
  have upper := (original.2.2.2 large).2
  have product : length (scaled d x)*length (scaled d y)≤1-(testR:ℝ)^2 := by
    apply radius_product (by norm_num [testR,B18.Classification.Eighteen.Chord.q]) (by norm_num [testR,B18.Classification.Eighteen.Chord.q])
    · rwa [eq]
    · rw [se];exact original.1.trans_lt upper
    · rw [eq];exact large.trans_le original.1
    · rwa [se]
    · intro p hp
      exact (inner_disk D L W hu full deep hp.le).imp le_of_lt le_of_lt
  have positive := mul_pos (sub_pos.mpr large) (sub_pos.mpr (large.trans_le original.1))
  refine ⟨product,?_⟩
  norm_num [eccentricity,testR,B18.Classification.Eighteen.Chord.q] at positive product
  nlinarith only [positive,product]
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
