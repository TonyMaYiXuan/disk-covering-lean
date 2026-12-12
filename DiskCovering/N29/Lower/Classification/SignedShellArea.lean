module

public import DiskCovering.N29.Lower.Classification.EightShellFootprint
public import DiskCovering.N29.Lower.Classification.EightShellFace
public import DiskCovering.N29.Lower.Classification.EightShellPrice
public import DiskCovering.N29.Lower.B18.K9.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SignedShellArea
open Geometry.Basic (cross length length_nonneg length_sq unitDisk_iff vsmul)
open Geometry.Radial (sqDist_vsmul)
open B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.EightPrice
open scoped Classical BigOperators
noncomputable section

theorem radius_bound {n : ℕ} {d : Fin n→Point} {r : ℝ} (M : CappedMinimum 29 n r d)
    (i : Fin n) : 0≤radial d i ∧ radial d i≤DiskCovering.N29.Lower.Classification.EightPrice.q := by
  have hq : 0≤(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]
  have h : length (d i)≤1 := by nlinarith [length_sq (d i),(unitDisk_iff _).mp (M.inside i)]
  exact ⟨mul_nonneg hq (length_nonneg _),by simpa [radial] using mul_le_mul_of_nonneg_left h hq⟩

theorem shell_pos {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}
    (L : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (M : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (i : Fin m) :
    0<length (d (v i)) := by
  have mem := Finset.mem_image_of_mem v (Finset.mem_univ i)
  rw [L.2.1] at mem
  have h := DiskCovering.N29.Lower.Classification.Eighteen.shell_lower D M.covering W mem
  norm_num [Root.cap] at hu
  linarith

/-- The signed lift, the radius product and the original third site all
use the very same exterior face of the fixed weak triangulation. -/
theorem face_at {scale : ℚ} (hq : 0≤(scale:ℝ)) {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {S : Finset (Fin n)} {v o : Fin m→Fin n} {a : Lifts m}
    (L : NineLabels S (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a)
    (M : CappedMinimum 29 n r d) (hqr : (scale:ℝ)*r≤1) (i : Fin m) :
    ∃ x W : ℝ, x^2=radialAt scale d (v i)*radialAt scale d (v (finRotate m i)) ∧
      Face x W (radialAt scale d (o i)) (a i).val := by
  obtain ⟨w,_,hrod⟩ := D.face_rods M.covering (L.2.2.2 i)
  have shrink : ((scale:ℝ)*r)^2≤1 := by simpa using pow_le_pow_left₀ (mul_nonneg hq M.covering.1) hqr 2
  have rods (j) (hj : j∈({v i,v (finRotate m i),o i}:Finset (Fin n))) :
      sqDist (vsmul scale (d j)) (vsmul scale w)≤1 := by
    rw [sqDist_vsmul]
    have h := mul_le_mul_of_nonneg_left (hrod j hj).1 (sq_nonneg (scale:ℝ))
    simpa only [mul_pow] using h.trans (show (scale:ℝ)^2*r^2≤1 by simpa only [mul_pow] using shrink)
  obtain ⟨x,R,hx,xx,far,_,F⟩ := DiskCovering.N29.Lower.Classification.EightShellFace.of_rods hq
    (rods (v i) (by simp)) (rods (v (finRotate m i)) (by simp)) (rods (o i) (by simp))
    (G.2.2 i) (Real.cos_nonneg_of_mem_Icc ⟨by linarith [(a i).property.1],by linarith [(a i).property.2]⟩)
  change x^2=radialAt scale d (v i)*radialAt scale d (v (finRotate m i)) at xx
  exact ⟨x,R,xx,hx,far,F⟩

theorem face {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {S : Finset (Fin n)} {v o : Fin m→Fin n} {a : Lifts m}
    (L : NineLabels S (positiveOwners d) D.labels.1 v o) (G : NineGeometry d v a)
    (M : CappedMinimum 29 n r d) (hqr : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1) (i : Fin m) :
    ∃ x W : ℝ, x^2=radial d (v i)*radial d (v (finRotate m i)) ∧ x^2≤(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2 ∧
      Face x W (radial d (o i)) (a i).val := by
  have hq : 0≤(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ) := by norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]
  obtain ⟨x,R,xx,F⟩ := face_at (D:=D) (scale:=DiskCovering.N29.Lower.Classification.EightPrice.q) hq L G M hqr i
  change x^2=radial d (v i)*radial d (v (finRotate m i)) at xx
  have bound : x^2 ≤ (DiskCovering.N29.Lower.Classification.EightPrice.q : ℝ)^2 := by
    rw [xx, sq]
    exact mul_le_mul (radius_bound M _).2 (radius_bound M _).2 (radius_bound M _).1 hq
  exact ⟨x,R,xx,bound,F⟩

theorem scaled {n m p : ℕ} {d : Fin n→Point} {r : ℝ} {v : Fin m→Fin n} {a : Lifts m}
    (G : NineGeometry d v a) (area : FaceArea d r p v) (hr : 0≤r) (hqr : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1) :
    (∑ i,radial d (v i)*radial d (v (finRotate m i))*Real.sin (a i).val) ≤
      ((2*p-m-2:ℕ):ℝ)*(26/10) := by
  let N : ℝ := ((2*p-m-2:ℕ):ℝ)*(26/10)
  have nonneg : 0≤N := by dsimp [N]; positivity
  have hs : ((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r)^2≤1 := by
    simpa using pow_le_pow_left₀ (mul_nonneg (by norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]) hr) hqr 2
  calc
    _ = ∑ i,(DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2*cross (d (v i)) (d (v (finRotate m i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [G.2.1 i]
      dsimp [radial]; ring
    _ = (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2*(∑ i,cross (d (v i)) (d (v (finRotate m i)))) := by rw [Finset.mul_sum]
    _ ≤ (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)^2*(N*r^2) := mul_le_mul_of_nonneg_left area (sq_nonneg _)
    _ = N*((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r)^2 := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hs nonneg

/-- Sum on the image of the actual injection. Unused physical owners each
spend at most their whole target footprint. -/
theorem distinct_budget_at {scale : ℚ} {cap : ℝ} (hs : 1<(scale:ℝ)) {n m : ℕ} {d : Fin n→Point} {r : ℝ} {o : Fin m→Fin n}
    (M : CappedMinimum 29 n r d) (hqr : (scale:ℝ)*r≤1) (ho : ∀ i,o i∈positiveOwners d)
    (inj : Function.Injective o) (each : ∀ i∈positiveOwners d,footprintAt scale d i≤cap) :
    Real.pi ≤ (∑ i,footprintAt scale d (o i))+(((positiveOwners d).card-m:ℕ):ℝ)*cap := by
  let O := positiveOwners d
  let S := Finset.univ.image o
  have sub : S⊆O := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact ho j
  have card : S.card=m := by simp [S,Finset.card_image_of_injective _ inj]
  have un : (O \ S).card=O.card-m := by rw [Finset.card_sdiff_of_subset sub,card]
  have hu : (∑ i∈S,footprintAt scale d i) = ∑ j,footprintAt scale d (o j) := Finset.sum_image inj.injOn
  have unused : (∑ i∈O \ S,footprintAt scale d i) ≤ ((O.card-m:ℕ):ℝ)*cap := by
    calc
      _ ≤ ∑ _i∈O \ S,cap := Finset.sum_le_sum
        (fun i hi => each i (Finset.mem_sdiff.mp hi).1)
      _ = _ := by simp [un,nsmul_eq_mul]
  have part := Finset.sum_sdiff (f:=footprintAt scale d) sub
  rw [hu] at part
  linarith only [target_sum_at hs M hqr,part,unused]

theorem distinct_budget {n m : ℕ} {d : Fin n→Point} {r : ℝ} {o : Fin m→Fin n}
    (M : CappedMinimum 29 n r d) (hqr : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)*r≤1) (ho : ∀ i,o i∈positiveOwners d)
    (inj : Function.Injective o) :
    Real.pi ≤ (∑ i,footprint d (o i))+(((positiveOwners d).card-m:ℕ):ℝ)*(2236/10000) :=
  distinct_budget_at (scale:=DiskCovering.N29.Lower.Classification.EightPrice.q) (by norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q]) M hqr ho inj
    (fun _ hi => other_cap M hqr hi)

end
end DiskCovering.N29.Lower.Classification.SignedShellArea
