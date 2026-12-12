module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B18.OriginalDeployment
public import DiskCovering.Exact.Interval.RationalTrigBounds
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarArea
meta import DiskCovering.N28.Lower.B18.OriginalDeployment

@[expose] public section

/-! The seven- and eight-neighbor savings on the actual deep star pay both
polygon inequalities when the corresponding face sets contain that star. -/

namespace DiskCovering.N28.Lower.B18.PortArea
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.B18.PortShape
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (triangleCap)
open scoped Classical BigOperators
noncomputable section

def lowerA : ℚ := 129903810567 / 10^11
theorem lower_area : (lowerA:ℝ) ≤ A := by
  have h : (173205080756:ℝ)/10^11 ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [lowerA,A] at *
  linarith

private theorem scalar7 :
    (208:ℚ)/1000 ≤ 7*(lowerA-
      (Exact.Interval.RationalTrig.sinTurnBounds (1/7)).2*(1+(Exact.Interval.RationalTrig.cosTurnBounds (1/7)).2)) := by
  native_decide

theorem seven_loss {n : Nat} {d : Fin n → Point} {r : ℝ} (hn : NormalizedCover d r)
    {z : Fin n} (hz : z∉unitBoundaryCells d) (hd : (neighbors d z).card=7) :
    (208/1000:ℝ)*r^2 ≤ ∑ f : IncidentFace d z, (A*r^2-Geometry.UnitDiskVoronoi.VoronoiStarArea.area f.val) := by
  let a := 2*Real.pi/7
  have ha : a∈Set.Icc (0:ℝ) (Real.pi/3) := by
    constructor <;> dsimp [a] <;> linarith only [Real.pi_pos]
  have h := sum_affine hn hz (slope a) (height a - slope a*a)
    (fun t ht => by linarith only [supporting ha ht])
  rw [hd] at h
  have e : 2*Real.pi*((1/7:ℚ):ℝ)=a := by push_cast; dsimp [a]; ring
  have hq : 0≤(1/7:ℚ) ∧ (1/7:ℚ)≤1 := by norm_num
  have hs := (Exact.Interval.RationalTrig.sinTurn_enclosed _ hq).2
  have hc := (Exact.Interval.RationalTrig.cosTurn_enclosed _ hq).2
  rw [e] at hs hc
  have hpos : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha.1
    (ha.2.trans (by linarith only [Real.pi_pos]))
  have hp := mul_le_mul hs (add_le_add_left hc 1) (by linarith only [Real.neg_one_le_cos a]) (hpos.trans hs)
  have ht : (208:ℝ)/1000 ≤ 7*((lowerA:ℝ)-
      ((Exact.Interval.RationalTrig.sinTurnBounds (1/7)).2:ℝ)*(1+((Exact.Interval.RationalTrig.cosTurnBounds (1/7)).2:ℝ))) := by
    have h := (Rat.cast_le (K := ℝ)).2 scalar7
    push_cast at h
    exact h
  have bound : (208/1000:ℝ) ≤ 7*(A-height a) := by
    unfold height
    linarith only [ht,hp,lower_area]
  have ident : 7*(A-(height a-slope a*a))-slope a*(2*Real.pi)=7*(A-height a) := by
    dsimp [a]; ring
  simp only [Nat.cast_ofNat,ident] at h
  exact (mul_le_mul_of_nonneg_right bound (sq_nonneg r)).trans h

def Credit (s : Shape) (degree : Nat) : Prop :=
  s.credit=0 ∨ (degree=7 ∧ s.credit≤208/1000) ∨ (8≤degree ∧ s.credit≤735/1000)

theorem filled {d : Fin 28 → Point} {r : ℝ} (hn : NormalizedCover d r)
    {s : Shape} {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hs : Credit s (neighbors d z).card) (T : Finset (VoronoiFace d))
    (contains : ∀ f : VoronoiFace d,z∈f.val → f∈T) :
    (∑ f∈T,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) ≤ ((T.card:ℝ)*(triangleCap:ℝ)-(s.credit:ℝ))*r^2 := by
  let loss (f : VoronoiFace d) := A*r^2 - Geometry.UnitDiskVoronoi.VoronoiStarArea.area f
  have nonneg (f : VoronoiFace d) : 0≤loss f := by
    have h := Classification.FaceBudget.face_bound hn f
    dsimp [loss,A,Geometry.UnitDiskVoronoi.VoronoiStarArea.area]; linarith only [h]
  have lower : (s.credit:ℝ)*r^2 ≤ ∑ f : IncidentFace d z,loss f.val := by
    rcases hs with h|⟨h,bound⟩|⟨h,bound⟩
    · rw [h]; simp only [Rat.cast_zero,zero_mul]
      exact Finset.sum_nonneg fun f _ => nonneg f.val
    · have b := (Rat.cast_le (K := ℝ)).2 bound
      push_cast at b
      exact (mul_le_mul_of_nonneg_right b (sq_nonneg r)).trans (seven_loss hn hz h)
    · have b := (Rat.cast_le (K := ℝ)).2 bound
      push_cast at b
      have b : (s.credit:ℝ)≤7354/10000 := b.trans (by norm_num)
      exact (mul_le_mul_of_nonneg_right b (sq_nonneg r)).trans (eight_le_loss hn hz h)
  let S := Finset.univ.filter fun f : VoronoiFace d => z∈f.val
  have sub : S⊆T := fun f hf => contains f (Finset.mem_filter.mp hf).2
  have compare := Finset.sum_le_sum_of_subset_of_nonneg (f:=loss) sub (fun f _ _ => nonneg f)
  have eq : (∑ f∈S,loss f) = ∑ f : IncidentFace d z,loss f.val :=
    Finset.sum_subtype S (fun f => by simp [S]) loss
  rw [eq] at compare
  have H := lower.trans compare
  dsimp only [loss] at H
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at H
  have cap : A ≤ (triangleCap:ℝ) := B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap
  have paid := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cap (sq_nonneg r))
    (Nat.cast_nonneg T.card : (0:ℝ)≤T.card)
  linarith only [H,paid]

end
end DiskCovering.N28.Lower.B18.PortArea

namespace DiskCovering.N28.Lower.B18.OriginalDeployment.Chart
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N28.Lower.B18.PortShape Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Energy.Area.Network
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (cycle siteAt triangleCap)
open Classification.AnnularReading Geometry.Basic.OrthogonalPhase
open scoped Classical BigOperators
noncomputable section

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {s : Shape} {rev : Bool}
variable (L : Chart s C rev)

theorem owner_point (i : Fin 18) :
    L.point (siteAt (18+i.val)) = reflected rev (d (C.owner (L.owners.map i))) := by
  have low : 45 ≤ first s := by unfold first; split <;> decide
  have h := i.isLt
  have a : 18+i.val < 86 := by omega
  have b : 18+i.val < first s := by omega
  simp [point,siteAt,Fin.ofNat,Nat.mod_eq_of_lt a,show ¬18+i.val<18 by omega,b,L.owner_eq]

theorem owner_area (hn : NormalizedCover d upperRadius) :
    area (cycle 18 18) L.point = ∑ f : VoronoiFace d, Geometry.UnitDiskVoronoi.VoronoiStarArea.area f := by
  let P (i : Fin 18) := reflected rev (d (C.owner (L.owners.map i)))
  have trace : area (cycle 18 18) L.point = (∑ i,cross (P i) (P (finRotate 18 i)))/2 := by
    unfold area cycle
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_one,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i,L.owner_point,L.owner_point]
  rw [trace]
  dsimp only [P]
  rw [area_read L.owners (fun i => d (C.owner i))]
  simp_rw [←(boundary_next_eq_finRotate C)]
  rw [Classification.FaceBudget.owner_eq_faces C hn (by norm_num [upperRadius,upperRadiusQ]),Finset.sum_div]
  rfl

theorem uncut_outer (hn : NormalizedCover d upperRadius) (hcut : s.cut=none)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hc : DiskCovering.N28.Lower.B18.PortArea.Credit s (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card) :
    area (cycle 18 (ownerCount s)) L.point ≤ (outerCap s:ℝ)*(U:ℝ)^2 := by
  have h18 : C.count=18 := by simpa using (Fintype.card_congr L.owners.map).symm
  have hh : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  have count : Fintype.card (VoronoiFace d)=36 := by
    rw [Fintype.card_coe]
    have := Geometry.Radial.BoundaryFaceOrientation.face_count C hn hh
    omega
  have H := DiskCovering.N28.Lower.B18.PortArea.filled hn hz hc Finset.univ (fun f _ => Finset.mem_univ f)
  simp only [Finset.card_univ,count,Nat.cast_ofNat] at H
  simpa [outerCap,ownerCount,hcut,L.owner_area hn,upperRadius] using H

/-- Counting and identifying actual filler faces suffices for both
area payments, with the same star saving on each face collection. -/
theorem excluded_of_fillings {clipped : Bool} {key : Nat}
    (hk : key ∈ (if clipped then DiskCovering.N28.Lower.B18.OneEar.keyGroups else K9.NineShell.keyGroups).flatten)
    (hs : DiskCovering.N28.Lower.B18.PortShape.read clipped key=some s) (hn : NormalizedCover d upperRadius)
    {z : Fin 28} (hz : z∉unitBoundaryCells d)
    (hc : DiskCovering.N28.Lower.B18.PortArea.Credit s (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (outF inF : Finset (VoronoiFace d))
    (outN : outF.card = if s.cut.isSome then 35 else 36)
    (inN : inF.card+s.marks.length=9)
    (outHas : ∀ f : VoronoiFace d,z∈f.val → f∈outF)
    (inHas : ∀ f : VoronoiFace d,z∈f.val → f∈inF)
    (outEq : area (cycle 18 (ownerCount s)) L.point=∑ f∈outF,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)
    (inEq : area (rim s) L.point=∑ f∈inF,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f) : False := by
  apply L.excluded hk hs hn
  · rw [outEq]
    have H := DiskCovering.N28.Lower.B18.PortArea.filled hn hz hc outF outHas
    split at outN
    next he => simpa [outerCap,he,outN,upperRadius] using H
    next he => simpa [outerCap,he,outN,upperRadius] using H
  · rw [inEq]
    have H := DiskCovering.N28.Lower.B18.PortArea.filled hn hz hc inF inHas
    have card : (inF.card:ℝ)=9-(s.marks.length:ℝ) := by
      have h : (inF.card:ℝ)+(s.marks.length:ℝ)=9 := by exact_mod_cast inN
      linarith
    simpa [innerCap,card,upperRadius] using H

end
end DiskCovering.N28.Lower.B18.OriginalDeployment.Chart
