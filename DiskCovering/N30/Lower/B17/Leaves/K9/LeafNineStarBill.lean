module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineOriented
public import DiskCovering.N30.Lower.B17.Leaf.FlankPrices

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16.StarFaceGeometry B16.TwoFiveStars
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff Leaf.FlankPrices
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Multiply a normalized face budget by the original physical radius, then transfer its
nonnegative cap to the advertised rational upper radius. -/
theorem fixed (T : Finset D.Face) {fee : ℝ} (hr : D.rho≤(U:ℝ)) (bill : (∑f∈T,area f D.rho)≤fee) :
    D.rho^2*(∑f∈T,area f D.rho)≤fee*(U:ℝ)^2 := by
  have pos : 0≤∑f∈T,area f D.rho:=Finset.sum_nonneg (fun _ _=>by unfold area;positivity)
  calc _ ≤ D.rho^2*fee := mul_le_mul_of_nonneg_left bill (sq_nonneg _)
       _ = fee*D.rho^2 := mul_comm _ _
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.radius_nonneg hr 2) (pos.trans bill)

theorem less_credit (T : Finset D.Face) (credit : ℝ) (c : credit≤∑f∈T,tax D.rho f) :
    (∑f∈T,area f D.rho)≤(T.card:ℝ)*(maximum:ℝ)-credit := by
  simp only [tax,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at c
  have max:=mul_le_mul_of_nonneg_left DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea.maximum_upper (Nat.cast_nonneg T.card)
  linarith only [c,max]

structure Sides (x : Fin D.m) where
  left : D.Face
  right : D.Face
  inLeft : D.Face
  inRight : D.Face
  distinct : inLeft≠inRight
  payLeft : Across D x inLeft left
  payRight : Across D x inRight right
  offLeft : x∉left.val
  offRight : x∉right.val
  distinctOutside : left≠right

variable {x : Fin D.m} (F : Sides D x)
def entire := insert F.left (insert F.right (B16.StarFaceGeometry.star D.center x))

def lim (d : ℕ) : ℚ := if d=4 then 631/100 else 7*maximum-1/3
def base (d : ℕ) : ℚ := if d=4 then 4 else 5*maximum-27/100

theorem count (inner : x∈D.interiorSites) :
    (entire D F).card=(neighbors D.center x).card+2 := by
  have card:=star_card D.normalizedCover (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inner)
  simp [entire,F.distinctOutside,F.offLeft,F.offRight,card,Nat.add_assoc]

theorem physical (inner : x∈D.interiorSites) (valence : (neighbors D.center x).card=4 ∨
    (neighbors D.center x).card=5) :
    (∑f∈B16.StarFaceGeometry.star D.center x,area f D.rho)≤(base (neighbors D.center x).card:ℝ) ∧
    (∑f∈entire D F,area f D.rho)≤(lim (neighbors D.center x).card:ℝ) := by
  have hi:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp inner
  have sum : (∑f∈entire D F,area f D.rho)=(∑f∈B16.StarFaceGeometry.star D.center x,area f D.rho)+
      area F.left D.rho+area F.right D.rho:=by
    simp [entire,F.distinctOutside,F.offLeft,F.offRight,add_comm,add_left_comm]
  rw [sum]
  rcases valence with four|five
  · have lc:=Leaf.FlankPrices.four D hi four F.distinct F.payLeft F.payRight
    rw [four];norm_num [base,lim]
    exact ⟨B16.Leaf.four_bound D hi four,by linarith only [lc]⟩
  · have fc:=Leaf.FlankPrices.five D hi five F.distinct F.payLeft F.payRight
    have credit:=(single D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) hi five).le
    have sc:=less_credit D _ _ credit
    rw [(star_card D.normalizedCover hi).trans five] at sc
    rw [five]
    norm_num only [base,lim,show ¬(5:ℕ)=4 by decide,ite_false,Rat.cast_sub,Rat.cast_mul,
      Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat] at sc ⊢
    exact ⟨sc,by linarith only [fc,DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineArea.maximum_upper]⟩

/-- A source keeps separate inequalities for each selected exterior set. A valid fixed
core tax is available independently in its physical complement. -/
theorem complement (hb : D.B=17) (hm : D.m=30) (hr : D.rho≤(U:ℝ))
    (T : Finset D.Face) (credit : ℝ) (paid : credit≤∑f∈Finset.univ\T,tax D.rho f) :
    Classification.OwnerAreaBudget.flux D/2 -D.rho^2*(∑f∈T,area f D.rho)≤
    (((41-T.card:ℕ):ℝ)*(maximum:ℝ)-credit)*(U:ℝ)^2 := by
  let V:=(Finset.univ:Finset D.Face)\T
  have cnt:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  change V.card+T.card=(Finset.univ:Finset D.Face).card at cnt
  rw [Finset.card_univ] at cnt
  have euler:=Classification.UnifiedKernels.OriginalNetwork.face_count D
  have number : V.card=41-T.card:=by omega
  have charge:=less_credit D V credit paid
  rw [number] at charge
  have upper:=fixed D V hr charge
  have split:=Finset.sum_sdiff (f:=fun f : D.Face=>area f D.rho) (Finset.subset_univ T)
  change (∑f∈V,area f D.rho)+(∑f∈T,area f D.rho)=_ at split
  rw [Classification.OwnerAreaBudget.flux_eq,←split]
  linarith only [upper]

/-- Jointly charging the star and both opposite actual faces reduces the full owner-area
budget by their strict improvement. A distinct core tax may still be charged off that set. -/
theorem full (inner : x∈D.interiorSites)
    (deg : (neighbors D.center x).card=4 ∨ (neighbors D.center x).card=5)
    (hb : D.B=17) (hm : D.m=30) (hr : D.rho≤(U:ℝ)) (credit : ℝ)
    (paid : credit≤∑f∈Finset.univ\entire D F,tax D.rho f) :
    Classification.OwnerAreaBudget.flux D/2≤(((39-(neighbors D.center x).card:ℕ):ℝ)*(maximum:ℝ)+
      (lim (neighbors D.center x).card:ℝ)-credit)*(U:ℝ)^2 := by
  have common:=complement D hb hm hr _ credit paid
  have b:=fixed D (entire D F) hr (physical D F inner deg).2
  rw [count D F inner] at common
  have equal : 41-((neighbors D.center x).card+2)=39-(neighbors D.center x).card:=by omega
  rw [equal] at common
  linarith only [common,b]

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineStarBill
