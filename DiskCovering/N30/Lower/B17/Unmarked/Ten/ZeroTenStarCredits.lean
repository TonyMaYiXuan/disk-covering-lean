module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles
public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree
public import DiskCovering.N30.Lower.B16.Individual.StarPayments

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenStarCredits
open Rings.RingMesh DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenDegree B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.Outer.SeventeenProfile B16.StarFaceGeometry B16.TwoFiveStars
open scoped Classical BigOperators Fin.NatCast

def separate (m : Fin 1976) (T : Finset (Fin 13)) : Prop:=
  ∀i∈T,∀j∈T,i≠j→¬occurs (Whole.Ten.TenLowMount.source m) i j
instance (m : Fin 1976) (T : Finset (Fin 13)) : Decidable (separate m T):=by unfold separate;infer_instance
def amount (m : Fin 1976) (w : Code 10) (T : Finset (Fin 13)):ℚ:=
  ((∑i∈T,Classification.B16.Individual.StarPayments.credit (degree m w i):Nat):ℚ)/1000

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
variable {m : Fin 1976} {p : Whole.Ten.TenContours.Frame} {w : Code 10} (A : Whole.Ten.TenLowMount.Installation M P hk three hb whole m p w)
local notation "D" => M.diagram
local notation "name" => Whole.Ten.TenLowMount.name M P hk three p

include hm A in
theorem pay (no : ears D=0) (T : Finset (Fin 13)) (dis : separate m T) :
    ((amount m w T:ℚ):ℝ)≤∑f∈T.biUnion (fun j=>B16.StarFaceGeometry.star M.diagram.center (name j)),tax M.diagram.rho f:=by
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.ten_network M P whole hk three A
  have single (i : Fin 13) :
      (Classification.B16.Individual.StarPayments.credit (degree m w i):ℝ)/1000≤∑f∈B16.StarFaceGeometry.star M.diagram.center (name i),tax M.diagram.rho f:=by
    rw [degree_eq M P hk three hm hb whole A no]
    exact Classification.B16.Individual.StarPayments.star_credit D (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp
      (originalBlock_subset M.root (N.interior i)))
  have independent (i : Fin 13) (hi:i∈T) (j : Fin 13) (hj:j∈T) (ne:i≠j) :
      Disjoint (B16.StarFaceGeometry.star M.diagram.center (name i)) (B16.StarFaceGeometry.star M.diagram.center (name j)):=by
    apply Finset.disjoint_left.mpr
    intro f fi fj
    have ed:=Classification.ShortCaps.original_pair D (f:=f) (N.distinct.ne ne)
      ((mem_star f _).mp fi) ((mem_star f _).mp fj)
    exact dis i hi j hj ne ((sides M P hk three hb whole A i j).mpr ed)
  have sum:=Finset.sum_le_sum (s:=T) (fun j _=>single j)
  rw [←Finset.sum_biUnion independent,←Finset.sum_div] at sum
  rw [amount,Rat.cast_div,Rat.cast_natCast,Nat.cast_sum,Rat.cast_ofNat]
  exact sum

include hm A in
theorem owner (no : ears D=0) (T : Finset (Fin 13)) (dis : separate m T) :
    ((amount m w T:ℚ):ℝ)≤∑f : M.diagram.Face,tax M.diagram.rho f:=
  (pay M P hk three hm hb whole A no T dis).trans (DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.increase D _ _ (Finset.subset_univ _))

include hm A in
theorem core (no : ears D=0) (T : Finset (Fin 13)) (dis : separate m T) (deep : ∀j∈T,10≤j.val) :
    ((amount m w T:ℚ):ℝ)≤∑f∈DiskCovering.N30.Lower.B17.Leaf.core M,tax M.diagram.rho f:=by
  have N:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxOriginal.ten_network M P whole hk three A
  apply (pay M P hk three hm hb whole A no T dis).trans (DiskCovering.N30.Lower.B17.Unmarked.ZeroAreas.increase D _ _ ?_)
  intro f fm
  obtain ⟨j,jm,inStar⟩:=Finset.mem_biUnion.mp fm
  have dk:name j∉DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites M.diagram.center:=by
    have notSh:=DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.deep M P hk (Whole.Ten.TenLowMount.motion p) N (j:=j.val) (deep j jm) j.isLt (by decide)
    have id : (j.val : Fin 13)=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
    rw [id] at notSh
    exact notSh
  exact B16.Individual.StarPayments.contained D M.root ⟨N.interior j,dk⟩ inStar

end
end DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenStarCredits
