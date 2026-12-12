module

public import DiskCovering.N30.Lower.B18.Fans.Four.Walk

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanLedger
open Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry B15.PositiveCells.ShellFan K9.Shell.B18Actual.NineAnnulus
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)

def credit (span : MixedSpan D) (f : ↑(layer D (Q D) 1)) :=
  (∑i∈(lists D span f).edges,balance D i)-ordinaryBill D f.val-
    ∑e∈(lists D span f).ears,earBill D e

theorem nonnegative (span : MixedSpan D) (f : ↑(layer D (Q D) 1)) : 0≤credit D span f:=by
  unfold credit
  rcases (lists D span f).shape with ⟨i,eq,e,t⟩|⟨i,ear,e,t⟩
  · rw [e,t,Finset.sum_empty,Finset.sum_singleton,sub_zero]
    have g:=K9.Shell.B18Actual.NineOrdinary.face_price D i (show face D i∈_ from eq.symm ▸ f.property)
    rw [eq] at g
    dsimp only [ordinaryBill,balance]
    linarith only [g]
  · have ne : i≠N D i:=fun h=>(boundary_labels D i).2.2 (congrArg (O D) h)
    rw [e,t,Finset.sum_pair ne,Finset.sum_singleton]
    linarith only [cut_bill D ear]

theorem ring_credit (span : MixedSpan D) (x : InteriorVertex D.center) :
    (∑f∈layer D (Q D) 1,ordinaryBill D f)+(∑e∈layer D (Q D) 0,earBill D e)+
      (∑f,credit D span f)≤∑i,balance D i:=by
  let L:=fun f : ↑(layer D (Q D) 1)=>lists D span f
  have faces : (∑f : ↑(layer D (Q D) 1),ordinaryBill D f.val)=∑f∈layer D (Q D) 1,ordinaryBill D f:=
    (Finset.sum_subtype (layer D (Q D) 1) (fun _=>Iff.rfl) (ordinaryBill D)).symm
  simp only [credit,Finset.sum_sub_distrib,faces]
  rw [←Finset.sum_biUnion (fun f _ g _ neq=>disjoint_ears D span neq),all_ears D span x,
    ←Finset.sum_biUnion (fun f _ g _ neq=>disjoint_edges D span neq)]
  have e:=Finset.sum_le_sum_of_subset_of_nonneg (f:=balance D)
    (Finset.subset_univ (Finset.univ.biUnion (fun f=>(L f).edges))) (fun i _ _=>balance_nonnegative D i)
  linarith only [e]

private theorem starts {f : D.Face} (hb : D.B=18) (hf : f∈layer D (Q D) 1) {i j : Fin D.B}
    (a : Ear D f i) (b : Ear D f j) : i=j:=by
  have t:=double_ear_unique D hf b a.pure a.linked
  have s:=congrArg Subtype.val t
  rw [triple D a.same.symm,triple D b.same.symm] at s
  let F:=fun k : Fin D.B=>({k,N D k,N D (N D k)} : Finset (Fin D.B))
  have lifted : (F i).image (O D)=(F j).image (O D):=by simpa [F] using s
  have equal:=Finset.image_injective D.boundary.owner_injective lifted
  have all (k : ℕ) (size : k=18) : Function.Injective
      (fun u : Fin k=>({u,finRotate k u,finRotate k (finRotate k u)} : Finset (Fin k))):=by
    subst k;decide +kernel
  apply all _ hb
  simpa only [F,N,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary] using equal

theorem ordinary_credit (span : MixedSpan D) (f : ↑(layer D (Q D) 1)) {i : Fin D.B}
    (actual : face D i=f.val) : credit D span f=balance D i-ordinaryBill D f.val:=by
  unfold credit
  rcases (lists D span f).shape with ⟨j,other,e,t⟩|⟨_,ear,_,_⟩
  · have eq:=unique_boundary D f.property other actual
    simp only [e,t,eq,Finset.sum_singleton,Finset.sum_empty,sub_zero]
  · exact (single_no_ear D f.property actual ear.pure ear.linked).elim

theorem cut_credit (span : MixedSpan D) (hb : D.B=18) (f : ↑(layer D (Q D) 1)) {i : Fin D.B}
    (actual : Ear D f.val i) : credit D span f=balance D i+balance D (N D i)-ordinaryBill D f.val-earBill D (face D i):=by
  unfold credit
  rcases (lists D span f).shape with ⟨_,one,_,_⟩|⟨j,ear,e,t⟩
  · exact (single_no_ear D f.property one actual.pure actual.linked).elim
  · have eq:=starts D hb f.property ear actual
    have ne : i≠N D i:=fun h=>(boundary_labels D i).2.2 (congrArg (O D) h)
    simp only [e,t,eq,Finset.sum_pair ne,Finset.sum_singleton]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "V" => M.diagram
def shellCredit (few : ears V≤1) (s : Fin P.size):=
  ∑ j : Fin (width M P whole s),credit V (mixed_span M P whole few) (entry M P whole ⟨s,j⟩)

theorem shell_nonnegative (few : ears V≤1) (s : Fin P.size) : 0≤shellCredit M P whole few s:=
  Finset.sum_nonneg (fun _ _=>nonnegative V _ _)

theorem inner (hb : M.diagram.B=18) (few : ears V≤1) :
    7.59*(2*Real.pi)-18*1.5968+(ears V:ℝ)*(2*1.5968-2.63)+(1/2)*(2*Real.pi)+
      (∑s,shellCredit M P whole few s) ≤ (∑f∈layer V (Q V) 3,area f upperRadius)+
      ∑f∈layer V (Q V) 2,(area f upperRadius-(1/2)*sector V (Finset.univ\Q V) f) := by
  have bound:=ring_credit V (mixed_span M P whole few) M.root
  have all : (∑s,shellCredit M P whole few s)=∑f,credit V (mixed_span M P whole few) f:=
    (Fintype.sum_sigma _).symm.trans ((entries M P whole).sum_comp _)
  rw [←all,total_balance,hb] at bound
  have total:=Classification.B17Profile.Outer.SeventeenProfile.layers V (fun f=>area f upperRadius)
  rw [Classification.B17Profile.Outer.SeventeenProfile.total] at total
  have flux:=Classification.B17Profile.SeventeenProfile.flux M P whole
  dsimp only at flux
  rw [whole] at flux
  simp only [ordinaryBill,earBill,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul] at bound ⊢
  dsimp only [ears]
  push_cast at bound
  linarith only [bound,total,flux]

end
end DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanLedger
