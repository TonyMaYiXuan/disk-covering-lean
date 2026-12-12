module

public import DiskCovering.N30.Lower.B18.K10.Bare.Regular
public import DiskCovering.N30.Lower.B18.K10.Ears.RealEdges
meta import DiskCovering.N30.Lower.B18.K10.Bare.Regular
meta import DiskCovering.N30.Lower.B18.K10.Ears.RealEdges

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain
open Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps Classification.ShortSeparator Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry B15.PositiveCells.ShellFan Ears.B18Actual.TenEarRealEdges
open scoped BigOperators

set_option maxRecDepth 250000 in
theorem book : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.tree 7.2 1.415 55 DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.root=true:=by native_decide

noncomputable section
variable {n : Nat} (D : RadialStrictVoronoiCover n radius)
def gain (i : Fin D.B) := edgeCross D i/(2*upperRadius^2)-amount D i-7.2*edgeTurn D i+1.415

theorem nonnegative (i : Fin D.B) : 0≤gain D i:=by
  have paid:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareRegular.original D i book
  have cost:=Ears.B18Actual.TenEarRealEdges.priced D i
  dsimp only [gain,Ears.B18Actual.TenEarRealEdges.earned,Ears.B18Actual.TenEarOriginal.flux] at *
  norm_num only [Rat.cast_ofScientific] at paid
  linarith only [paid,cost]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "V" => M.diagram

theorem ordinary (zero : ears V=0) (s : Fin P.size) (j : Fin (width M P whole s)) :
    jump M P whole s j=1 ∧ face V (left M P whole s j)=atom M P whole s j:=by
  rcases jump_shape M P whole (by omega : ears V≤1) s j with ⟨one,_,eq⟩|⟨two,_,_⟩
  · exact ⟨one,eq⟩
  · have n:=Planar.B18Actual.RunGeometry.ear_count M P whole (by omega : ears V≤1)
    have empty:Planar.B18Actual.RunGeometry.marked M P whole=∅:=Finset.card_eq_zero.mp (n.trans zero)
    have on:(⟨s,j⟩:Port M P whole)∈Planar.B18Actual.RunGeometry.marked M P whole:=by simp [Planar.B18Actual.RunGeometry.marked,two]
    rw [empty] at on
    exact False.elim (Finset.notMem_empty _ on)

def edges (zero : ears V=0) : Port M P whole ≃ Fin M.diagram.B:=by
  let l:=fun p:Port M P whole=>left M P whole p.1 p.2
  let F:=entries M P whole
  have value (p : Port M P whole) : face V (l p)=(F p).val:=(ordinary M P whole zero p.1 p.2).2
  apply Equiv.ofBijective l
  constructor
  · intro p q eq
    exact F.injective (Subtype.ext ((value p).symm.trans ((congrArg (face V) eq).trans (value q))))
  · intro i
    have img:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear_span V (mixed_span M P whole (by omega : ears V≤1)) zero
    have on : face V i∈layer V (Q V) 1:=img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨p,hp⟩:=F.surjective ⟨face V i,on⟩
    exact ⟨p,(Classification.ThreeEdge.no_ears_injective V zero) ((value p).trans (congrArg Subtype.val hp))⟩

def receipt (s : Fin P.size) := ∑j : Fin (width M P whole s),gain V (left M P whole s j)

theorem inner (hb : M.diagram.B=18) (zero : ears V=0) :
    (7.2+0.45)*(2*Real.pi)-18*1.415+∑s,receipt M P whole s≤
      (∑f∈layer V (Q V) 3,area f upperRadius)+
      ∑f∈layer V (Q V) 2,(area f upperRadius-0.45*sector V (Finset.univ\Q V) f):=by
  have sites:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear_span V (mixed_span M P whole (by omega : ears V≤1)) zero
  have pay (i : Fin M.diagram.B) : amount V i=bill V (face V i):=by
    have mem : face V i∈layer V (Q V) 1:=sites ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    simp only [amount,ite_eq_left mem]
  have sub:(∑i,amount V i)=∑f∈layer V (Q V) 1,bill V f:=by
    simp_rw [pay]
    rw [←sites,Finset.sum_image (Classification.ThreeEdge.no_ears_injective V zero).injOn]
  have total:(∑s,receipt M P whole s)=∑i,gain V i:=by
    unfold receipt
    have hsig : (∑ s, ∑ j : Fin (width M P whole s), gain V (left M P whole s j)) =
        ∑ p : Port M P whole, gain V (left M P whole p.1 p.2) :=
      (Fintype.sum_sigma (fun p : Port M P whole => gain V (left M P whole p.1 p.2))).symm
    rw [hsig]
    exact (edges M P whole zero).sum_comp (gain V)
  have flux:=Classification.B17Profile.SeventeenProfile.flux M P whole
  dsimp only at flux
  rw [whole] at flux
  have faces:=Classification.B17Profile.Outer.SeventeenProfile.layers V (fun f=>area f upperRadius)
  rw [show layer V (Q V) 0=∅ from Finset.card_eq_zero.mp zero,Finset.sum_empty,zero_add,Classification.B17Profile.Outer.SeventeenProfile.total] at faces
  rw [total]
  simp only [gain,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,
    full_turns,sub,Finset.sum_const,Finset.card_univ,Fintype.card_fin,hb,nsmul_eq_mul,
    Nat.cast_ofNat,Ears.B18Actual.TenEarRealEdges.bill] at *
  dsimp only [Classification.OwnerAreaBudget.flux] at faces
  dsimp only [edgeCross]
  linarith only [faces,flux]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBarePlain
