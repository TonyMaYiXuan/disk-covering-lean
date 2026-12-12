module

public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare
public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.Bare.Zero10BareTail
meta import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Ten.Bare.Zero10BareTail

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBalanced
open Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroTailTree
open B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def replay (m : Fin 1976) : List (List Nat)→List Tree→Bool
  | [],[]=>true
  | w::ws,t::ts=>physicalCheck m w t && replay m ws ts
  | _,_=>false

def residual (m : Fin 1976) :=
  if (Certificates.Ten.Bare.Zero10BareBank.entries m.val).isEmpty then [] else DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare.remaining m

theorem mem_residual {m : Fin 1976} {v : List Nat} (h : v∈DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare.remaining m) :
    v∈residual m:=by
  cases eq : Certificates.Ten.Bare.Zero10BareBank.entries m.val with
  | nil=>
    unfold DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare.remaining at h
    rw [eq] at h
    cases ws:DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare.words m <;> simp [ws,Model.ZeroBareRemaining.live] at h
  | cons x xs=>simpa [residual,eq] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
private theorem checked : ∀m : Fin 1976,replay m (residual m) (Certificates.Ten.Bare.Zero10BareTail.bank m.val)=true:=by
  native_decide

private theorem pays (m : Fin 1976) {v : List Nat} (ws : List (List Nat)) (trees : List Tree)
    (ok : replay m ws trees=true) (mem : v∈ws) : ∃t,physicalCheck m v t=true:=by
  induction ws generalizing trees with
  | nil=>simp at mem
  | cons w ws ih=>
    cases trees with
    | nil=>simp [replay] at ok
    | cons t ts=>
      obtain ⟨first,tail⟩:=Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with eq|later
      · exact ⟨t,eq.symm ▸ first⟩
      · exact ih ts tail later

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (threeCount : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)

include hm in
theorem excluded (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    {m : Fin 1976} {f : Whole.Ten.TenContours.Frame} {w : Code 10}
    (K : Whole.Ten.TenLowMount.Installation M P hk threeCount hb whole m f w) (bound : ∀i,advance w i≤2) : False:=by
  obtain ⟨v,hv,eq⟩:=DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBare.physical M P hk threeCount hm hb whole S none K bound
  obtain ⟨t,yes⟩:=pays m _ _ (checked m) (mem_residual hv)
  exact DiskCovering.N30.Lower.B17.Unmarked.ZeroTailTree.physical M P hk threeCount hm hb whole (eq.symm ▸ K) S none t yes

include hm in
theorem three (S : Classification.OriginalShape.Shape M P) (none : ears M.diagram=0)
    {m : Fin 1976} {f : Whole.Ten.TenContours.Frame} {w : Code 10}
    (K : Whole.Ten.TenLowMount.Installation M P hk threeCount hb whole m f w) : ∃i,advance w i=3:=by
  by_contra missing
  apply excluded M P hk threeCount hm hb whole S none K
  intro i
  have lt:=(w.step i).isLt
  have ne:advance w i≠3:=fun e=>missing ⟨i,e⟩
  change (w.step i).val≠3 at ne
  change (w.step i).val≤2
  omega

end
end DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenBalanced
