module

public import DiskCovering.N30.Lower.B17.Curvature.CurvatureMass
meta import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxChart
meta import DiskCovering.N30.Lower.B17.Curvature.CurvatureMass

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvatureIncidence
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DeepGeometry.Flux.DeepFlux Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord DiskCovering.N30.Lower.B17.Curvature.CurvatureMass

def internal (m:Fin 1038) (i:Fin 13):Nat:=
  ((tiles m).filter (fun t=>FullStars.FullStarCoreLedger.lift i∈t)).card
def supplied (w:Code) (i:Fin 13):Nat:=
  match Unmarked.ZeroTaxOriginal.decode i with
  | .inl j=>widthAt w j
  | .inr _=>0
def baseline (m:Fin 1038) (i:Fin 13):Nat:=
  let v:=Unmarked.ZeroTaxOriginal.decode i
  (base m).inner v+(match v with | .inl _=>1 | .inr _=>0)
def countSides (t:Tile):Nat:=((Finset.univ:Finset Rim).filter
  (fun j=>shellIndex j∈t ∧ shellIndex (j+1)∈t)).card

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
theorem named:∀m:Fin 664,let b:=Unmarked.Eleven.ZeroElevenBase.native m
    (innerFaces b).card=13 ∧ collarFaces.card=11 ∧ (∑t∈innerFaces b,countSides t)=11 ∧
    (∀i:Fin 13,internal b i=baseline b i) ∧ (∑i:Fin 13,baseline b i)=61:=by native_decide

theorem degree_split (m:Fin 1038) (w:Code) (i:Fin 13):
    Whole.Eleven.ElevenWord.degree m w (Unmarked.ZeroTaxOriginal.decode i)=baseline m i+supplied w i:=by
  cases v:Unmarked.ZeroTaxOriginal.decode i <;> simp only [Whole.Eleven.ElevenWord.degree,baseline,supplied,v] <;> omega

theorem sum_supplied (w:Code):(∑i:Fin 13,supplied w i)=∑j:Rim,widthAt w j:=by
  let e:Fin 13≃Vertex:=(finSumFinEquiv (m:=11) (n:=2)).symm
  have same:∀i:Fin 13,Unmarked.ZeroTaxOriginal.decode i=e i:=by decide +kernel
  let W:Vertex→Nat:=Sum.elim (widthAt w) (fun _=>0)
  have direct:∀ i,supplied w i=W (e i):=by
    intro i
    cases h:Unmarked.ZeroTaxOriginal.decode i <;> simp only [supplied,←same,h,W,Sum.elim_inl,Sum.elim_inr]
  simp only [direct,Equiv.sum_comp e W,Fintype.sum_sum_type,W,Sum.elim_inl,Sum.elim_inr,Finset.sum_const_zero,add_zero]

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D"=>M.diagram

/-- The actual ear removes one mixed outer face from the seventeen original steps. -/
theorem width_count (w:Code) (H:Synchronized M P hk p whole w) (one:ears D=1):
    (∑j:Rim,widthAt w j)=16:=by
  have f:=H.flag.trans one
  have has:∃z,w.ear=some z:=by cases h:w.ear <;> simp_all
  obtain ⟨⟨a,b⟩,hit⟩:=has
  have pos:= (H.location a b hit).1
  have split (j:Rim):advance w j=widthAt w j+(if j=a then 1 else 0):=by
    by_cases e:j=a
    · subst j;simp only [widthAt,fee,hit,ite_true];omega
    · simp only [widthAt,fee,hit,ite_eq_right e,Nat.sub_zero,add_zero]
  have n:=H.total
  simp only [split,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at n
  omega

theorem total_degree (w:Code) (H:Synchronized M P hk p whole w) (one:ears D=1) (lim:p.model.val<664):
    (∑i:Fin 13,Whole.Eleven.ElevenWord.degree p.model w (Unmarked.ZeroTaxOriginal.decode i))=77:=by
  have here:=named ⟨p.model.val,lim⟩
  rw [show Unmarked.Eleven.ZeroElevenBase.native ⟨p.model.val,lim⟩=p.model from Fin.ext rfl] at here
  simp only [degree_split,Finset.sum_add_distrib,here.2.2.2.2,sum_supplied,width_count M P hk p whole w H one]

end
end DiskCovering.N30.Lower.B17.Curvature.CurvatureIncidence
