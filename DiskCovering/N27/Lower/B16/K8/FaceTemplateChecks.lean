module

public import DiskCovering.N27.Lower.B16.K8.FaceTemplateData
meta import DiskCovering.N27.Lower.B16.K8.FaceTemplateData

@[expose] public section

/-! Ground checks over sixteen owners, eight shells and their explicit triangle templates. -/
namespace DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates
open DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData DiskCovering.N27.Lower.B16.K8.Classification.B16EightCentralGrammar DiskCovering.N27.Lower.Residual

theorem edge_owner_owner (i j : Fin 16) :
    edge (owner i) (owner j)=true ↔ ownerNext i=j ∨ ownerNext j=i := by
  have h : ∀ i j : Fin 16,
    edge (owner i) (owner j)=true ↔ ownerNext i=j ∨ ownerNext j=i := by native_decide
  exact h i j

theorem edge_owner_shell (i : Fin 16) (j : Fin 8) : edge (owner i) (shell j)=true := by
  have h : ∀ i : Fin 16, ∀ j : Fin 8, edge (owner i) (shell j)=true := by native_decide
  exact h i j

theorem edge_shell_shell (i j : Fin 8) :
    edge (shell i) (shell j)=true ↔ next i=j ∨ next j=i := by
  have h : ∀ i j : Fin 8,
    edge (shell i) (shell j)=true ↔ next i=j ∨ next j=i := by native_decide
  exact h i j

theorem edge_shell_deep (i : Fin 8) (j : Fin 3) : edge (shell i) (deep j)=true := by
  have h : ∀ i : Fin 8, ∀ j : Fin 3, edge (shell i) (deep j)=true := by native_decide
  exact h i j

theorem edge_deep_deep (i j : Fin 3) (hij : i≠j) : edge (deep i) (deep j)=true := by
  have h : ∀ i j : Fin 3, i≠j → edge (deep i) (deep j)=true := by native_decide
  exact h i j hij

theorem edge_comm (a b : Fin 27) : edge a b=edge b a := by
  have h : ∀ a b : Fin 27, edge a b=edge b a := by native_decide
  exact h a b

theorem classify_checked : classifyCheck=true := by native_decide

theorem fan_touch (s : Fin 8) (i : Fin 16) (j : Fin 8) :
    (templates s).filter (touch (owner i) (shell j))=
      (known s).filter (touch (owner i) (shell j)) ∪ {fan (ownerPrev i) j,fan i j} := by
  have h : ∀ s : Fin 8, ∀ i : Fin 16, ∀ j : Fin 8,
    (templates s).filter (touch (owner i) (shell j))=
      (known s).filter (touch (owner i) (shell j)) ∪ {fan (ownerPrev i) j,fan i j} := by
    native_decide
  exact h s i j

theorem fanLocal_card (s : Fin 8) (i : Fin 16) (j : Fin 8) (before after : Bool) :
    (fanLocal s i j before after).card=bit before+bit after+
      (if DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support (prev j)=i then 1 else 0)+
      (if DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j=i then 1 else 0) := by
  have h : ∀ s : Fin 8, ∀ i : Fin 16, ∀ j : Fin 8, ∀ before after : Bool,
    (fanLocal s i j before after).card=bit before+bit after+
      (if DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support (prev j)=i then 1 else 0)+
      (if DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData.support j=i then 1 else 0) := by native_decide
  exact h s i j before after

theorem block_filter (s : Fin 8) : (templates s).filter inBlock=coreCandidates s := by
  have h : ∀ s : Fin 8, (templates s).filter inBlock=coreCandidates s := by native_decide
  exact h s

theorem deepMembersChecked : ∀ s : Fin 8, ∀ d : Fin 3,
    (templates s).checkAll (fun f => decide (deep d ∈ f → inBlock f)) = true := by
  native_decide

end DiskCovering.N27.Lower.B16.K8.Classification.B16EightFaceTemplates
