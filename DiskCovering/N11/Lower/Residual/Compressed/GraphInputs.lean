module

public import DiskCovering.N11.Lower.Residual.Compressed.Data

@[expose] public section

/-! Graph-only runtime views. The projection theorems retain the original
actual input; the evaluator need not construct unrelated polynomial tables. -/
namespace DiskCovering.N11.ResidualCompressedGraphInputs11
open ResidualCompressed11 ResidualCompressedData11
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def ordinary9 (k : Fin 21) : GraphCertificate 9 := ![graph9_0,graph9_1,graph9_2,graph9_3,graph9_4,graph9_5,graph9_6,graph9_7,graph9_8,graph9_9,graph9_10,graph9_11,graph9_12,graph9_13,graph9_14,graph9_15,graph9_16,graph9_17,graph9_18,graph9_19,graph9_20] k

def ordinary10 (k : Fin 17) : GraphCertificate 10 := ![graph10_0,graph10_1,graph10_2,graph10_3,graph10_4,graph10_5,graph10_6,graph10_7,graph10_8,graph10_9,graph10_10,graph10_11,graph10_12,graph10_13,graph10_14,graph10_15,graph10_16] k

theorem ordinary9_binding (k : Fin 21) :
    ordinary9 k = (actual.ordinary9 k).graph := by
  fin_cases k <;> rfl

theorem ordinary10_binding (k : Fin 17) :
    ordinary10 k = (actual.ordinary10 k).graph := by
  fin_cases k <;> rfl

def checkArithmeticFor (g9 : Fin 21 → GraphCertificate 9)
    (g10 : Fin 17 → GraphCertificate 10) (wheel : GraphCertificate 10) : Bool :=
  decide (∀ k, checkGraph (g9 k) = true) &&
  decide (∀ k, checkGraph (g10 k) = true) && checkGraph wheel

def checkBindingsFor (g9 : Fin 21 → GraphCertificate 9)
    (g10 : Fin 17 → GraphCertificate 10) (wheel : GraphCertificate 10) : Bool :=
  decide (∀ k : Fin 33, checkBinding
    (ResidualGeometry.actualCases ⟨k.val+4, by omega⟩)
    (g9 (ordinary9Ref k)) = true) &&
  decide (∀ k : Fin 17, checkBinding
    (ResidualGeometry.actualCases ⟨k.val+37, by omega⟩)
    (g10 k) = true) &&
  checkBinding (ResidualGeometry.actualCases 0) wheel

/-- All 39 graph/Gram checks, separately observable from source-slot binding. -/
def checkArithmetic : Bool :=
  checkArithmeticFor ordinary9 ordinary10 wheelGraph

/-- The original 51-slot identities, with precisely the same case records. -/
def checkBindings : Bool :=
  checkBindingsFor ordinary9 ordinary10 wheelGraph

private theorem six_checks_assoc (a b c d e f : Bool) :
    ((a && b && c) && (d && e && f)) = (a && b && c && d && e && f) := by
  simp only [Bool.and_assoc]

private theorem check_binding_for (cert : Certificate)
    (g9 : Fin 21 → GraphCertificate 9) (g10 : Fin 17 → GraphCertificate 10)
    (wheel : GraphCertificate 10)
    (h9 : g9 = fun k => (cert.ordinary9 k).graph)
    (h10 : g10 = fun k => (cert.ordinary10 k).graph)
    (hwheel : wheel = cert.wheelGraph) :
    (checkArithmeticFor g9 g10 wheel && checkBindingsFor g9 g10 wheel) =
      checkActualGraphs cert := by
  subst g9
  subst g10
  subst wheel
  unfold checkArithmeticFor checkBindingsFor checkActualGraphs
  dsimp only
  with_reducible apply six_checks_assoc

theorem check_binding :
    (checkArithmetic && checkBindings) = checkActualGraphs actual := by
  unfold checkArithmetic checkBindings
  exact check_binding_for actual ordinary9 ordinary10 wheelGraph
    (funext ordinary9_binding) (funext ordinary10_binding) rfl

end DiskCovering.N11.ResidualCompressedGraphInputs11
