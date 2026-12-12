module

public import DiskCovering.N29.Lower.Classification.NinePairPrice
meta import DiskCovering.N29.Lower.Classification.NinePairPrice

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.NinePair
open DiskCovering.N29.Lower.Classification.EightPrice
/- Source the offline certificate generator, SHA256 3695d75511169bcb1bf48857bdd1c9cf799425fdcd7957a4cb49ddb2eb6772b2 -/
def tariff0 : Tariff := ⟨107/500,89/100,0,93/200,0⟩
theorem one0 : run tariff0.single vDomain dDomain 24=true := by native_decide
def tariff1 : Tariff := ⟨1/5,209/200,107/250,147/250,493/1000⟩
theorem one1 : run tariff1.single vDomain dDomain 24=true := by native_decide
theorem two1 : pairRun tariff1 vDomain dDomain 24=true := by native_decide
def tariff2 : Tariff := ⟨87/500,153/100,127/125,249/250,161/200⟩
theorem one2 : run tariff2.single vDomain dDomain 24=true := by native_decide
theorem two2 : pairRun tariff2 vDomain dDomain 24=true := by native_decide
end DiskCovering.N29.Lower.Classification.NinePair
