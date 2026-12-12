module

public import DiskCovering.N14.Lower.Classification.Constants
meta import DiskCovering.N14.Lower.Classification.Constants

@[expose] public section
/-! Actual fixed endpoints of the two wide intervals in the three-witness
Fan5 exclusion.  Every enclosure is checked by the shared 25-term Taylor
checker.  No value of D is evaluated at the external upper endpoint H1. -/
namespace DiskCovering.N14.Lower.Classification.Fan5Input
def angle : Fin 5 → ℚ := ![2309/5000,467/1000,293/625,
  1-467/1000-4*responsibilityCapRat,1-293/625-4*responsibilityCapRat]
def sinLo : Fin 5 → ℚ := ![(15512618400545778520323 / 15625000000000000000000), (19892616239828647037193 / 20000000000000000000000), (199040022178186681895697 / 200000000000000000000000), (158149077318091387238191 / 500000000000000000000000), (31092858105771092144559 / 100000000000000000000000)]
def sinHi : Fin 5 → ℚ := ![(992807577634929825307291 / 1000000000000000000000000), (994630811991432351866321 / 1000000000000000000000000), (497600055445466704742587 / 500000000000000000000000), (316298154636182774479407 / 1000000000000000000000000), (155464290528855460724299 / 500000000000000000000000)]
def cosLo : Fin 5 → ℚ := ![(59860491542132336022527 / 500000000000000000000000), (103486945250422527128529 / 1000000000000000000000000), (1194590037471332417 / 12207031250000000000), (189731966455180705191739 / 200000000000000000000000), (14850519981504160066517 / 15625000000000000000000)]
def cosHi : Fin 5 → ℚ := ![(119720983084264672051673 / 1000000000000000000000000), (129358681563028158919 / 1250000000000000000000), (97860815869651551607329 / 1000000000000000000000000), (23716495806897588149043 / 25000000000000000000000), (190086655763253248852019 / 200000000000000000000000)]
def rootUpper : Fin 5 → ℚ := ![(17320508075688773 / 10000000000000000), (562467442008827 / 10000000000000000), (136910624486423 / 5000000000000000), (1000080993659713 / 10000000000000000), (578134068501569 / 5000000000000000)]

def check : Bool := decide (
  (∀ i, 0 ≤ angle i ∧ angle i ≤ 1/2 ∧
    Exact.Interval.RationalTrig.checkSinTurn (angle i/2) (sinLo i) (sinHi i)=true ∧
    Exact.Interval.RationalTrig.checkCosTurn (angle i/2) (cosLo i) (cosHi i)=true) ∧
  (∀ i, 0 < rootUpper i) ∧ 3 ≤ (rootUpper 0)^2 ∧
  (∀ j : Fin 2, radiusMajorantRat < sinLo ⟨j.val,by omega⟩ ∧
    sinHi ⟨j.val,by omega⟩ < 3*radiusMajorantRat ∧
    4*radiusMajorantRat^2-(sinLo ⟨j.val,by omega⟩-radiusMajorantRat)^2 ≤
      (rootUpper ⟨j.val+1,by omega⟩)^2) ∧
  (∀ j : Fin 2, 0 < angle ⟨j.val+3,by omega⟩ ∧
    0 ≤ sinLo ⟨j.val+3,by omega⟩ ∧
    sinHi ⟨j.val+3,by omega⟩ < radiusMajorantRat ∧
    radiusMajorantRat^2-(sinLo ⟨j.val+3,by omega⟩)^2 ≤
      (rootUpper ⟨j.val+3,by omega⟩)^2) ∧
  99/100 < sinLo 0 ∧ cosHi 0 < 1/8 ∧ 19/200 < cosLo 2 ∧
  rootUpper 1 < 3/50 ∧
  rootUpper 0*radiusMajorantRat-cosLo 0+rootUpper 1 < 64/125 ∧
  rootUpper 0*radiusMajorantRat-cosLo 1+rootUpper 2 < 499/1000 ∧
  129/250 < cosLo 3-rootUpper 3-radiusMajorantRat ∧
  503/1000 < cosLo 4-rootUpper 4-radiusMajorantRat)

theorem check_true : check=true := by native_decide

theorem trig (i : Fin 5) :
    (sinLo i : ℝ) ≤ Real.sin (Real.pi*(angle i : ℝ)) ∧
    Real.sin (Real.pi*(angle i : ℝ)) ≤ (sinHi i : ℝ) ∧
    (cosLo i : ℝ) ≤ Real.cos (Real.pi*(angle i : ℝ)) ∧
    Real.cos (Real.pi*(angle i : ℝ)) ≤ (cosHi i : ℝ) := by
  have h := (of_decide_eq_true check_true).1 i
  have hs := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ h.2.2.1
  have hc := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ h.2.2.2
  have he : 2*Real.pi*((angle i/2 : ℚ) : ℝ)=Real.pi*(angle i : ℝ) := by
    push_cast
    ring
  rw [he] at hs hc
  exact ⟨hs.1,hs.2,hc.1,hc.2⟩

end DiskCovering.N14.Lower.Classification.Fan5Input
