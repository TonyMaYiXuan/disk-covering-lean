module

public import DiskCovering.N22.Lower.Residual.MarkedPointCertificate
meta import DiskCovering.N22.Lower.Residual.MarkedPointCertificate
meta import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacity
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedPointCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityMarkedTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityPointCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityProfile
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadial
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityTangent
meta import DiskCovering.Exact.Interval.Interval
meta import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.Exact.Interval.IntervalHorner
meta import DiskCovering.Exact.Interval.RationalTrigBounds
meta import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.N22.Lower.Residual.ScalarBudget
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate

@[expose] public section

/-! The five actual top-radius J/M scalar-line rows.
The embedded F record is used only for the same-reference radial and
arcsine enclosures; its auxiliary intercept 1 is itself checked. -/

namespace DiskCovering.N22.Residual.MarkedLines

open MarkedPointCertificate

def mark7_J_base : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (16262781 / 1000000000)
    price := 0
    intercept := 1
    cosRef := ⟨(9986951370340031 / 10000000000000000), (4993475685170017 / 5000000000000000)⟩
    sinRef := ⟨(255344045585241 / 5000000000000000), (102137618234097 / 2000000000000000)⟩
    rootRadial := ⟨(2480489440502247 / 10000000000000000), (2480489440502251 / 10000000000000000)⟩
    rootOuter := ⟨(1690394485259167 / 1000000000000000), (3380788970518341 / 2000000000000000)⟩
    valueHi := (850211682882657 / 5000000000000000)
    sinValue := ⟨(5091558936192089 / 10000000000000000), (1272889734048023 / 2500000000000000)⟩ }

def mark7_J_certificate : Certificate :=
  { double := false
    base := mark7_J_base
    price := (9 / 10)
    intercept := (64943 / 500000)
    acosHi := (302282548701721 / 5000000000000000)
    cosValue := ⟨(4910087521998681 / 5000000000000000), (1964035008799473 / 2000000000000000)⟩
    acosRoot := ⟨(1887898859879577 / 10000000000000000), (471974714969913 / 2500000000000000)⟩ }

theorem mark7_J_check : check mark7_J_certificate = true := by native_decide

theorem mark7_J : CapacityLine .markedSingle (9 / 10) (64943 / 500000) := by
  simpa [mark7_J_certificate] using check_sound mark7_J_certificate mark7_J_check

def mark6same_M_base : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (12415999 / 1000000000)
    price := 0
    intercept := 1
    cosRef := ⟨(99923936199129 / 100000000000000), (9992393619912903 / 10000000000000000)⟩
    sinRef := ⟨(19498060462771 / 500000000000000), (389961209255423 / 10000000000000000)⟩
    rootRadial := ⟨(2502311021072831 / 10000000000000000), (1251155510536417 / 5000000000000000)⟩
    rootOuter := ⟨(673150217863183 / 400000000000000), (3365751089315921 / 2000000000000000)⟩
    valueHi := (170664839092219 / 1000000000000000)
    sinValue := ⟨(2554190480219487 / 5000000000000000), (5108380960438977 / 10000000000000000)⟩ }

def mark6same_M_certificate : Certificate :=
  { double := true
    base := mark6same_M_base
    price := (16 / 25)
    intercept := (1061777 / 5000000)
    acosHi := (11794525775179 / 312500000000000)
    cosValue := ⟨(1985957262084519 / 2000000000000000), (4964893155211299 / 5000000000000000)⟩
    acosRoot := ⟨(1182938641380029 / 10000000000000000), (1182938641380099 / 10000000000000000)⟩ }

theorem mark6same_M_check : check mark6same_M_certificate = true := by native_decide

theorem mark6same_M : CapacityLine .markedDouble (16 / 25) (1061777 / 5000000) := by
  simpa [mark6same_M_certificate] using check_sound mark6same_M_certificate mark6same_M_check

def mark6different_J_base : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (14225599 / 1000000000)
    price := 0
    intercept := 1
    cosRef := ⟨(15984024348737 / 16000000000000), (2497503804490157 / 2500000000000000)⟩
    sinRef := ⟨(446761619787427 / 10000000000000000), (44676161978743 / 1000000000000000)⟩
    rootRadial := ⟨(1246398235516183 / 5000000000000000), (2492796471032369 / 10000000000000000)⟩
    rootOuter := ⟨(16861524692790003 / 10000000000000000), (16861524692790033 / 10000000000000000)⟩
    valueHi := (1703930334341819 / 10000000000000000)
    sinValue := ⟨(1275259573676587 / 2500000000000000), (5101038294706351 / 10000000000000000)⟩ }

def mark6different_J_certificate : Certificate :=
  { double := false
    base := mark6different_J_base
    price := (3 / 4)
    intercept := (318989 / 2500000)
    acosHi := (634597428724887 / 10000000000000000)
    cosValue := ⟨(1960385204405193 / 2000000000000000), (612620376376623 / 625000000000000)⟩
    acosRoot := ⟨(99023308602167 / 500000000000000), (990233086021701 / 5000000000000000)⟩ }

theorem mark6different_J_check : check mark6different_J_certificate = true := by native_decide

theorem mark6different_J : CapacityLine .markedSingle (3 / 4) (318989 / 2500000) := by
  simpa [mark6different_J_certificate] using check_sound mark6different_J_certificate mark6different_J_check

def mark13_M_base : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (5507 / 200000)
    price := 0
    intercept := 1
    cosRef := ⟨(9962608827889223 / 10000000000000000), (4981304413944613 / 5000000000000000)⟩
    sinRef := ⟨(431979554627211 / 5000000000000000), (34558364370177 / 400000000000000)⟩
    rootRadial := ⟨(595147295236797 / 2500000000000000), (2380589180947193 / 10000000000000000)⟩
    rootOuter := ⟨(17249689385138127 / 10000000000000000), (17249689385138167 / 10000000000000000)⟩
    valueHi := (1672319567927863 / 10000000000000000)
    sinValue := ⟨(626921493791973 / 1250000000000000), (5015371950335787 / 10000000000000000)⟩ }

def mark13_M_certificate : Certificate :=
  { double := true
    base := mark13_M_base
    price := 4
    intercept := (2912159 / 10000000)
    acosHi := (14382418992351 / 1000000000000000)
    cosValue := ⟨(9989793901983501 / 10000000000000000), (624362118873969 / 625000000000000)⟩
    acosRoot := ⟨(451683291549141 / 10000000000000000), (451683291549377 / 10000000000000000)⟩ }

theorem mark13_M_check : check mark13_M_certificate = true := by native_decide

theorem mark13_M : CapacityLine .markedDouble 4 (2912159 / 10000000) := by
  simpa [mark13_M_certificate] using check_sound mark13_M_certificate mark13_M_check

def mark14_J_base : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (23525503 / 1000000000)
    price := 0
    intercept := 1
    cosRef := ⟨(9972700802009123 / 10000000000000000), (4986350401004563 / 5000000000000000)⟩
    sinRef := ⟨(369201406283399 / 5000000000000000), (738402812566801 / 10000000000000000)⟩
    rootRadial := ⟨(484495262197679 / 2000000000000000), (2422476310988399 / 10000000000000000)⟩
    rootOuter := ⟨(855220771694703 / 500000000000000), (3420883086778819 / 2000000000000000)⟩
    valueHi := (1684025025926711 / 10000000000000000)
    sinValue := ⟨(315447018230101 / 625000000000000), (5047152291681619 / 10000000000000000)⟩ }

def mark14_J_certificate : Certificate :=
  { double := false
    base := mark14_J_base
    price := (9 / 5)
    intercept := (741597 / 5000000)
    acosHi := (54430462887159 / 1250000000000000)
    cosValue := ⟨(9906576443642043 / 10000000000000000), (4953288221821023 / 5000000000000000)⟩
    acosRoot := ⟨(1363724006605213 / 10000000000000000), (340931001651329 / 2500000000000000)⟩ }

theorem mark14_J_check : check mark14_J_certificate = true := by native_decide

theorem mark14_J : CapacityLine .markedSingle (9 / 5) (741597 / 5000000) := by
  simpa [mark14_J_certificate] using check_sound mark14_J_certificate mark14_J_check

end DiskCovering.N22.Residual.MarkedLines
