module

public import DiskCovering.N22.Lower.Residual.MarkedLines
public import DiskCovering.N22.Lower.Residual.MarkedRepeated
meta import DiskCovering.N22.Lower.Residual.MarkedLines
meta import DiskCovering.N22.Lower.Residual.MarkedRepeated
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
meta import DiskCovering.N22.Lower.Residual.IncidentOwnerBound
meta import DiskCovering.N22.Lower.Residual.MarkedPointCertificate
meta import DiskCovering.N22.Lower.Residual.ScalarBudget
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate

@[expose] public section

/-! Actual references and prices for the D2 and D4 closure bounds.
The intercepts are slightly enlarged outward rational bounds, verified by
the same pure point checker. The final budgets below use these exact values. -/

namespace DiskCovering.N22.Residual.D2D4Lines

def d2_p4_F_certificate : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (4036110115013 / 50000000000000)
    price := 4
    intercept := (444318949 / 1000000000)
    cosRef := ⟨(2420041061777839 / 2500000000000000), (9680164247111359 / 10000000000000000)⟩
    sinRef := ⟨(501773660087773 / 2000000000000000), (627217075109717 / 2500000000000000)⟩
    rootRadial := ⟨(172634036301867 / 5000000000000000), (172634036301879 / 5000000000000000)⟩
    rootOuter := ⟨(24929292953168657 / 10000000000000000), (997171718126751 / 400000000000000)⟩
    valueHi := (1214301382034581 / 10000000000000000)
    sinValue := ⟨(930745566839429 / 2500000000000000), (3722982267357719 / 10000000000000000)⟩ }

theorem d2_p4_F_check : ScalarPointCertificate.check d2_p4_F_certificate = true := by native_decide

theorem d2_p4_F : CapacityLine .single 4 (444318949 / 1000000000) := by
  simpa [d2_p4_F_certificate] using
    ScalarPointCertificate.check_sound d2_p4_F_certificate d2_p4_F_check

def d2_p4_G_certificate : ScalarPointCertificate.Certificate :=
  { repeated := true
    reference := (8041555508613 / 100000000000000)
    price := 4
    intercept := (505542981 / 1000000000)
    cosRef := ⟨(4841288349896349 / 5000000000000000), (9682576699792701 / 10000000000000000)⟩
    sinRef := ⟨(1249770824254541 / 5000000000000000), (499908329701817 / 2000000000000000)⟩
    rootRadial := ⟨(203667460750973 / 5000000000000000), (25458432593873 / 625000000000000)⟩
    rootOuter := ⟨(15340825791453251 / 5000000000000000), (30681651582906623 / 10000000000000000)⟩
    valueHi := (367761512061083 / 2000000000000000)
    sinValue := ⟨(2730402785078563 / 5000000000000000), (5460805570157129 / 10000000000000000)⟩ }

theorem d2_p4_G_check : ScalarPointCertificate.check d2_p4_G_certificate = true := by native_decide

theorem d2_p4_G : CapacityLine .repeated 4 (505542981 / 1000000000) := by
  simpa [d2_p4_G_certificate] using
    ScalarPointCertificate.check_sound d2_p4_G_certificate d2_p4_G_check

def d2_p4_M_base : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (688356113629 / 25000000000000)
    price := 0
    intercept := 1
    cosRef := ⟨(4981305439161213 / 5000000000000000), (9962610878322429 / 10000000000000000)⟩
    sinRef := ⟨(215983866169969 / 2500000000000000), (863935464679879 / 10000000000000000)⟩
    rootRadial := ⟨(95223910474417 / 400000000000000), (2380597761860429 / 10000000000000000)⟩
    rootOuter := ⟨(3449931915757349 / 2000000000000000), (862482978939339 / 500000000000000)⟩
    valueHi := (836160977225913 / 5000000000000000)
    sinValue := ⟨(5015378436680173 / 10000000000000000), (313461152292511 / 625000000000000)⟩ }

def d2_p4_M_certificate : MarkedPointCertificate.Certificate :=
  { double := true
    base := d2_p4_M_base
    price := 4
    intercept := (58237819 / 200000000)
    acosHi := (143854411782583 / 10000000000000000)
    cosValue := ⟨(624361850814787 / 625000000000000), (1997957922607319 / 2000000000000000)⟩
    acosRoot := ⟨(56472267424711 / 1250000000000000), (90355627879579 / 2000000000000000)⟩ }

theorem d2_p4_M_check : MarkedPointCertificate.check d2_p4_M_certificate = true := by native_decide

theorem d2_p4_M : CapacityLine .markedDouble 4 (58237819 / 200000000) := by
  simpa [d2_p4_M_certificate] using
    MarkedPointCertificate.check_sound d2_p4_M_certificate d2_p4_M_check

def d2_p3_F_certificate : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (8006379791959 / 100000000000000)
    price := 3
    intercept := (363876137 / 1000000000)
    cosRef := ⟨(9685332974876911 / 10000000000000000), (4842666487438457 / 5000000000000000)⟩
    sinRef := ⟨(497768024917709 / 2000000000000000), (622210031147137 / 2500000000000000)⟩
    rootRadial := ⟨(117075036073177 / 2500000000000000), (468300144292727 / 10000000000000000)⟩
    rootOuter := ⟨(6106782900745197 / 2500000000000000), (4885426320596177 / 2000000000000000)⟩
    valueHi := (1236847400326623 / 10000000000000000)
    sinValue := ⟨(236789184949307 / 625000000000000), (757725391837783 / 2000000000000000)⟩ }

theorem d2_p3_F_check : ScalarPointCertificate.check d2_p3_F_certificate = true := by native_decide

theorem d2_p3_F : CapacityLine .single 3 (363876137 / 1000000000) := by
  simpa [d2_p3_F_certificate] using
    ScalarPointCertificate.check_sound d2_p3_F_certificate d2_p3_F_check

def d2_p3_G_certificate : ScalarPointCertificate.Certificate :=
  { repeated := true
    reference := (99404066377 / 1250000000000)
    price := 3
    intercept := (42550771 / 100000000)
    cosRef := ⟨(4844772742659913 / 5000000000000000), (9689545485319829 / 10000000000000000)⟩
    sinRef := ⟨(2472389186175621 / 10000000000000000), (309048648271953 / 1250000000000000)⟩
    rootRadial := ⟨(137140872597383 / 2500000000000000), (137140872597387 / 2500000000000000)⟩
    rootOuter := ⟨(30046832209209947 / 10000000000000000), (751170805230251 / 250000000000000)⟩
    valueHi := (1869379485935817 / 10000000000000000)
    sinValue := ⟨(692626514245549 / 1250000000000000), (1108202422792879 / 2000000000000000)⟩ }

theorem d2_p3_G_check : ScalarPointCertificate.check d2_p3_G_certificate = true := by native_decide

theorem d2_p3_G : CapacityLine .repeated 3 (42550771 / 100000000) := by
  simpa [d2_p3_G_certificate] using
    ScalarPointCertificate.check_sound d2_p3_G_certificate d2_p3_G_check

def d4_p1_F_certificate : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (666161006039 / 10000000000000)
    price := 1
    intercept := (105209779 / 500000000)
    cosRef := ⟨(9781806168208857 / 10000000000000000), (489090308410443 / 500000000000000)⟩
    sinRef := ⟨(41551260330301 / 200000000000000), (2077563016515053 / 10000000000000000)⟩
    rootRadial := ⟨(1448227227791061 / 10000000000000000), (362056806947767 / 2500000000000000)⟩
    rootOuter := ⟨(2576032760197993 / 1250000000000000), (2060826208158399 / 1000000000000000)⟩
    valueHi := (719017280854783 / 5000000000000000)
    sinValue := ⟨(4365603360086241 / 10000000000000000), (1091400840021561 / 2500000000000000)⟩ }

theorem d4_p1_F_check : ScalarPointCertificate.check d4_p1_F_certificate = true := by native_decide

theorem d4_p1_F : CapacityLine .single 1 (105209779 / 500000000) := by
  simpa [d4_p1_F_certificate] using
    ScalarPointCertificate.check_sound d4_p1_F_certificate d4_p1_F_check

def d4_p1_G_certificate : ScalarPointCertificate.Certificate :=
  { repeated := true
    reference := (3201264324899 / 50000000000000)
    price := 1
    intercept := (274680831 / 1000000000)
    cosRef := ⟨(195967836871267 / 200000000000000), (9798391843563353 / 10000000000000000)⟩
    sinRef := ⟨(1997878194483133 / 10000000000000000), (31216846788799 / 156250000000000)⟩
    rootRadial := ⟨(62252555429191 / 400000000000000), (778156942864891 / 5000000000000000)⟩
    rootOuter := ⟨(25674489068143797 / 10000000000000000), (513489781362877 / 200000000000000)⟩
    valueHi := (2106555430129251 / 10000000000000000)
    sinValue := ⟨(3072665183860849 / 5000000000000000), (6145330367721701 / 10000000000000000)⟩ }

theorem d4_p1_G_check : ScalarPointCertificate.check d4_p1_G_certificate = true := by native_decide

theorem d4_p1_G : CapacityLine .repeated 1 (274680831 / 1000000000) := by
  simpa [d4_p1_G_certificate] using
    ScalarPointCertificate.check_sound d4_p1_G_certificate d4_p1_G_check

def d4_p1_M_base : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (53598178657 / 3125000000000)
    price := 0
    intercept := 1
    cosRef := ⟨(4992743374738449 / 5000000000000000), (9985486749476901 / 10000000000000000)⟩
    sinRef := ⟨(538566965215333 / 10000000000000000), (67320870651917 / 1250000000000000)⟩
    rootRadial := ⟨(154661624286361 / 625000000000000), (123729299429089 / 500000000000000)⟩
    rootOuter := ⟨(3384861273384867 / 2000000000000000), (1692430636692437 / 1000000000000000)⟩
    valueHi := (33974893216107 / 200000000000000)
    sinValue := ⟨(635877399746509 / 1250000000000000), (203480767918883 / 400000000000000)⟩ }

def d4_p1_M_certificate : MarkedPointCertificate.Certificate :=
  { double := true
    base := d4_p1_M_base
    price := 1
    intercept := (217728231 / 1000000000)
    acosHi := (16955072337787 / 500000000000000)
    cosValue := ⟨(2485827114794703 / 2500000000000000), (1988661691835763 / 2000000000000000)⟩
    acosRoot := ⟨(1063304700241861 / 10000000000000000), (21266094004839 / 200000000000000)⟩ }

theorem d4_p1_M_check : MarkedPointCertificate.check d4_p1_M_certificate = true := by native_decide

theorem d4_p1_M : CapacityLine .markedDouble 1 (217728231 / 1000000000) := by
  simpa [d4_p1_M_certificate] using
    MarkedPointCertificate.check_sound d4_p1_M_certificate d4_p1_M_check

def d4_p15_F_certificate : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (7504391592253 / 100000000000000)
    price := (3 / 2)
    intercept := (246222733 / 1000000000)
    cosRef := ⟨(1944675407268947 / 2000000000000000), (4861688518172369 / 5000000000000000)⟩
    sinRef := ⟨(18686361245073 / 80000000000000), (145987197227133 / 625000000000000)⟩
    rootRadial := ⟨(30581780437847 / 312500000000000), (489308487005557 / 5000000000000000)⟩
    rootOuter := ⟨(4479814333237817 / 2000000000000000), (2799883958273643 / 1250000000000000)⟩
    valueHi := (1336568521191713 / 10000000000000000)
    sinValue := ⟨(2038324638864089 / 5000000000000000), (4076649277728181 / 10000000000000000)⟩ }

theorem d4_p15_F_check : ScalarPointCertificate.check d4_p15_F_certificate = true := by native_decide

theorem d4_p15_F : CapacityLine .single (3 / 2) (246222733 / 1000000000) := by
  simpa [d4_p15_F_certificate] using
    ScalarPointCertificate.check_sound d4_p15_F_certificate d4_p15_F_check

def d4_p15_G_certificate : ScalarPointCertificate.Certificate :=
  { repeated := true
    reference := (7323895221877 / 100000000000000)
    price := (3 / 2)
    intercept := (154685167 / 500000000)
    cosRef := ⟨(9736465677105187 / 10000000000000000), (973646567710519 / 1000000000000000)⟩
    sinRef := ⟨(1140310935507569 / 5000000000000000), (2280621871015141 / 10000000000000000)⟩
    rootRadial := ⟨(220217535392067 / 2000000000000000), (137635959620043 / 1250000000000000)⟩
    rootOuter := ⟨(6904148309783061 / 2500000000000000), (13808296619566153 / 5000000000000000)⟩
    valueHi := (1995118996499439 / 10000000000000000)
    sinValue := ⟨(1466360012456031 / 2500000000000000), (5865440049824127 / 10000000000000000)⟩ }

theorem d4_p15_G_check : ScalarPointCertificate.check d4_p15_G_certificate = true := by native_decide

theorem d4_p15_G : CapacityLine .repeated (3 / 2) (154685167 / 500000000) := by
  simpa [d4_p15_G_certificate] using
    ScalarPointCertificate.check_sound d4_p15_G_certificate d4_p15_G_check

def d4_p15_J_base : ScalarPointCertificate.Certificate :=
  { repeated := false
    reference := (273082587691 / 12500000000000)
    price := 0
    intercept := 1
    cosRef := ⟨(9976456704313729 / 10000000000000000), (2494114176078433 / 2500000000000000)⟩
    sinRef := ⟨(171448174923507 / 2500000000000000), (685792699694031 / 10000000000000000)⟩
    rootRadial := ⟨(2437892237969693 / 10000000000000000), (2437892237969697 / 10000000000000000)⟩
    rootOuter := ⟨(3410212314677149 / 2000000000000000), (852553078669289 / 500000000000000)⟩
    valueHi := (10552258286123 / 62500000000000)
    sinValue := ⟨(1264727012894013 / 2500000000000000), (1011781610315211 / 2000000000000000)⟩ }

def d4_p15_J_certificate : MarkedPointCertificate.Certificate :=
  { double := false
    base := d4_p15_J_base
    price := (3 / 2)
    intercept := (70749869 / 500000000)
    acosHi := (243117596615043 / 5000000000000000)
    cosValue := ⟨(4941777898559219 / 5000000000000000), (9883555797118441 / 10000000000000000)⟩
    acosRoot := ⟨(1521619139322229 / 10000000000000000), (760809569661161 / 5000000000000000)⟩ }

theorem d4_p15_J_check : MarkedPointCertificate.check d4_p15_J_certificate = true := by native_decide

theorem d4_p15_J : CapacityLine .markedSingle (3 / 2) (70749869 / 500000000) := by
  simpa [d4_p15_J_certificate] using
    MarkedPointCertificate.check_sound d4_p15_J_certificate d4_p15_J_check

end DiskCovering.N22.Residual.D2D4Lines
