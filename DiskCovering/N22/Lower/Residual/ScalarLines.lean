module

public import DiskCovering.N22.Lower.Residual.ScalarPointCertificate
meta import DiskCovering.N22.Lower.Residual.ScalarPointCertificate
meta import DiskCovering.Energy.Analytic.ConcaveSupportCertificate
meta import DiskCovering.Energy.SupportCapacity.SupportCapacity
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityAlgebra
meta import DiskCovering.Energy.SupportCapacity.SupportCapacityConcavityTwoSevenths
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

@[expose] public section

/-! Actual top-radius F/G rows from the exact certificate input
The proposed intervals are checked in Lean; the export consumes the same
reference, price, and intercept as the source row. -/

namespace DiskCovering.N22.Residual.ScalarLines

open ScalarPointCertificate

def top13_F_certificate : Certificate :=
  { repeated := false
    reference := (74013473 / 1000000000)
    price := (7 / 5)
    intercept := (2387681 / 10000000)
    cosRef := ⟨(9730887584914167 / 10000000000000000), (973088758491417 / 1000000000000000)⟩
    sinRef := ⟨(460861228994729 / 2000000000000000), (144019134060853 / 625000000000000)⟩
    rootRadial := ⟨(1050620474359411 / 10000000000000000), (1050620474359421 / 10000000000000000)⟩
    rootOuter := ⟨(22119893352251743 / 10000000000000000), (22119893352251803 / 10000000000000000)⟩
    valueHi := (168936509692601 / 1250000000000000)
    sinValue := ⟨(2059707668252809 / 5000000000000000), (4119415336505621 / 10000000000000000)⟩ }

theorem top13_F_check : check top13_F_certificate = true := by native_decide

theorem top13_F : CapacityLine .single (7 / 5) (2387681 / 10000000) := by
  simpa [top13_F_certificate] using check_sound top13_F_certificate top13_F_check

def top13_G_certificate : Certificate :=
  { repeated := true
    reference := (72038589 / 1000000000)
    price := (7 / 5)
    intercept := (1510523 / 5000000)
    cosRef := ⟨(4872498385374649 / 5000000000000000), (9744996770749301 / 10000000000000000)⟩
    sinRef := ⟨(44877780417867 / 200000000000000), (2243889020893353 / 10000000000000000)⟩
    rootRadial := ⟨(1174134682572991 / 10000000000000000), (1174134682573 / 10000000000000)⟩
    rootOuter := ⟨(6825357782391697 / 2500000000000000), (546028622591337 / 200000000000000)⟩
    valueHi := (2012505583432463 / 10000000000000000)
    sinValue := ⟨(1181918258544621 / 2000000000000000), (1477397823180777 / 2500000000000000)⟩ }

theorem top13_G_check : check top13_G_certificate = true := by native_decide

theorem top13_G : CapacityLine .repeated (7 / 5) (1510523 / 5000000) := by
  simpa [top13_G_certificate] using check_sound top13_G_certificate top13_G_check

def top14_F_certificate : Certificate :=
  { repeated := false
    reference := (2377387 / 40000000)
    price := (4 / 5)
    intercept := (494403 / 2500000)
    cosRef := ⟨(4913092472445371 / 5000000000000000), (1965236988978149 / 2000000000000000)⟩
    sinRef := ⟨(928182286622957 / 5000000000000000), (1856364573245917 / 10000000000000000)⟩
    rootRadial := ⟨(861327574460497 / 5000000000000000), (1722655148921 / 10000000000000)⟩
    rootOuter := ⟨(9796813187339061 / 5000000000000000), (3918725274935633 / 2000000000000000)⟩
    valueHi := (751066799787781 / 5000000000000000)
    sinValue := ⟨(1136469076346341 / 2500000000000000), (4545876305385367 / 10000000000000000)⟩ }

theorem top14_F_check : check top14_F_certificate = true := by native_decide

theorem top14_F : CapacityLine .single (4 / 5) (494403 / 2500000) := by
  simpa [top14_F_certificate] using check_sound top14_F_certificate top14_F_check

def top14_G_certificate : Certificate :=
  { repeated := true
    reference := (28444573 / 500000000)
    price := (4 / 5)
    intercept := (656359 / 2500000)
    cosRef := ⟨(1968143192144851 / 2000000000000000), (4920357980362129 / 5000000000000000)⟩
    sinRef := ⟨(444431475338639 / 2500000000000000), (1777725901354559 / 10000000000000000)⟩
    rootRadial := ⟨(1803696429713057 / 10000000000000000), (1803696429713063 / 10000000000000000)⟩
    rootOuter := ⟨(24640036339072217 / 10000000000000000), (4928007267814453 / 2000000000000000)⟩
    valueHi := (1085160922054001 / 5000000000000000)
    sinValue := ⟨(6302123787550803 / 10000000000000000), (3151061893775403 / 5000000000000000)⟩ }

theorem top14_G_check : check top14_G_certificate = true := by native_decide

theorem top14_G : CapacityLine .repeated (4 / 5) (656359 / 2500000) := by
  simpa [top14_G_certificate] using check_sound top14_G_certificate top14_G_check

def top15_F_certificate : Certificate :=
  { repeated := false
    reference := (48665571 / 1000000000)
    price := (3 / 5)
    intercept := (1868873 / 10000000)
    cosRef := ⟨(9883354690923589 / 10000000000000000), (1235419336365449 / 1250000000000000)⟩
    sinRef := ⟨(761462417555631 / 5000000000000000), (304584967022253 / 2000000000000000)⟩
    rootRadial := ⟨(126465319750673 / 625000000000000), (1011722558005387 / 5000000000000000)⟩
    rootOuter := ⟨(2313387809467531 / 1250000000000000), (18507102475740291 / 10000000000000000)⟩
    valueHi := (157687891829369 / 1000000000000000)
    sinValue := ⟨(950751581033863 / 2000000000000000), (2376878952584659 / 5000000000000000)⟩ }

theorem top15_F_check : check top15_F_certificate = true := by native_decide

theorem top15_F : CapacityLine .single (3 / 5) (1868873 / 10000000) := by
  simpa [top15_F_certificate] using check_sound top15_F_certificate top15_F_check

def top15_G_certificate : Certificate :=
  { repeated := true
    reference := (4667941 / 100000000)
    price := (3 / 5)
    intercept := (1260657 / 5000000)
    cosRef := ⟨(4946332419146541 / 5000000000000000), (1978532967658617 / 2000000000000000)⟩
    sinRef := ⟨(730613166662031 / 5000000000000000), (292245266664813 / 2000000000000000)⟩
    rootRadial := ⟨(2068440908923147 / 10000000000000000), (129277556807697 / 625000000000000)⟩
    rootOuter := ⟨(11773974729333797 / 5000000000000000), (23547949458667639 / 10000000000000000)⟩
    valueHi := (2241237293538733 / 10000000000000000)
    sinValue := ⟨(1294704559189837 / 2000000000000000), (1618380698987297 / 2500000000000000)⟩ }

theorem top15_G_check : check top15_G_certificate = true := by native_decide

theorem top15_G : CapacityLine .repeated (3 / 5) (1260657 / 5000000) := by
  simpa [top15_G_certificate] using check_sound top15_G_certificate top15_G_check

def mark7_F_certificate : Certificate :=
  { repeated := false
    reference := (63425943 / 1000000000)
    price := (9 / 10)
    intercept := (1019557 / 5000000)
    cosRef := ⟨(9802136263419783 / 10000000000000000), (4901068131709893 / 5000000000000000)⟩
    sinRef := ⟨(494856334792661 / 2500000000000000), (1979425339170647 / 10000000000000000)⟩
    rootRadial := ⟨(1579716910574701 / 10000000000000000), (1579716910574707 / 10000000000000000)⟩
    rootOuter := ⟨(10059629445643857 / 5000000000000000), (20119258891287757 / 10000000000000000)⟩
    valueHi := (734139989849637 / 5000000000000000)
    sinValue := ⟨(2225445510647387 / 5000000000000000), (4450891021294777 / 10000000000000000)⟩ }

theorem mark7_F_check : check mark7_F_certificate = true := by native_decide

theorem mark7_F : CapacityLine .single (9 / 10) (1019557 / 5000000) := by
  simpa [mark7_F_certificate] using check_sound mark7_F_certificate mark7_F_check

def mark6same_F_certificate : Certificate :=
  { repeated := false
    reference := (51125443 / 1000000000)
    price := (16 / 25)
    intercept := (472209 / 2500000)
    cosRef := ⟨(1233911331786037 / 1250000000000000), (9871290654288299 / 10000000000000000)⟩
    sinRef := ⟨(799628166487479 / 5000000000000000), (1599256332974961 / 10000000000000000)⟩
    rootRadial := ⟨(196367241981599 / 1000000000000000), (490918104953999 / 2500000000000000)⟩
    rootOuter := ⟨(18720951926905461 / 10000000000000000), (585029747715797 / 312500000000000)⟩
    valueHi := (97602043815581 / 625000000000000)
    sinValue := ⟨(4711564222427921 / 10000000000000000), (1177891055606981 / 2500000000000000)⟩ }

theorem mark6same_F_check : check mark6same_F_certificate = true := by native_decide

theorem mark6same_F : CapacityLine .single (16 / 25) (472209 / 2500000) := by
  simpa [mark6same_F_certificate] using check_sound mark6same_F_certificate mark6same_F_check

def mark6different_F_certificate : Certificate :=
  { repeated := false
    reference := (28550651 / 500000000)
    price := (3 / 4)
    intercept := (487117 / 2500000)
    cosRef := ⟨(614970556685749 / 625000000000000), (9839528906971987 / 10000000000000000)⟩
    sinRef := ⟨(892142209636821 / 5000000000000000), (356856883854729 / 2000000000000000)⟩
    rootRadial := ⟨(1797208753051191 / 10000000000000000), (1797208753051197 / 10000000000000000)⟩
    rootOuter := ⟨(77287516447143 / 40000000000000), (19321879111785793 / 10000000000000000)⟩
    valueHi := (1520207460600761 / 10000000000000000)
    sinValue := ⟨(2298188722666833 / 5000000000000000), (4596377445333669 / 10000000000000000)⟩ }

theorem mark6different_F_check : check mark6different_F_certificate = true := by native_decide

theorem mark6different_F : CapacityLine .single (3 / 4) (487117 / 2500000) := by
  simpa [mark6different_F_certificate] using check_sound mark6different_F_certificate mark6different_F_check

def mark6different_G_certificate : Certificate :=
  { repeated := true
    reference := (54645809 / 1000000000)
    price := (3 / 4)
    intercept := (2597543 / 10000000)
    cosRef := ⟨(394120010346377 / 400000000000000), (2463250064664857 / 2500000000000000)⟩
    sinRef := ⟨(1708328394325067 / 10000000000000000), (170832839432507 / 1000000000000000)⟩
    rootRadial := ⟨(1869557243854607 / 10000000000000000), (1869557243854613 / 10000000000000000)⟩
    rootOuter := ⟨(24366957819061321 / 10000000000000000), (2436695781906137 / 1000000000000000)⟩
    valueHi := (2187699391527703 / 10000000000000000)
    sinValue := ⟨(6344417048316867 / 10000000000000000), (634441704831687 / 1000000000000000)⟩ }

theorem mark6different_G_check : check mark6different_G_certificate = true := by native_decide

theorem mark6different_G : CapacityLine .repeated (3 / 4) (2597543 / 10000000) := by
  simpa [mark6different_G_certificate] using check_sound mark6different_G_certificate mark6different_G_check

def mark13_F_certificate : Certificate :=
  { repeated := false
    reference := (40361101 / 500000000)
    price := 4
    intercept := (444319 / 1000000)
    cosRef := ⟨(4840082124738979 / 5000000000000000), (9680164249477961 / 10000000000000000)⟩
    sinRef := ⟨(1254434145653809 / 5000000000000000), (2508868291307621 / 10000000000000000)⟩
    rootRadial := ⟨(86317034738837 / 2500000000000000), (86317034738843 / 2500000000000000)⟩
    rootOuter := ⟨(2492929268094531 / 1000000000000000), (24929292680945427 / 10000000000000000)⟩
    valueHi := (60715069702249 / 500000000000000)
    sinValue := ⟨(3722982302377079 / 10000000000000000), (1861491151188541 / 5000000000000000)⟩ }

theorem mark13_F_check : check mark13_F_certificate = true := by native_decide

theorem mark13_F : CapacityLine .single 4 (444319 / 1000000) := by
  simpa [mark13_F_certificate] using check_sound mark13_F_certificate mark13_F_check

def mark14_F_certificate : Certificate :=
  { repeated := false
    reference := (38576499 / 500000000)
    price := (9 / 5)
    intercept := (2690821 / 10000000)
    cosRef := ⟨(9707687020500207 / 10000000000000000), (970768702050021 / 1000000000000000)⟩
    sinRef := ⟨(37502645453601 / 156250000000000), (2400169309030467 / 10000000000000000)⟩
    rootRadial := ⟨(201992802918619 / 2500000000000000), (100996401459311 / 1250000000000000)⟩
    rootOuter := ⟨(23067527684094979 / 10000000000000000), (11533763842047523 / 5000000000000000)⟩
    valueHi := (1302067003352959 / 10000000000000000)
    sinValue := ⟨(397743767578081 / 1000000000000000), (3977437675780813 / 10000000000000000)⟩ }

theorem mark14_F_check : check mark14_F_certificate = true := by native_decide

theorem mark14_F : CapacityLine .single (9 / 5) (2690821 / 10000000) := by
  simpa [mark14_F_certificate] using check_sound mark14_F_certificate mark14_F_check

end DiskCovering.N22.Residual.ScalarLines
