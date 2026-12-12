module

public import DiskCovering.N21.Lower.Classification.B13EnvelopePoint
meta import DiskCovering.N21.Lower.Classification.B13EnvelopePoint

@[expose] public section

namespace DiskCovering.N21.Lower.Classification.B13EnvelopePoint.Data
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def A : ℚ := 8467/100000
def C4 : ℚ := 88097/500000
def b : ℚ := (1-C4-4*A)/6
def b12 : ℚ := (1-4*A)/8
def atZero : Certificate where
  reference := 0
  sinRef := ⟨(-1 / 10000000000000000000), (1 / 10000000000000000000)⟩
  cosRef := ⟨(9999999999999999999 / 10000000000000000000), (10000000000000000001 / 10000000000000000000)⟩
  rootRadial := ⟨(2628459999999999999 / 10000000000000000000), (2628460000000000001 / 10000000000000000000)⟩
  rootDistance := ⟨(13435038093301052131 / 10000000000000000000), (3358759523325263043 / 2500000000000000000)⟩
  eUpper := (45990732731155419 / 250000000000000000)
  uLower := (3279077931466179 / 12500000000000000)
  cosUpperE := ⟨(837591665227190851 / 1000000000000000000), (8375916652271908511 / 10000000000000000000)⟩
  cosLowerU := ⟨(1698003778236022971 / 2500000000000000000), (1358403022588818377 / 2000000000000000000)⟩
theorem atZero_checked : check atZero = true := by native_decide

def atB : Certificate where
  reference := (242563 / 3000000)
  sinRef := ⟨(251288633857738763 / 1000000000000000000), (2512886338577387631 / 10000000000000000000)⟩
  cosRef := ⟨(967912197719354763 / 1000000000000000000), (9679121977193547631 / 10000000000000000000)⟩
  rootRadial := ⟨(154169286304520561 / 2000000000000000000), (770846431522602809 / 10000000000000000000)⟩
  rootDistance := ⟨(19407406569509007951 / 10000000000000000000), (19407406569509007993 / 10000000000000000000)⟩
  eUpper := (66547733662260057 / 500000000000000000)
  uLower := (144453357091085131 / 500000000000000000)
  cosUpperE := ⟨(9138491479294186697 / 10000000000000000000), (4569245739647093349 / 5000000000000000000)⟩
  cosLowerU := ⟨(96190210298049863 / 156250000000000000), (6156173459075191233 / 10000000000000000000)⟩
theorem atB_checked : check atB = true := by native_decide

def atB12 : Certificate where
  reference := (16533 / 200000)
  sinRef := ⟨(1283951941008470971 / 5000000000000000000), (2567903882016941943 / 10000000000000000000)⟩
  cosRef := ⟨(4832335606430970961 / 5000000000000000000), (9664671212861941923 / 10000000000000000000)⟩
  rootRadial := ⟨(22438239657239407 / 400000000000000000), (560955991430985181 / 10000000000000000000)⟩
  rootDistance := ⟨(10068678909270524817 / 5000000000000000000), (2013735781854104969 / 1000000000000000000)⟩
  eUpper := (321280031315707 / 2500000000000000)
  uLower := (145246390755651887 / 500000000000000000)
  cosUpperE := ⟨(459800559490754821 / 500000000000000000), (9196011189815096421 / 10000000000000000000)⟩
  cosLowerU := ⟨(6116830658628362097 / 10000000000000000000), (3058415329314181049 / 5000000000000000000)⟩
theorem atB12_checked : check atB12 = true := by native_decide

theorem reference_zero : atZero.reference = 0 := by norm_num [atZero]
theorem reference_b : atB.reference = b := by norm_num [atB,b,A,C4]
theorem zero_upper : closedValue 0 ≤ (upper atZero : ℝ) := by
  simpa only [reference_zero,Rat.cast_zero] using (sound atZero atZero_checked).value_le
theorem b_upper : closedValue (b : ℝ) ≤ (upper atB : ℝ) := by
  simpa only [reference_b] using (sound atB atB_checked).value_le
theorem b_physical : (b : ℝ) ∈ Set.Icc 0 (Real.arcsin DiskCovering.N21.Lower.Classification.Capacity.U/Real.pi) := by
  simpa only [reference_b] using point_physical atB atB_checked
theorem entire_budget : upper atZero+6*upper atB+2*eta < 1 := by native_decide
theorem reference_b12 : atB12.reference = b12 := by norm_num [atB12,b12,A]
theorem b12_upper : closedValue (b12 : ℝ) ≤ (upper atB12 : ℝ) := by
  simpa only [reference_b12] using (sound atB12 atB12_checked).value_le
theorem b12_interior : (b12 : ℝ) ∈ interior (Set.Icc 0 (Real.arcsin DiskCovering.N21.Lower.Classification.Capacity.U/Real.pi)) := by
  have h := atB12_checked
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
  have hs := (Capacity.ScalarPointCertificate.sin_pi_contains
    atB12.reference atB12.sinRef h.1).2
  have href := Capacity.ScalarPointCertificate.reference_interior
    (show 0 < atB12.reference by norm_num [atB12])
    (show atB12.reference < 1/2 by norm_num [atB12])
    (show atB12.sinRef.hi < Capacity.ScalarPointCertificate.rationalU by
      norm_num [atB12,Capacity.ScalarPointCertificate.rationalU]) hs
  simpa only [reference_b12] using href
theorem b12_budget : 8*upper atB12+2*eta < 1 := by native_decide
end DiskCovering.N21.Lower.Classification.B13EnvelopePoint.Data
