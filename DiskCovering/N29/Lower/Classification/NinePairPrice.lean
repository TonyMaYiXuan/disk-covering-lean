module

public import DiskCovering.N29.Lower.Classification.EightShellPrice

@[expose] public section

/-! The only extra term for two original edges sharing one physical owner
is its common cone half-angle. The residual leaf is the very same geometric
mean estimate used for a single face. -/
namespace DiskCovering.N29.Lower.Classification.NinePair
open DiskCovering.N29.Lower.Classification.EightPrice Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree

structure Tariff where
  η : ℚ
  g : ℚ
  k : ℚ
  c₁ : ℚ
  c₂ : ℚ
deriving Repr

def Tariff.single (T : Tariff) : Price := ⟨T.g,T.η,T.c₁⟩
def angleHi (V : Bounds) := proposeAngle (lowerRoot (1-4/V.lo^2))
def Tariff.double (T : Tariff) (V : Bounds) : Price :=
  ⟨2*(T.g-T.k),2*T.η,2*T.c₂-2*T.k*angleHi V⟩

def pairLeaf (T : Tariff) (V A : Bounds) := decide (2<V.lo) &&
  Exact.Interval.InverseTrigUpper.asinCheck (2/V.lo) (angleHi V) && good (T.double V) V A

def pairRun (T : Tariff) (V A : Bounds) : ℕ→Bool
  | 0 => pairLeaf T V A
  | j+1 => pairLeaf T V A || (if A.hi-A.lo<V.hi-V.lo then
      pairRun T (leftHalf V) A j && pairRun T (rightHalf V) A j
    else pairRun T V (leftHalf A) j && pairRun T V (rightHalf A) j)

noncomputable def DoubleCharge (T : Tariff) (x v δ : ℝ) := beta q v +
  2*(T.k:ℝ)*Real.arcsin (2/v)+2*((T.g:ℝ)-T.k)*δ-(T.η:ℝ)*x^2*Real.sin δ < 2*(T.c₂:ℝ)

theorem pairLeaf_sound {T : Tariff} (hg : T.k≤T.g) (hk : 0≤T.k) (hη : 0≤T.η)
    {V A : Bounds} {x W v δ : ℝ} (ck : pairLeaf T V A=true)
    (hv : Contains V v) (ha : Contains A δ) (F : Face x W v δ) : DoubleCharge T x v δ := by
  obtain ⟨head,ok⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨lo,angle⟩ := Bool.and_eq_true_iff.mp head
  have hl : (2:ℝ)<V.lo := by exact_mod_cast (of_decide_eq_true lo)
  have ang := Exact.Interval.InverseTrigUpper.asin_sound angle (x:=2/v) (by
    push_cast; exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hv.1)
  have h := good_sound (P:=T.double V) (show 0≤2*(T.g-T.k) by linarith)
    (show 0≤2*T.η by linarith) ok hv ha F
  have bound := mul_le_mul_of_nonneg_left ang (by exact_mod_cast (show 0≤2*T.k by linarith) : 0≤(2:ℝ)*T.k)
  dsimp only [EightPrice.Price.Charge,Tariff.double] at h
  push_cast at h
  dsimp only [DoubleCharge]
  linarith only [h,bound]

theorem pairRun_sound {T : Tariff} (hg : T.k≤T.g) (hk : 0≤T.k) (hη : 0≤T.η)
    {V A : Bounds} {x W v δ : ℝ} (fuel : ℕ) (ck : pairRun T V A fuel=true)
    (hv : Contains V v) (ha : Contains A δ) (F : Face x W v δ) : DoubleCharge T x v δ := by
  induction fuel generalizing V A with
  | zero => exact pairLeaf_sound hg hk hη ck hv ha F
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ck with paid | split'
    · exact pairLeaf_sound hg hk hη paid hv ha F
    · split at split'
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp split'
        rcases midpoint_cases hv with h | h
        · exact ih l h ha
        · exact ih r h ha
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp split'
        rcases midpoint_cases ha with h | h
        · exact ih l hv h
        · exact ih r hv h

end DiskCovering.N29.Lower.Classification.NinePair
