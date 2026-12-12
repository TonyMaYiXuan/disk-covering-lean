module

public import DiskCovering.N30.Lower.Classification.B17Profile.Switch.Physical
public import DiskCovering.Exact.Certificate.FiniteTable

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile.Grid

def ticks (fine : Bool) : ℕ := if fine then 32768 else 2048
def radAt (fine : Bool) (k : ℕ) : ℚ := (if fine then 1571/32768000 else 1571/2048000)*k
abbrev rad := radAt false

def down (v : ℚ) : ℚ := ((⌊1000000*v⌋:ℤ):ℚ)/1000000
def up (v : ℚ) : ℚ := ((⌈1000000*v⌉:ℤ):ℚ)/1000000

private theorem round_lo (v : ℚ) : down v≤v := by
  unfold down
  have h:=Int.floor_le (1000000*v)
  linarith only [h]

private theorem round_hi (v : ℚ) : v≤up v := by
  unfold up
  have h:=Int.le_ceil (1000000*v)
  linarith only [h]

structure Bounds where
  sinLo : ℚ
  sinHi : ℚ
  cosLo : ℚ
  cosHi : ℚ

def evalAt (fine : Bool) (k : ℕ) : Bounds :=
  let a:=radAt fine k
  let sin:=Exact.Interval.RationalTrig.sinRadianBounds a
  let cos:=Exact.Interval.RationalTrig.cosRadianBounds a
  ⟨max 0 (down sin.1),if a≤157/100 then up sin.2 else 1,
   max 0 (down cos.1),up cos.2⟩

abbrev eval := evalAt false

@[noinline] def table : Vector Bounds 2049 := Vector.ofFn (fun i => eval i.val)

@[noinline] def fineTable : Vector Bounds 32769 := Vector.ofFn (fun i => evalAt true i.val)

def readAt (fine : Bool) (k : ℕ) : Bounds :=
  if fine then
    if h : k<32769 then fineTable.get ⟨k,h⟩ else evalAt true k
  else
    if h : k<2049 then table.get ⟨k,h⟩ else evalAt false k

@[csimp] theorem lookup : evalAt=readAt := by
  funext fine k
  cases fine <;> simp only [readAt,Bool.false_eq_true,ite_false,ite_true] <;> split
  all_goals simp only [table,fineTable,Exact.Certificate.FiniteTable.vector_get_ofFn]

def sinLoAt (fine : Bool) (k : ℕ) := (evalAt fine k).sinLo
def sinHiAt (fine : Bool) (k : ℕ) := (evalAt fine k).sinHi
def cosLoAt (fine : Bool) (k : ℕ) := (evalAt fine k).cosLo
def cosHiAt (fine : Bool) (k : ℕ) := (evalAt fine k).cosHi

theorem sinLoAt_nonneg (fine : Bool) (k : ℕ) : 0≤sinLoAt fine k := le_max_left _ _
theorem cosLoAt_nonneg (fine : Bool) (k : ℕ) : 0≤cosLoAt fine k := le_max_left _ _

abbrev sinLo := sinLoAt false
abbrev sinHi := sinHiAt false
abbrev cosLo := cosLoAt false
abbrev cosHi := cosHiAt false
abbrev read := readAt false
theorem sinLo_nonneg (k : ℕ) : 0≤sinLo k := sinLoAt_nonneg false k
theorem cosLo_nonneg (k : ℕ) : 0≤cosLo k := cosLoAt_nonneg false k

/-- All grid endpoints are radians. Only the top of the last strip can
exceed π/2. The sine bound there uses the global maximum one. -/
theorem enclosesAt (fine : Bool) {l u : ℕ} (hl : l≤ticks fine) (hu : u≤ticks fine)
    {x : ℝ} (hx : x∈Set.Icc 0 (Real.pi/2)) (lx : (radAt fine l:ℝ)≤x) (xu : x≤(radAt fine u:ℝ)) :
    (sinLoAt fine l:ℝ)≤Real.sin x ∧ Real.sin x≤(sinHiAt fine u:ℝ) ∧
    (cosLoAt fine u:ℝ)≤Real.cos x ∧ Real.cos x≤(cosHiAt fine l:ℝ) := by
  have small (k : ℕ) (hk : k≤ticks fine) : 0≤radAt fine k ∧ radAt fine k≤1571/1000 := by
    cases fine <;> simp only [ticks,radAt,ite_true,ite_false,Bool.false_eq_true] at hk ⊢
    · have hh : (k:ℚ)≤2048:=by exact_mod_cast hk
      exact ⟨by positivity,by linarith only [hh]⟩
    · have hh : (k:ℚ)≤32768:=by exact_mod_cast hk
      exact ⟨by positivity,by linarith only [hh]⟩
  have L:=small l hl
  have U:=small u hu
  have lx0 : (0 : ℝ) ≤ (radAt fine l : ℝ) := Rat.cast_nonneg.mpr L.1
  have ux1 : (radAt fine u:ℝ)≤1571/1000 := by
    have hq : ((radAt fine u : ℚ) : ℝ) ≤ ((1571 / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr U.2
    norm_num at hq ⊢; exact hq
  have admiss (k : ℕ) (hk : k≤ticks fine) : |radAt fine k|≤7 := by
    have h:=small k hk
    rw [abs_of_nonneg h.1]; linarith only [h.2]
  have sin (k : ℕ) (hk : k≤ticks fine) := Exact.Interval.RationalTrig.sinRadian_enclosed (radAt fine k) (admiss k hk)
  have cos (k : ℕ) (hk : k≤ticks fine) := Exact.Interval.RationalTrig.cosRadian_enclosed (radAt fine k) (admiss k hk)
  have down' (v : ℚ) : (down v:ℝ)≤(v:ℝ):=Rat.cast_le.mpr (round_lo v)
  have up' (v : ℚ) : (v:ℝ)≤(up v:ℝ):=Rat.cast_le.mpr (round_hi v)
  have cos0:=Real.cos_nonneg_of_mem_Icc (show x∈Set.Icc (-(Real.pi/2)) (Real.pi/2) from
    ⟨by linarith [hx.1,Real.pi_pos],hx.2⟩)
  unfold sinLoAt sinHiAt cosLoAt cosHiAt evalAt
  simp only [Rat.cast_max,Rat.cast_zero]
  refine ⟨max_le (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2,Real.pi_pos])) ?_,?_,
    max_le cos0 ?_,?_⟩
  · exact ((down' _).trans (sin l hl).1).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) hx.2 lx)
  · split
    next h =>
      have uc : (radAt fine u:ℝ)≤157/100 := by
        have hq : ((radAt fine u : ℚ) : ℝ) ≤ ((157 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr h
        norm_num at hq ⊢; exact hq
      exact (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1,Real.pi_pos])
        (by linarith [Real.pi_gt_d2]) xu).trans ((sin u hu).2.trans (up' _))
    next => simpa only [Rat.cast_one] using Real.sin_le_one x
  · exact ((down' _).trans (cos u hu).1).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_gt_three]) xu)
  · exact (Real.cos_le_cos_of_nonneg_of_le_pi lx0 (by linarith [hx.2,Real.pi_pos]) lx).trans
      ((cos l hl).2.trans (up' _))

theorem encloses {l u : ℕ} (hl : l≤2048) (hu : u≤2048)
    {x : ℝ} (hx : x∈Set.Icc 0 (Real.pi/2)) (lx : (rad l:ℝ)≤x) (xu : x≤(rad u:ℝ)) :
    (sinLo l:ℝ)≤Real.sin x ∧ Real.sin x≤(sinHi u:ℝ) ∧
    (cosLo u:ℝ)≤Real.cos x ∧ Real.cos x≤(cosHi l:ℝ) := enclosesAt false hl hu hx lx xu

end DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile.Grid
