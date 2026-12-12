module

public import DiskCovering.N29.Lower.B17.SectorSupport
meta import DiskCovering.N29.Lower.B17.SectorSupport

@[expose] public section

/-! The sharper eight-rod price uses one genuine common middle point,
reachable from each endpoint in four rods, and from a unit anchor in two. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.RadialChord
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk DiskCovering.N29.Lower.B17.B17Unit22.Sector Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

def tariff : ℚ := 344117/1000000
def wall : ℚ := 1-2*upperBound
def ratio : ℚ := (1+wall^2-(4*upperBound)^2)/(2*wall)

private theorem cos_check :
    Exact.Interval.RationalTrig.checkCosTurn (tariff/2) (-2) (ratio-1/10^12) = true := by native_decide

private theorem cos_strict : Real.cos (Real.pi*(tariff:ℝ)) < (ratio:ℝ) := by
  have lim := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ cos_check).2
  have eq : 2*Real.pi*((tariff/2:ℚ):ℝ)=Real.pi*(tariff:ℝ) := by push_cast; ring
  rw [eq] at lim
  push_cast at lim
  linarith

private theorem cosine_band {x : ℝ} (lo : (tariff:ℝ) ≤ x) (hi : x ≤ 1-(tariff:ℝ)) :
    |Real.cos (Real.pi*x)| ≤ Real.cos (Real.pi*(tariff:ℝ)) := by
  have h0 : (0:ℝ) ≤ (tariff:ℝ) := by norm_num [tariff]
  have cmp (y : ℝ) (yl : (tariff:ℝ) ≤ y) (yh : y ≤ 1) :
      Real.cos (Real.pi*y) ≤ Real.cos (Real.pi*(tariff:ℝ)) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
    · simpa using mul_le_mul_of_nonneg_left yh Real.pi_pos.le
    · exact mul_le_mul_of_nonneg_left yl Real.pi_pos.le
  have l := cmp x lo (by linarith)
  have r := cmp (1-x) (by linarith) (by linarith)
  rw [show Real.pi*(1-x)=Real.pi-Real.pi*x by ring,Real.cos_pi_sub] at r
  exact abs_le.mpr ⟨by linarith,l⟩

private theorem sum_distances (δ : ℝ) (m : Point) :
    sqDist (boundaryPoint (-δ/2)) m + sqDist (boundaryPoint (δ/2)) m =
      2*(1+sqNorm m-2*m.1*Real.cos (Real.pi*δ)) := by
  dsimp [sqDist,sqNorm,boundaryPoint]
  rw [show 2*Real.pi*(-δ/2)=-(Real.pi*δ) by ring,
    show 2*Real.pi*(δ/2)=Real.pi*δ by ring,Real.cos_neg,Real.sin_neg]
  nlinarith only [Real.sin_sq_add_cos_sq (Real.pi*δ)]

theorem arc_bound {p : Nat → Point} {u : Nat → ℝ} (lift : Lift p u) (start k m a : Nat)
    (branch : (k:ℚ)*turnCap<1-tariff) (unit : a<17)
    (left : length (vsub (p (start%17)) (p m)) ≤ 4*(upperBound:ℝ))
    (right : length (vsub (p ((start+k)%17)) (p m)) ≤ 4*(upperBound:ℝ))
    (near : length (vsub (p a) (p m)) ≤ 2*(upperBound:ℝ)) :
    u (start+k)-u start ≤ (tariff:ℝ) := by
  let δ := u (start+k)-u start
  let M := frame p u start k m
  let d := length M
  have same : length M=length (p m) := by
    dsimp [M,frame,length]
    rw [sqNorm_rotatePoint]
  have unitA : length (p a)=1 := by
    have eq := lift.point a
    rw [Nat.mod_eq_of_lt unit] at eq
    rw [eq,length,boundaryPoint_sqNorm,Real.sqrt_one]
  have away : (wall:ℝ) ≤ d := by
    have tri := length_vsub_triangle (p a) (p m) (0,0)
    simp only [vsub,sub_zero,Prod.mk.eta] at tri
    change length (p a) ≤ length (vsub (p a) (p m))+length (p m) at tri
    rw [unitA] at tri
    change (wall:ℝ) ≤ length M
    rw [same]
    simp only [wall, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat]
    linarith only [tri,near]
  have leftP : frame p u start k (start%17)=boundaryPoint (-δ/2) := by
    have h := relative_anchor lift start k 0
    simp only [Nat.add_zero] at h
    rw [h]
    apply congrArg boundaryPoint
    dsimp [δ,mid]
    ring
  have rightP : frame p u start k ((start+k)%17)=boundaryPoint (δ/2) := by
    rw [relative_anchor lift start k k]
    apply congrArg boundaryPoint
    dsimp [δ,mid]
    ring
  have sq (v : Nat) (hd : length (vsub (p v) (p m)) ≤ 4*(upperBound:ℝ)) :
      sqDist (frame p u start k v) M ≤ (4*(upperBound:ℝ))^2 := by
    have close := (frame_rod u start k v m).trans_le hd
    have ss := (sq_le_sq₀ (length_nonneg _) (by norm_num [upperBound] : 0≤4*(upperBound:ℝ))).mpr close
    rwa [length_sq] at ss
  have l := sq _ left
  have r := sq _ right
  rw [leftP] at l
  rw [rightP] at r
  have average := add_le_add l r
  rw [sum_distances,← length_sq] at average
  change 2*(1+d^2-2*M.1*Real.cos (Real.pi*δ)) ≤ _ at average
  by_contra! large
  have upper := (lift_span lift start k).2
  have ubr : (k:ℝ)*(turnCap:ℝ)<1-(tariff:ℝ) := by exact_mod_cast branch
  have cb := cosine_band (show (tariff:ℝ)≤δ from large.le) (show δ ≤1-(tariff:ℝ) from upper.trans ubr.le)
  have component : |M.1| ≤ d := by
    apply (sq_le_sq₀ (abs_nonneg _) (length_nonneg _)).mp
    rw [sq_abs]
    rw [length_sq]
    dsimp [sqNorm]
    linarith [sq_nonneg M.2]
  have inner : M.1*Real.cos (Real.pi*δ) ≤ d*Real.cos (Real.pi*(tariff:ℝ)) := by
    calc
      _ ≤ |M.1*Real.cos (Real.pi*δ)| := le_abs_self _
      _ = |M.1| * |Real.cos (Real.pi*δ)| := abs_mul _ _
      _ ≤ _ := mul_le_mul component cb (abs_nonneg _) (length_nonneg _)
  have dp : 0<d := lt_of_lt_of_le (by norm_num [wall,upperBound] : (0:ℝ)<wall) away
  have strict := mul_lt_mul_of_pos_left cos_strict dp
  have monotone : 2*d*(ratio:ℝ) ≤ 1+d^2-(4*(upperBound:ℝ))^2 := by
    have base : 1-(4*(upperBound:ℝ))^2 ≤ (wall:ℝ)^2 := by norm_num [wall,upperBound]
    have mm := mul_le_mul_of_nonneg_right away (by norm_num [wall,upperBound] : (0:ℝ)≤wall)
    have nonneg := mul_nonneg (sub_nonneg.mpr away)
      (show 0≤d*(wall:ℝ)-(1-(4*(upperBound:ℝ))^2) by nlinarith)
    norm_num [ratio,wall,upperBound] at nonneg ⊢
    nlinarith
  nlinarith only [average,inner,strict,monotone]

structure Witness where
  middle : Nat
  anchor : Nat
  firstPath : Nat
  lastPath : Nat
  middlePath : Nat
  deriving Inhabited, Repr

def check (w : Witness) (es : List (Nat × Nat)) (start k : Nat) : Bool :=
  decide (w.anchor<17 ∧ (k:ℚ)*turnCap<1-tariff) &&
  checkPath es ⟨start%17,w.middle,0,4⟩ w.firstPath &&
  checkPath es ⟨(start+k)%17,w.middle,0,4⟩ w.lastPath &&
  checkPath es ⟨w.anchor,w.middle,0,2⟩ w.middlePath

theorem sound {p : Nat → Point} {u : Nat → ℝ} (h : Lift p u) (w : Witness) (es : List (Nat × Nat))
    (start k : Nat) (edges : ∀ e ∈ es, length (vsub (p e.1) (p e.2)) ≤ (upperBound : ℝ))
    (ok : check w es start k = true) : u (start+k)-u start ≤ (tariff:ℝ) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨a,b⟩,l⟩,r⟩,m⟩ := ok
  have hu : 0 ≤ (upperBound:ℝ) := by norm_num [upperBound]
  exact arc_bound h start k w.middle w.anchor b a (checkPath_sound hu edges l)
    (checkPath_sound hu edges r) (checkPath_sound hu edges m)

end DiskCovering.N29.Lower.B17.B17Unit22.RadialChord
