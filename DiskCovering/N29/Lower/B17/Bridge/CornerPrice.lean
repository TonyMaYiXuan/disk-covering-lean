module

public import DiskCovering.N29.Lower.B17.Bridge.Corner
meta import DiskCovering.N29.Lower.B17.Bridge.Corner

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_nonneg vsub)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval Geometry.Circle.HarmonicCapTree K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open scoped Classical

def eta : ℚ := 477/1000
def angular : Bounds := ⟨0,6283186/1000000⟩
def bank (D W : Bounds) (fee : ℚ) :=
  let c := trig true W
  let s := max 0 (trig false W).hi
  let budget := fee-eta*W.hi
  decide (max 4 (8*(1-c.lo))<D.lo ∨
    0≤budget ∧ (2*s≤budget ∨ (0<1-c.hi ∧ D.hi*s≤4*(1-c.hi)*budget)))
def run (D : Bounds) (fee : ℚ) (W : Bounds) : ℕ→Bool
  | 0 => bank D W fee
  | k+1 => bank D W fee || (run D fee (leftHalf W) k && run D fee (rightHalf W) k)

def squaredBand : Bounds := ⟨7,29/4⟩
def capPrice : ℚ := 27/10
theorem sample : run squaredBand capPrice angular 11=true := by native_decide

noncomputable section
theorem sound {P A Z B : Point} (h : Metric P A Z B) {D W : Bounds} (fee : ℚ)
    (d : Contains D (sqDist A B)) (w : Contains W (omega P A Z B)) (k : ℕ) (ok : run D fee W k=true) :
    orient P A B/2+(eta:ℝ)*omega P A Z B≤(fee:ℝ) := by
  let a := length (vsub A P)
  let b := length (vsub B P)
  let theta := omega P A Z B
  let T := orient P A B/2
  have ap : 0≤a*b := mul_nonneg (length_nonneg _) (length_nonneg _)
  have ab : a*b≤4 := by
    have v := mul_le_mul h.leftRod h.rightRod (length_nonneg _) (show (0:ℝ)≤2 by norm_num)
    norm_num at v;exact v
  have leaf {S : Bounds} (ws : Contains S theta) (ck : bank D S fee=true) :
      T+(eta:ℝ)*theta≤(fee:ℝ) := by
    let s := max 0 (trig false S).hi
    let room := fee-eta*S.hi
    have zero : (0:ℝ)≤(s:ℝ) := by exact_mod_cast (le_max_left 0 (trig false S).hi)
    have sl := (trig_sound false ws).2
    have clo := (trig_sound true ws).1
    have chi := (trig_sound true ws).2
    change Real.sin theta≤((trig false S).hi:ℝ) at sl
    change ((trig true S).lo:ℝ)≤Real.cos theta at clo
    change Real.cos theta≤((trig true S).hi:ℝ) at chi
    have su : Real.sin theta≤(s:ℝ) := sl.trans (by exact_mod_cast le_max_right 0 (trig false S).hi)
    have area : 2*T≤a*b*(s:ℝ) := by
      have eq : a*b*Real.sin theta=2*T := by change _=2*(orient P A B/2);rw [h.area];ring
      rw [←eq];exact mul_le_mul_of_nonneg_left su ap
    have offered : (eta:ℝ)*theta+(room:ℝ)≤(fee:ℝ) := by
      have angle := mul_le_mul_of_nonneg_left ws.2 (show 0≤(eta:ℝ) by norm_num [eta])
      dsimp [room];push_cast;linarith only [angle]
    rcases of_decide_eq_true ck with outside|⟨room0,flat|⟨pn,limit⟩⟩
    · have out : max 4 (8*(1-((trig true S).lo:ℝ)))<(D.lo:ℝ) := by exact_mod_cast outside
      have upper := h.upper.trans (max_le_max_left 4 (show 8*(1-Real.cos theta)≤8*(1-((trig true S).lo:ℝ)) by linarith only [clo]))
      exact (not_lt_of_ge upper (out.trans_le d.1)).elim
    · have ct : 2*(s:ℝ)≤(room:ℝ) := by exact_mod_cast flat
      have flat2 := mul_le_mul_of_nonneg_right ab zero
      linarith only [flat2,area,ct,offered]
    · let f := 1-((trig true S).hi:ℝ)
      have pos : 0<f := by
        have h := (Rat.cast_lt (K:=ℝ)).mpr pn
        simpa only [f,Rat.cast_zero,Rat.cast_sub,Rat.cast_one] using h
      have cost : (D.hi:ℝ)*(s:ℝ)≤4*f*(room:ℝ) := by
        have h := (Rat.cast_le (K:=ℝ)).mpr limit
        simpa only [f,s,room,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_ofNat] using h
      have roomPaid : T≤(room:ℝ) := by
        have low := h.lower
        change 2*a*b*(1-Real.cos theta)≤sqDist A B at low
        have one : 2*a*b*f≤sqDist A B := (mul_le_mul_of_nonneg_left (by dsimp [f];linarith only [chi])
          (show 0≤2*a*b by nlinarith only [ap])).trans low
        have two := mul_le_mul_of_nonneg_right (one.trans d.2) zero
        have three := mul_le_mul_of_nonneg_right area pos.le
        by_contra! high
        nlinarith only [two,three,cost,mul_pos pos (sub_pos.mpr high)]
      linarith only [roomPaid,offered]
  induction k generalizing W with
  | zero => exact leaf w ok
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with stop|grow
    · exact leaf w stop
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp grow
    rcases midpoint_cases w with left|right
    · exact ih left l
    · exact ih right r

def Paid (P A Z B : Point) : Prop :=
  Metric P A Z B ∧ (Contains squaredBand (sqDist A B) →
    orient P A B/2+(eta:ℝ)*omega P A Z B≤(capPrice:ℝ))

theorem original {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) {z p : Fin n} (zo : z∉positiveOwners d) (po : p∉positiveOwners d) (zp : z≠p)
    (T : DiskCovering.N29.Lower.B17.Classification.SeventeenFourBridge.Exit.ShortChart D hb z p) : ChartWith Paid D hb z p := by
  obtain ⟨a,t,small,fit,actual,left,right,m⟩ := DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.original D hb M cap zo po zp T
  refine ⟨a,t,small,fit,actual,left,right,m,fun band => sound m capPrice band ?_ 11 sample⟩
  refine ⟨by simpa [angular] using m.bounds.1.le,?_⟩
  have lim := m.bounds.2;norm_num [angular];linarith only [lim,Real.pi_lt_d6]

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner.Price
