module

public import DiskCovering.N24.Lower.B14.M23Bounds

@[expose] public section

namespace DiskCovering.N24.Lower.B14.M23Edge
open DiskCovering.Geometry.Basic (Rotation cross dot length sqNorm)
open Exact.Interval

def left (s : Bounds) : Bounds := ⟨s.lo,(s.lo+s.hi)/2⟩
def right (s : Bounds) : Bounds := ⟨(s.lo+s.hi)/2,s.hi⟩
def clipped (t h : Bounds) : Bounds := ⟨h.lo,min h.hi (q0-t.lo)⟩
def empty (v t h : Bounds) : Bool :=
  decide (0≤v.lo ∧ 0≤t.lo ∧ 0≤h.lo ∧
    (1<v.lo^2+t.lo^2 ∨ q0<h.lo+t.lo ∨ t.hi*h.hi<v.lo^2))

def checkTree (v : Bounds) (cap : ℚ) : Nat → Bounds → Bounds → Bool
  | 0,t,h => empty v t h || leaf v t (clipped t h) cap
  | k+1,t,h => empty v t h ||
    let c := clipped t h
    leaf v t c cap || (if (t.hi-t.lo)*q0≥c.hi-c.lo then
      checkTree v cap k (left t) c && checkTree v cap k (right t) c else
      checkTree v cap k t (left c) && checkTree v cap k t (right c))

noncomputable section
private theorem split_box {s : Bounds} {z : ℝ} (h : Contains s z) :
    Contains (left s) z ∨ Contains (right s) z := by
  by_cases m : z≤(((s.lo+s.hi)/2:ℚ):ℝ)
  · exact Or.inl ⟨h.1,m⟩
  · exact Or.inr ⟨le_of_not_ge m,h.2⟩

private theorem impossible {a b : Point} (F : Frame (q0:ℝ) a b) {v t h : Bounds}
    (V : Contains v F.v) (T : Contains t F.t) (H : Contains h F.h) (e : empty v t h=true) :
    False := by
  obtain ⟨vl,tl,hl,w⟩ := of_decide_eq_true e
  have hv : (v.lo:ℝ)^2≤F.v^2 := by simpa [nonnegativePowBounds] using (nonnegativePowBounds_contains vl V 2).1
  have ht : (t.lo:ℝ)^2≤F.t^2 := by simpa [nonnegativePowBounds] using (nonnegativePowBounds_contains tl T 2).1
  rcases w with cut|cut|cut
  · have c : 1<(v.lo:ℝ)^2+(t.lo:ℝ)^2 := by exact_mod_cast cut
    linarith only [c,hv,ht,F.ball]
  · have c : (q0:ℝ)<(h.lo:ℝ)+(t.lo:ℝ) := by exact_mod_cast cut
    linarith only [c,T.1,H.1,F.maximum]
  · have c : (t.hi:ℝ)*(h.hi:ℝ)<(v.lo:ℝ)^2 := by exact_mod_cast cut
    have p := mul_le_mul T.2 H.2 F.h_pos.le (F.t_pos.le.trans T.2)
    nlinarith only [c,p,F.wall,hv]

theorem checkTree_sound {a b : Point} (F : Frame (q0:ℝ) a b) {v : Bounds} {cap : ℚ}
    (V : Contains v F.v) (k : Nat) {t h : Bounds} (T : Contains t F.t)
    (H : Contains h F.h) (ok : checkTree v cap k t h=true) :
    Prices F.v F.h (Real.arctan (2*F.v*F.h/dot a b)) (cap:ℝ) := by
  have clip {t h : Bounds} (T : Contains t F.t) (H : Contains h F.h) :
      Contains (clipped t h) F.h := by
    refine ⟨H.1,?_⟩
    change _≤((min h.hi (q0-t.lo):ℚ):ℝ)
    have mx : F.h + (t.lo : ℝ) ≤ (q0 : ℝ) :=
      (add_le_add (le_refl F.h) T.1).trans F.maximum
    simpa only [Rat.cast_min, Rat.cast_sub] using
      le_min H.2 (le_sub_iff_add_le.mpr mx)
  induction k generalizing t h with
  | zero =>
    rcases Bool.or_eq_true_iff.mp ok with e|p
    · exact (impossible F V T H e).elim
    · exact leaf_sound F V T (clip T H) p
  | succ k ih =>
    simp only [checkTree,Bool.or_eq_true] at ok
    rcases ok with e|p|s
    · exact (impossible F V T H e).elim
    · exact leaf_sound F V T (clip T H) p
    · split at s <;> obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp s
      · rcases split_box T with tl|tr
        · exact ih tl (clip T H) l
        · exact ih tr (clip T H) r
      · rcases split_box (clip T H) with hl|hr
        · exact ih T hl l
        · exact ih T hr r

theorem dot_pos {a b : Point} (F : Frame (q0:ℝ) a b) : 0<dot a b := by
  have ht : F.t≤1 := by
    by_contra! h
    nlinarith only [mul_pos (sub_pos.mpr h) (by linarith [F.t_pos] : 0<F.t+1),F.ball,sq_nonneg F.v]
  have hh : F.h≤(q0:ℝ) := by linarith only [F.maximum,F.t_pos]
  have pr := mul_le_mul ht hh F.h_pos.le (by norm_num : (0:ℝ)≤1)
  have c : 0<(q0:ℝ)^2-2*(q0:ℝ)-1 := by norm_num [q0]
  nlinarith only [F.dot_eq,F.ball,pr,c]

theorem signed_value {a b : Point} (F : Frame (q0:ℝ) a b) :
    DiskCovering.Geometry.Basic.SignedAngle.value a b=Real.arctan (2*F.v*F.h/dot a b) := by
  have dp := dot_pos F
  have hp := DiskCovering.Geometry.Basic.SignedAngle.norm_pos_of_dot_pos dp
  have aa : 0<dot a a := by simpa [dot,sqNorm,pow_two] using hp
  have H := DiskCovering.Geometry.Basic.SignedAngle.value_eq_halfPlane_sub aa dp
  dsimp only at H
  rw [DiskCovering.Geometry.Basic.Rotation.align_axis] at H
  have axis (hp : 0<sqNorm a) : ((DiskCovering.Geometry.Basic.Rotation.align a hp).apply b).2=cross a b/length a := by
    dsimp [DiskCovering.Geometry.Basic.Rotation.align,DiskCovering.Geometry.Basic.Rotation.apply,cross,length]; ring
  rw [DiskCovering.Geometry.Basic.SignedAngle.axisPhase,DiskCovering.Geometry.Basic.SignedAngle.axisPhase,DiskCovering.Geometry.Basic.SignedAngle.align_first,axis] at H
  simp only [zero_div,Real.arctan_zero,sub_zero] at H
  rw [H]
  congr 1
  rw [F.cross_eq]
  have len_ne : length a ≠ 0 := (show 0 < length a from Real.sqrt_pos.mpr hp).ne'
  field_simp [len_ne, dp.ne']

end
end DiskCovering.N24.Lower.B14.M23Edge
