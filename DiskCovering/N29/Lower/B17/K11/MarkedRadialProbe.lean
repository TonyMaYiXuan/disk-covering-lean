module

public import DiskCovering.N29.Lower.B17.K11.Moments
public import DiskCovering.N29.Lower.B17.K11.MarkedEndpoints
public import DiskCovering.N29.Lower.B17.K11.JetPay
meta import DiskCovering.N29.Lower.B17.K11.MarkedEndpoints
meta import DiskCovering.N29.Lower.B17.K11.JetPay

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark
def firstRadius : Exact.Interval.Bounds:=⟨36081709875/17179869184,72179819479/34359738368⟩
def storedMass : ℚ:=129121914231/68719476736
def storedDepth : Nat:=12
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open scoped Classical

def capCheck (T : Bounds) := decide (∀ i : Fin 2,(angleRow T (R (i.castAdd 1))).check T (R (i.castAdd 1))=true)
def distances (T : Bounds) : Bounds := ⟨T.lo-eccentricity,min 2 (T.hi+eccentricity)⟩
def cover (T : Bounds) (cap : ℚ) (S : Bounds) : Nat→Bool
  | 0=>admissible T S && decide (shellCap T+markedUpper T S≤cap)
  | k+1=>(admissible T S && decide (shellCap T+markedUpper T S≤cap)) ||
    (cover T cap (leftHalf S) k && cover T cap (rightHalf S) k)

theorem cap_sound {T : Bounds} {t : ℝ} (ht : Contains T t) (ck : capCheck T=true) : shellPay t≤(shellCap T:ℝ) := by
  have rows:=of_decide_eq_true ck
  have each (i : Fin 2):=mul_le_mul_of_nonneg_left ((angleRow T (R (i.castAdd 1))).sound (rows i) ht)
    (show 0≤(w (i.castAdd 1):ℝ) by exact_mod_cast (price_checks.1 _).1)
  unfold shellPay shellCap bound;push_cast;exact add_le_add (each 0) (each 1)

theorem cover_sound {T S : Bounds} {bound : ℚ} {t s y : ℝ} (ht : Contains T t) (hs : Contains S s)
    (low : (t-s)^2≤y) (high : y≤(eccentricity:ℝ)^2) (raw : capCheck T=true) (fuel : Nat)
    (ok : cover T bound S fuel=true) : shellPay t+markPay t s y≤(bound:ℝ) := by
  have leaf {S : Bounds} (whereIn : Contains S s) (checked : (admissible T S && decide (shellCap T+markedUpper T S≤bound))=true) :
      shellPay t+markPay t s y≤(bound:ℝ) := by
    obtain ⟨ad,paid⟩:=Bool.and_eq_true_iff.mp checked
    have cost : (shellCap T:ℝ)+(markedUpper T S:ℝ)≤(bound:ℝ):=by exact_mod_cast of_decide_eq_true paid
    exact (add_le_add (cap_sound ht raw) (endpoints ht whereIn low high ad)).trans cost
  induction fuel generalizing S with
  | zero=>exact leaf hs ok
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with accept|both
    · exact leaf hs accept
    · obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp both
      rcases midpoint_cases hs with l|r
      · exact ih l a
      · exact ih r b

theorem radius_range {T : Bounds} {t : Vars} {l y : ℝ} (ht : Contains T t.a)
    (m : MarkDebit .shell true t l y) : Contains (distances T) l := by
  obtain ⟨a,b,h,e⟩:=m rfl rfl
  have E0 : 0≤(eccentricity:ℝ):=by norm_num [eccentricity,B18.Classification.Eighteen.Chord.q]
  have u : l-t.a≤(eccentricity:ℝ) := by
    by_contra! large;have sq:=mul_self_lt_mul_self E0 large;nlinarith only [sq,h,e]
  constructor
  · dsimp [distances];push_cast
    have lo := (sub_le_sub_right ht.1 (eccentricity:ℝ)).trans a
    simpa only [eccentricity,Rat.cast_sub,Rat.cast_ofNat] using lo
  · dsimp [distances];push_cast
    apply le_min b
    have hi : l≤(T.hi:ℝ)+(eccentricity:ℝ) := by linarith only [u,ht.2]
    simpa only [eccentricity,Rat.cast_sub,Rat.cast_ofNat] using hi

def room (q : Bool) (B : FaceBox) (p : Vector ℚ 5) := lower (charged .shell true q B p)+tol 1
def pay (q : Bool) (B : FaceBox) (v : Vector ℚ 5) (fuel : Nat) :=
  (decide (∀ i,0≤v.get i) && capCheck B.old) && cover B.old (room q B v) (distances B.old) fuel

theorem paid {q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} {v : Vector ℚ 5} (h : Inside B t)
    (g : Edges t) (m : MarkDebit .shell true t l y) {d : Nat} (ok : pay q B v d=true) :
    -(tol 1:ℝ)≤fee .shell true q t l y := by
  obtain ⟨left,ck⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨price,angle⟩:=Bool.and_eq_true_iff.mp left
  obtain ⟨_,_,low,high⟩:=m rfl rfl
  have spend:=cover_sound h.2.1 (radius_range h.2.1 m) low high angle d ck
  have income:=income_lower (k:=.shell) (p:=true) (q:=q) h g v (of_decide_eq_true price)
  simp only [fee,ite_true,shellLocal] at *
  simp only [room,DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income,tag,ite_true,Rat.cast_add] at spend income
  linarith only [spend,income]

def attempt (k : Kind) (p q : Bool) (B : FaceBox) (d : Nat) :=
  decide (k=.shell ∧ p=true) && (pay q B (Vector.replicate 5 0) d ||
    pay q B (fit (incomeForm .shell true q B) (forms B) 3) d)

theorem attempt_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} (h : Inside B t)
    (g : Edges t) (m : MarkDebit k p t l y) {d : Nat} (ok : attempt k p q B d=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  obtain ⟨branch,price⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨rfl,rfl⟩:=of_decide_eq_true branch
  rcases Bool.or_eq_true_iff.mp price with a|b
  · exact paid h g m a
  · exact paid h g m b

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open scoped Classical

def originalFace : FaceBox := {markedProbe with old:=firstRadius}
theorem source_cell : capCheck firstRadius=true ∧ cover firstRadius storedMass (distances firstRadius) storedDepth=true ∧
    4/5<room true originalFace (Vector.replicate 5 0)-storedMass := by native_decide

theorem measured_cell {t : Vars} {l y : ℝ} (h : Inside originalFace t) (g : Edges t) (m : MarkDebit .shell true t l y) :
    -(tol 1:ℝ)+4/5<fee .shell true true t l y := by
  obtain ⟨_,_,low,high⟩:=m rfl rfl
  have measured:=cover_sound h.2.1 (radius_range h.2.1 m) low high source_cell.1 storedDepth source_cell.2.1
  have income:=income_lower (k:=.shell) (p:=true) (q:=true) h g (Vector.replicate 5 0) (by intro i; simp [Vector.get])
  have pos : (4/5:ℝ)<(room true originalFace (Vector.replicate 5 0):ℝ)-(storedMass:ℝ) :=by
    have h0 := (Rat.cast_lt (K:=ℝ)).2 source_cell.2.2
    simpa only [Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat] using h0
  simp only [fee,ite_true,shellLocal,DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income,room,Rat.cast_add,tag] at *
  linarith only [measured,income,pos]

def sourcePrice (k : Kind) (p q : Bool) (B : FaceBox) :=
  decide (k=.shell ∧ p=true ∧ firstRadius.lo≤B.old.lo ∧ B.old.hi≤firstRadius.hi ∧
    storedMass≤room q B (Vector.replicate 5 0))

theorem source_paid {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} (h : Inside B t)
    (g : Edges t) (m : MarkDebit k p t l y) (ok : sourcePrice k p q B=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  obtain ⟨rfl,rfl,lo,hi,price⟩:=of_decide_eq_true ok
  have ht : Contains firstRadius t.a:=⟨(by exact_mod_cast lo : (firstRadius.lo:ℝ)≤(B.old.lo:ℝ)).trans h.2.1.1,
    h.2.1.2.trans (by exact_mod_cast hi)⟩
  obtain ⟨_,_,low,high⟩:=m rfl rfl
  have measured:=cover_sound ht (radius_range ht m) low high source_cell.1 storedDepth source_cell.2.1
  have income:=income_lower (k:=.shell) (p:=true) (q:=q) h g (Vector.replicate 5 0) (by intro i; simp [Vector.get])
  have allowance : (storedMass:ℝ)≤(room q B (Vector.replicate 5 0):ℝ):=by exact_mod_cast price
  simp only [fee,ite_true,shellLocal,DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income,room,Rat.cast_add,tag] at *
  linarith only [measured,income,allowance]

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalMark
