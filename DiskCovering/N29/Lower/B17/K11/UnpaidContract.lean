module

public import DiskCovering.N29.Lower.B17.K11.OriginalLinePay
public import DiskCovering.N29.Lower.B17.K11.AdvanceData
public import DiskCovering.N29.Lower.B17.K11.JetContract
meta import DiskCovering.N29.Lower.B17.K11.OriginalLinePay
meta import DiskCovering.N29.Lower.B17.K11.AdvanceData
meta import DiskCovering.N29.Lower.B17.K11.JetContract

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine
open scoped Classical

def capRaw (i : Nat) := (anglePacked[i/6]?.getD 0 >>> (35*(i%6)))%(2^35)
def angleMass (i : Nat) : ℚ:=(capRaw i:ℚ)/binary
theorem angular_table : anglePacked.size=342 ∧ ∀ i : Fin 2048,(angleRow (cell i.val) B18.Classification.Eighteen.Chord.q).upper≤angleMass i.val := by
  native_decide

theorem line_bound {L : Line} {B : Bounds} {a : ℝ} (h : Contains B a) (ok : supportsFor angleMass L B=true) :
    beta B18.Classification.Eighteen.Chord.q a≤(ceiling L:ℝ) ∧ beta B18.Classification.Eighteen.Chord.q a≤(rate L:ℝ)*a+(constant L:ℝ) := by
  apply physical_support (mass:=angleMass) _ h ok
  intro i hit
  have check:= (of_decide_eq_true (table_bound.2 i)).1 (2:Fin 3)
  rw [price_checks.2.1.1] at check
  exact ((angleRow (cell i.val) B18.Classification.Eighteen.Chord.q).sound check hit).trans (by exact_mod_cast angular_table.2 i)

def slotLine (v : Fin 5) (B : FaceBox) (L : Line) := plus (times (rate L) (input B v)) (val (constant L))
def joint (k : Kind) (B : FaceBox) (a b : Line) :=
  plus (plus (slotLine 1 B a) (slotLine 2 B b))
    (plus (val (if k=.jump then 58/100 else 0)) (sub (input B 3) (input B 4)))
def restrictions (k : Kind) (B : FaceBox) : List Form :=
  let a:=supportFor capRaw B.old
  let b:=supportFor capRaw B.new
  if supportsFor angleMass a B.old && supportsFor angleMass b B.new then [joint k B a b] else []

theorem rows_sound {B : FaceBox} {k : Kind} {p q : Bool} {t : Vars}
    (h : Inside B t) (extra : Extra k p q t) (kind : k≠.shell) {f : Form} (mem : f∈restrictions k B) :
    0≤(majorant f:ℝ)+lpart f (normalized B t) := by
  let a:=supportFor capRaw B.old
  let b:=supportFor capRaw B.new
  by_cases valid : (supportsFor angleMass a B.old && supportsFor angleMass b B.new)=true
  · have id : f=joint k B a b:=by simpa [restrictions,a,b,valid] using mem
    subst f
    obtain ⟨ca,cb⟩:=Bool.and_eq_true_iff.mp valid
    have first:=(line_bound h.2.1 ca).2;have second:=(line_bound h.2.2.1 cb).2
    have turn:=(extra.2.2 kind).2
    let m:ℚ:=if k=.jump then 58/100 else 0
    have realMark : (m:ℝ)=(if k=.jump then (58/100:ℝ) else 0):=by dsimp [m];split <;> norm_num
    have flo:=plus_sound (times_sound (rate a) ((normalizes h).2 1)) (val_sound (constant a) (normalized B t))
    have fhi:=plus_sound (times_sound (rate b) ((normalizes h).2 2)) (val_sound (constant b) (normalized B t))
    have v:=plus_sound (plus_sound flo fhi) (plus_sound (val_sound m (normalized B t))
      (sub_sound ((normalizes h).2 3) ((normalizes h).2 4)))
    have hi:=(abs_le.mp v).2
    change (rate a:ℝ)*t.a+(constant a:ℝ)+((rate b:ℝ)*t.b+(constant b:ℝ))+((m:ℝ)+(t.u-t.v))-
      (((joint k B a b).center:ℝ)+lpart (joint k B a b) (normalized B t))≤(joint k B a b).error at hi
    unfold majorant;push_cast;rw [←realMark] at turn;linarith only [first,second,turn,hi]
  · simp [restrictions,a,b,valid] at mem

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open scoped Classical BigOperators

def feeRow (k : Kind) (p q : Bool) (B : FaceBox) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) :=
  sub (val (-tol (tag k))) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.netForm k p q B L)

def necessaryRows (k : Kind) (p q : Bool) (B : FaceBox) (L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line) :=
  (restrictions B++[sub (input B 4) (input B 3),feeRow k p q B L])++DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine.restrictions k B

def region (k : Kind) (p q : Bool) (B : FaceBox) :=
  if k=.shell then contracted B else
    let L:=DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.support B.old
    if DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supports L B.old then passes (necessaryRows k p q B L) initial 3 else contracted B

theorem majorizes {f : Form} {x : Fin 5→ℝ} {v : ℝ} (h : Holds f x v) (p : 0≤v) :
    0≤(majorant f:ℝ)+lpart f x := by
  have hi:=(abs_le.mp h).2
  unfold majorant;push_cast;linarith only [p,hi]

theorem rows_if_unpaid {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} {L : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.Line}
    (h : Inside B t) (e : Edges t) (extra : Extra k p q t) (kind : k≠.shell)
    (valid : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supports L B.old=true) (under : fee k p q t l y< -(tol (tag k):ℝ)) :
    ∀ f∈necessaryRows k p q B L,0≤(majorant f:ℝ)+lpart f (normalized B t) := by
  intro f seen
  rcases List.mem_append.mp seen with «prefix»|turn
  · rcases List.mem_append.mp «prefix» with geometric|advanced
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp geometric;exact necessary h e j
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at advanced
      rcases advanced with rfl|rfl
      · exact majorizes (sub_sound ((normalizes h).2 4) ((normalizes h).2 3)) (extra.2.2 kind).1
      · have raw : Holds (input B 1) (normalized B t) t.a := (normalizes h).2 1
        have affine:=plus_sound (times_sound (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.rate L) raw)
          (val_sound (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.constant L) (normalized B t))
        have bound:=(DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.line_sound h.2.1 valid).2
        have total:=sub_sound (val_sound (-tol (tag k)) (normalized B t))
          (sub_sound (income_sound k p q h) affine)
        apply majorizes total
        simp only [fee,kind,ite_false,ordinaryNet] at under
        simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income,kind,ite_false,Rat.cast_neg]
        linarith only [under,bound]
  · exact DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.AdvanceLine.rows_sound h extra kind turn

theorem necessary_if_unpaid {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} (h : Inside B t)
    (e : Edges t) (extra : Extra k p q t) (under : fee k p q t l y< -(tol (tag k):ℝ)) :
    Admits (region k p q B) (normalized B t) := by
  by_cases kind : k=.shell
  · simpa [region,kind] using original_contract h e
  let L:=DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.support B.old
  by_cases valid : DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supports L B.old=true
  · simp only [region,kind,ite_false,show DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.supports (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine.support B.old) B.old=true from valid,ite_true]
    apply passes_safe
    · intro i;simpa [initial,Vector.get] using abs_le.mp ((normalizes h).1 i)
    · exact rows_if_unpaid h e extra kind valid under
  · simpa [region,kind,valid,L] using original_contract h e

theorem projected_payment {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} (h : Inside B t)
    (e : Edges t) (extra : Extra k p q t) :
    -(tol (tag k):ℝ)≤fee k p q t l y ∨ Inside (fromNormal B (region k p q B)) t := by
  by_cases feeOK : -(tol (tag k):ℝ)≤fee k p q t l y
  · exact Or.inl feeOK
  · exact Or.inr (physical_contraction h (necessary_if_unpaid h e extra (lt_of_not_ge feeOK)))

theorem empty_paid {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} (h : Inside B t)
    (e : Edges t) (extra : Extra k p q t) (done : empty (region k p q B)=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  by_contra! under
  exact empty_excludes (necessary_if_unpaid h e extra under) done

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Unpaid
