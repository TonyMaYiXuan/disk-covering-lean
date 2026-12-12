module

public import DiskCovering.N29.Lower.B17.K11.OriginalLine

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open scoped Classical BigOperators

def radialForm (L : Line) (B : FaceBox) := plus (times (rate L) (input B 1)) (val (constant L))
def netForm (k : Kind) (p q : Bool) (B : FaceBox) (L : Line) := sub (incomeForm k p q B) (radialForm L B)
def lowerPaid (k : Kind) (p q : Bool) (B : FaceBox) (L : Line) (v : Vector ℚ 5) :=
  lower (sub (netForm k p q B L) (sumForms (Vector.ofFn (fun i=>times (v.get i) ((forms B).get i)))))
def chargedAt (k : Kind) (p q : Bool) (B : FaceBox) (L : Line) (v : Vector ℚ 5) :=
  decide ((∀ i,0≤v.get i) ∧ -(tol (tag k))≤lowerPaid k p q B L v)

theorem chargedAt_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (other : k≠.shell) (hit : Inside B t) (geom : Edges t) {L : Line} (lineOK : supports L B.old=true)
    {v : Vector ℚ 5} (paid : chargedAt k p q B L v=true) : -(tol (tag k):ℝ)≤fee k p q t l y := by
  unfold chargedAt at paid
  obtain ⟨sign,price⟩:=of_decide_eq_true paid
  have radius : Holds (input B 1) (normalized B t) t.a:=(normalizes hit).2 1
  have affine:=plus_sound (times_sound (rate L) radius) (val_sound (constant L) (normalized B t))
  have «local»:=sub_sound (income_sound k p q hit) affine
  let vals:=fun i : Fin 5=>(v.get i:ℝ)*(rows t).get i
  have cost : 0≤∑ i,vals i:=Finset.sum_nonneg (fun i _=>mul_nonneg (by exact_mod_cast sign i) (DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet.feasible geom i))
  have sum : Holds (sumForms (Vector.ofFn (fun i=>times (v.get i) ((forms B).get i)))) (normalized B t) (∑ i,vals i):=by
    apply sum_sound
    intro i
    simpa only [get_ofFn,vals] using times_sound (v.get i) (enclose hit i)
  have fit := (abs_le.mp (reach (normalizes hit).1 (sub_sound «local» sum))).1
  let Z:=sub (netForm k p q B L) (sumForms (Vector.ofFn (fun i=>times (v.get i) ((forms B).get i))))
  change -(rad Z:ℝ)≤DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income k p q t-((rate L:ℝ)*t.a+(constant L:ℝ))-(∑ i,vals i)-(Z.center:ℝ) at fit
  have lo : -(tol (tag k):ℝ)≤(Z.center:ℝ)-(rad Z:ℝ):=by exact_mod_cast price
  have upper := (line_sound hit.2.1 lineOK).2
  change 0≤∑ i,vals i at cost
  simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income,other,ite_false] at fit
  simp only [fee,other,ite_false,ordinaryNet]
  linarith only [fit,lo,cost,upper]

def paid (k : Kind) (p q : Bool) (B : FaceBox) : Bool :=
  if k=.shell then false else
    let L:=support B.old
    supports L B.old && (chargedAt k p q B L (Vector.replicate 5 0) ||
       chargedAt k p q B L (fit (netForm k p q B L) (forms B) 3))

theorem paid_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ}
    (hit : Inside B t) (e : Edges t) (ok : paid k p q B=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  by_cases shell : k=.shell
  · simp [paid,shell] at ok
  rw [paid,ite_eq_right shell] at ok
  obtain ⟨line,br⟩:=Bool.and_eq_true_iff.mp ok
  rcases Bool.or_eq_true_iff.mp br with a|b
  · exact chargedAt_sound shell hit e line a
  · exact chargedAt_sound shell hit e line b

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.OriginalLine
