module

public import DiskCovering.N29.Lower.B17.K11.JetFee

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped BigOperators

def room (k : Kind) (p q : Bool) (B : FaceBox) (price : Vector ℚ 5) :=
  lower (charged k p q B price)+tol (tag k)-(if k=.shell then shellCap B.old else fixedCap B.old)
def debit (k : Kind) (p q : Bool) (B : FaceBox) (price : Vector ℚ 5) (depth : ℕ) :=
  if k=.shell then
    decide (∀ i : Fin 2,(angleRow B.old (R (i.castAdd 1))).check B.old (R (i.castAdd 1))=true) &&
      (if p then momentRun B.old (room k p q B price) ⟨B.old.lo-eccentricity,2⟩ depth else decide (0≤room k p q B price))
  else decide ((∀ i,(angleRow B.old (R i)).check B.old (R i)=true) ∧ 0≤room k p q B price)
def funded (k : Kind) (p q : Bool) (B : FaceBox) (price : Vector ℚ 5) (depth : ℕ) :=
  decide (∀ i,0≤price.get i) && debit k p q B price depth

theorem funded_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} (hit : Inside B t)
    (e : Edges t) (m : MarkDebit k p t l y) {price : Vector ℚ 5} {depth : ℕ} (ok : funded k p q B price depth=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := by
  obtain ⟨check,ok⟩:=Bool.and_eq_true_iff.mp ok
  have incoming:=income_lower (k:=k) (p:=p) (q:=q) hit e price (of_decide_eq_true check)
  by_cases kind : k=.shell
  · subst k
    obtain ⟨rs,pr⟩ := Bool.and_eq_true_iff.mp ok
    have rows := of_decide_eq_true rs
    have each (i : Fin 2) := mul_le_mul_of_nonneg_left
      ((angleRow B.old (R (i.castAdd 1))).sound (rows i) hit.2.1)
      (show 0≤(w (i.castAdd 1):ℝ) by exact_mod_cast (price_checks.1 _).1)
    have fixed : shellPay t.a≤(shellCap B.old:ℝ) := by
      unfold shellPay shellCap bound;push_cast;exact add_le_add (each 0) (each 1)
    have pay : (if p then markPay t.a l y else 0)≤(room .shell p q B price:ℝ) := by
      cases p with
      | false => simpa using (show 0≤(room .shell false q B price:ℝ) by exact_mod_cast of_decide_eq_true pr)
      | true =>
        obtain ⟨a,b,c,d⟩ := m rfl rfl
        exact moment_sound depth pr hit.2.1
          ⟨by
            change ((B.old.lo-eccentricity:ℚ):ℝ)≤l
            push_cast
            have h : (B.old.lo:ℝ)≤t.a := hit.2.1.1
            simpa only [eccentricity,Rat.cast_sub,Rat.cast_ofNat] using
              (sub_le_sub_right h (eccentricity:ℝ)).trans a,by simpa using b⟩ c d
    simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income,ite_true] at incoming
    simp only [room,tag,ite_true,Rat.cast_sub,Rat.cast_add] at pay
    simp only [fee,ite_true,shellLocal,tag]
    linarith only [incoming,fixed,pay]
  · rw [debit,ite_eq_right kind] at ok
    obtain ⟨rows,margin⟩ := of_decide_eq_true ok
    have pay := owner_bound hit.2.1 rows
    have bound : (0:ℝ)≤(room k p q B price:ℝ) := by exact_mod_cast margin
    simp only [room,kind,ite_false,Rat.cast_sub,Rat.cast_add] at bound
    simp only [DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Centered.income,kind,ite_false] at incoming
    simp only [fee,kind,ite_false,ordinaryNet]
    linarith only [incoming,pay,bound]

def options (s : Vector ℚ 5) (income : Form) (rows : Vector Form 5) :=
  let balance:=sub income (sumForms (Vector.ofFn (fun i=>times (s.get i) (rows.get i))))
  (List.finRange 5).flatMap fun i=>(List.finRange 5).map fun j=>
    let g:=(rows.get i).grad.get j
    let delta:=if g=0 then 0 else max 0 (balance.grad.get j/g)
    Vector.ofFn (fun k=>if k=i then s.get i+delta else s.get k)

def fit (income : Form) (rows : Vector Form 5) (rounds : ℕ) : Vector ℚ 5 :=
  match rounds with
  | 0=>Vector.replicate 5 0
  | n+1=>
    let s:=fit income rows n
    let score (p : Vector ℚ 5):=lower (sub income (sumForms (Vector.ofFn (fun i=>times (p.get i) (rows.get i)))))
    ((options s income rows).foldl (fun best p=>if best.1<score p then (score p,p) else best) (score s,s)).2

def automatic (k : Kind) (p q : Bool) (B : FaceBox) (d : ℕ) :=
  funded k p q B (fit (incomeForm k p q B) (forms B) 3) d
theorem automatic_sound {k : Kind} {p q : Bool} {B : FaceBox} {t : Vars} {l y : ℝ} (hit : Inside B t)
    (e : Edges t) (m : MarkDebit k p t l y) {d : ℕ} (ok : automatic k p q B d=true) :
    -(tol (tag k):ℝ)≤fee k p q t l y := funded_sound hit e m ok

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
