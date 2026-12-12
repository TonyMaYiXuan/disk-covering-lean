module

public import DiskCovering.N30.Lower.Candidate.ForcePolynomial

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.FractionCheck

open Upper

structure Fraction where
  num : Formula
  den : Formula

def prod (a b : Formula) : Formula :=
  if a = .rat 1 then b else if b = .rat 1 then a else a.times b

theorem prod_val (z : Root.VectorR) (a b : Formula) :
    (prod a b).val z = a.val z * b.val z := by
  by_cases ha : a=.rat 1
  · simp [prod,ha,Formula.val]
  · by_cases hb : b=.rat 1 <;> simp [prod,ha,hb,Formula.val]

def convert : Formula → Fraction
  | .rat q => ⟨.rat q,.rat 1⟩
  | .param i => ⟨.param i,.rat 1⟩
  | .minus e => let f := convert e; ⟨f.num.minus,f.den⟩
  | .recip e => let f := convert e; ⟨f.den,f.num⟩
  | .times a b =>
    let f := convert a
    let g := convert b
    ⟨prod f.num g.num,prod f.den g.den⟩
  | .plus a b =>
    let f := convert a
    let g := convert b
    if f.den=g.den then ⟨f.num.plus g.num,f.den⟩
    else ⟨(prod f.num g.den).plus (prod g.num f.den),prod f.den g.den⟩

theorem convert_sound {z : Root.VectorR} (hz : Root.IsRoot z) (e : Formula)
    (hc : e.safe = true) : (convert e).den.val z ≠ 0 ∧
    e.val z * (convert e).den.val z = (convert e).num.val z := by
  induction e with
  | rat q => simp [convert, Formula.val]
  | param i => simp [convert, Formula.val]
  | minus a ih =>
    obtain ⟨hd,hv⟩ := ih hc
    exact ⟨hd,by simp only [convert,Formula.val,neg_mul,hv]⟩
  | recip a ih =>
    obtain ⟨hs,hn⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hd,hv⟩ := ih hs
    have ha := DiskCovering.N30.Lower.Exact.RationalProgram.nonzeroCheck_sound hn (Formula.sound hz a hs)
    change (convert a).num.val z ≠ 0 ∧ (a.val z)⁻¹*(convert a).num.val z = (convert a).den.val z
    rw [← hv]
    exact ⟨mul_ne_zero ha hd,by field_simp⟩
  | plus a b ia ib =>
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨had,ha⟩ := ia hs
    obtain ⟨hbd,hb⟩ := ib ht
    by_cases he : (convert a).den=(convert b).den
    · simp only [convert,ite_eq_left he,Formula.val]
      exact ⟨had,by rw [add_mul,ha,he,hb]⟩
    · simp only [convert,ite_eq_right he,Formula.val,prod_val]
      exact ⟨mul_ne_zero had hbd,by rw [← ha,← hb]; ring⟩
  | times a b ia ib =>
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨had,ha⟩ := ia hs
    obtain ⟨hbd,hb⟩ := ib ht
    simp only [convert,Formula.val,prod_val]
    exact ⟨mul_ne_zero had hbd,by rw [← ha,← hb]; ring⟩

def equalAtRoot (a b : Formula) : Bool :=
  let f := convert a
  let g := convert b
  a.safe && b.safe &&
    DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation ((prod f.num g.den).diff (prod g.num f.den)) (.rat 0) 0

theorem equalAtRoot_sound {z : Root.VectorR} (hz : Root.IsRoot z) {a b : Formula}
    (hc : equalAtRoot a b = true) : a.val z=b.val z := by
  obtain ⟨hs,hh⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨hda,hta⟩ := convert_sound hz a ha
  obtain ⟨hdb,htb⟩ := convert_sound hz b hb
  have hf := DiskCovering.N30.Lower.Candidate.ForcePolynomial.relation_sound hz hh
  change (prod (convert a).num (convert b).den).val z +
    -(prod (convert b).num (convert a).den).val z = 0 at hf
  simp only [prod_val,← hta,← htb] at hf
  apply mul_right_cancel₀ (mul_ne_zero hda hdb)
  linear_combination hf

end DiskCovering.N30.Lower.Candidate.FractionCheck
