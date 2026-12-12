module

public import DiskCovering.Energy.Analytic.TrigonometricSixth

@[expose] public section

/-! The exact power-basis polynomials and the six discarded Chebyshev
coefficients, generated as polynomial identities in the radius parameter.
acc8b503829f3a93ab9d84de14e79371145fd7b4e32661e15513012c52d04768  the exact certificate input
3863ec079a5a3eca7219d68af81ea399c768d8c4fc3087d489f5119c24c8a659  the offline certificate generator
e82599c4e956f150ff503f19979bfa859187efc8b9673b225a606b192eae9901  the offline certificate generator
33f704337d93fa52a19e0629f77913f731fa2fa668fe606cd5c33bad819d402d  the exact certificate input
-/

namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Polar
open scoped BigOperators

def low {K : Type*} [Field K] (sine : Bool) (r : K) : Fin 7 → K :=
  if sine then ![0, r-r^7/46080+r^9/1720320-r^11/137625600, 0, -r^3/6+r^7/5760-r^9/241920+r^11/20643840, 0, r^5/120-r^7/2880+r^9/161280-r^11/15482880, 0]
  else ![1-r^8/5160960+r^10/206438400-r^12/17836277760, 0, -r^2/2+r^8/161280-r^10/6881280+r^12/619315200, 0, r^4/24-r^8/32256+r^10/1548288-r^12/148635648, 0, -r^6/720+r^8/20160-r^10/1290240+r^12/139345920]

def high {K : Type*} [Field K] (sine : Bool) (r : K) : Fin 6 → K :=
  if sine then ![-r^7/322560+r^9/10321920-r^11/743178240, 0, r^9/92897280-r^11/3715891200, 0, -r^11/40874803200, 0]
  else ![0, r^8/5160960-r^10/185794560+r^12/14863564800, 0, -r^10/1857945600+r^12/81749606400, 0, r^12/980995276800]

def cheb (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => z
  | n+2 => 2*z*cheb z (n+1)-cheb z n

noncomputable def full (sine : Bool) (u : ℝ) : ℝ :=
  if sine then u-u^3/6+u^5/120-u^7/5040+u^9/362880-u^11/39916800
  else 1-u^2/2+u^4/24-u^6/720+u^8/40320-u^10/3628800+u^12/479001600

theorem full_split (sine : Bool) (r z : ℝ) :
    full sine (r*z) = (∑ i : Fin 7, low sine r i*z^i.val) +
      ∑ i : Fin 6, high sine r i*cheb z (7+i.val) := by
  cases sine <;> norm_num [full,low,high,cheb,Fin.sum_univ_succ] <;> ring

theorem low_cast (sine : Bool) (r : ℚ) (k : Fin 7) :
    ((low sine r k : ℚ) : ℝ) = low sine (r:ℝ) k := by
  cases sine <;> fin_cases k <;> norm_num [low]

theorem high_cast (sine : Bool) (r : ℚ) (k : Fin 6) :
    ((high sine r k : ℚ) : ℝ) = high sine (r:ℝ) k := by
  cases sine <;> fin_cases k <;> norm_num [high]

end DiskCovering.N29.Lower.Candidate.FlowRoot.Polar
