module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N30.Lower.B16.StarAngleSupport
meta import DiskCovering.N30.Lower.B16.StarAngleSupport
public import DiskCovering.N30.Lower.Classification.SupportTable
meta import DiskCovering.N30.Lower.Classification.SupportTable

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.StarDegreeBudget

open B16.StarAngleSupport DiskCovering.N30.Lower.Classification.OwnerAreaBudget

structure Row where
  k : Nat
  p : ℚ
  a : ℚ

def row (k : Nat) : Row :=
  match k with
  | 10 => ⟨10,1118/1000,36091/100000⟩
  | 11 => ⟨11,1257/1000,27752/100000⟩
  | 12 => ⟨12,1366/1000,21783/100000⟩
  | _ => ⟨13,1454/1000,17352/100000⟩

def cutoff (m b : Nat) : Nat :=
  if m=29 then 10 else if b=15 then 11 else if b=16 then 12 else 13

def enough (m b : Nat) : Bool :=
  let e := row (cutoff m b)
  decide (e.k=cutoff m b ∧ 0≤e.p ∧ e.a<1299038/1000000 ∧
    deficitCap m b < (e.k:ℚ)*(1299038/1000000-e.a)-e.p*(2*(3141593/1000000)))

theorem all_angles_checked : ∀ j : Fin 4, let e := row (10+j.val)
    check (-e.p) e.a 19 0 (13/4)=true := by native_decide

theorem all_cases_checked :
    (∀ j : Fin 3, enough 29 (16+j.val)=true) ∧
    (∀ j : Fin 5, enough 30 (15+j.val)=true) := by native_decide

end DiskCovering.N30.Lower.Classification.StarDegreeBudget
