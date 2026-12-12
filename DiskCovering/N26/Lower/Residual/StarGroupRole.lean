module

public import DiskCovering.N26.Lower.Residual.StarGroupTables

@[expose] public section

namespace DiskCovering.N26.Lower.Residual.Star.GroupCircle

open DiskCovering.N26.Lower.Residual.Star.Six
open scoped Classical BigOperators
noncomputable section

def guarded {n : ℕ} (marked : Fin n → Bool) (i : Fin n) : Bool :=
  marked i || marked ((finRotate n).symm i)

def slot {n : ℕ} (i : Fin n) (d : Bool) := if d then finRotate n i else i

def role {n : ℕ} (near marked : Fin n → Bool) (i : Fin n) (d : Bool) : Fin 5 :=
  let j := slot i d
  if marked i then (if near j then 3 else 4) else if near j then (if guarded marked j then 1 else 0) else 2

def count {n : ℕ} (f : Fin n → Bool) : ℕ := (Finset.univ.filter (fun i => f i=true)).card

def nearRepeat {n : ℕ} (near marked : Fin n → Bool) : ℕ :=
  ∑ i,if marked i then (near i).toNat+(near (finRotate n i)).toNat else 0

def Price.upper {n : ℕ} (r : Price) (near marked : Fin n → Bool) : ℚ :=
  10*r.base.unused+(∑ i, (r.limit (role near marked i false)+r.limit (role near marked i true)))/2

def Price.gap {n : ℕ} (r : Price) (near marked : Fin n → Bool) : Prop :=
  r.upper near marked<Six.Row.piLo*(r.base.total+r.group)

instance {n : ℕ} (r : Price) (near marked : Fin n → Bool) : Decidable (r.gap near marked) := by
  unfold Price.gap; infer_instance

end
end DiskCovering.N26.Lower.Residual.Star.GroupCircle
