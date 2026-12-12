module

public import DiskCovering.N22.Lower.Certificates.EnergyInterface

@[expose] public section

namespace DiskCovering.N22.Lower.Certificates.DataAccess

/-- The size proof forbids silent default values and index wraparound. -/
def vectorOfArray (n : ℕ) {α : Type*} (data : Array α) (h : data.size=n) :
    Fin n → α := fun i => data[i.val]'(by omega)

def matrixOfArray (n m : ℕ) {α : Type*} (data : Array α) (h : data.size=n*m) :
    Fin n → Fin m → α := fun i j => data[i.val*m+j.val]'(by
      rw [h]
      have hi := Nat.mul_le_mul_right m (Nat.succ_le_of_lt i.isLt)
      have hj := j.isLt
      nlinarith)

end DiskCovering.N22.Lower.Certificates.DataAccess
