module

public import DiskCovering.N21.Lower.Residual.B14K7Data
public import DiskCovering.Exact.Certificate.FiniteBucketCheck

@[expose] public section

namespace DiskCovering.N21.Residual.B14RoleChecks
open B14K7Data

def bucket (s : Fin 854) : Fin 18 := ⟨s.val / 48,by omega⟩
def blockCheck : Fin 18 → Bool :=
  FiniteBucketCheck.check (List.finRange 854) bucket (fun s => Network.check (roleCertificate s))

theorem checked_of_blocks (h : ∀ s, blockCheck s = true) (i : Fin 854) :
    Network.check (roleCertificate i) = true :=
  FiniteBucketCheck.item_of_blocks (bucket := bucket) h (List.mem_finRange i)
end DiskCovering.N21.Residual.B14RoleChecks
