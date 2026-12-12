module

public import DiskCovering.N29.Lower.B16.K10.DiskArea
public import DiskCovering.N29.Lower.B15.Four.Mesh96
meta import DiskCovering.N29.Lower.B16.K10.DiskArea
meta import DiskCovering.N29.Lower.B15.Four.Mesh96

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area
open scoped BigOperators
namespace Tax
abbrev Grade:=Fin 3
def flag (g:Grade):ℕ:=![0,1,4] g
def price (g:Grade):ℤ:=![0,66,102] g
def point (j:Fin 3) (u:Site):Grade := if u=deepSite j then 2 else if u.val<10 then 0 else 1
def deepp (j z:Fin 3):ℤ:=if j=z then 102 else 66
def rank (j:Fin 3) (f:Face):ℕ:=∑ u∈f,flag (point j u)
def fee : ℕ→ℤ
  | 0=>1299900000
  | 1=>2080900000
  | 5=>3214800000
  | _=>20000000000
def paid (s:Id):Prop:=∃ j:Fin 3,(∑ f∈source s,fee (rank j f))≤29000000000
instance (s:Id):Decidable (paid s):=by unfold paid;infer_instance
def ids:List Id:=[1,9,14,71,72,76,84,92,97,137,202,206,304,308,325,708,721]
set_option maxHeartbeats 2000000 in
theorem signatures : ∀ i∈ids,paid i := by native_decide

theorem weights : ∀ (j:Fin 3) (u:Site),price (point j u)=∑ z:Fin 3,if u=deepSite z then deepp j z else 0 :=by native_decide
theorem sum_weights : ∀ j:Fin 3,∑ z:Fin 3,deepp j z=234 :=by native_decide

open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh (accepts)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 1000000 in
theorem tariffs : ∀ a b c:Grade,accepts (price a) (price b) (price c) (fee (flag a+flag b+flag c))=true:=by native_decide

end Tax
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area
