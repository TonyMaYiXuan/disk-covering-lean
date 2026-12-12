module

public import DiskCovering.N29.Lower.B17.K10.Single.SharpGrid
meta import DiskCovering.N29.Lower.B17.K10.Single.SharpGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSharp
abbrev Stripe:=Fin 16
def stripe (i:Idx):Stripe:=⟨i.val/128,by have h:=i.isLt;omega⟩
theorem receipts (s:Stripe) (b:Bool):walk b (s.val*128) ((s.val+1)*128) 0 2048 22=true:=by revert s b; native_decide
theorem settled (b:Bool) (i j:Idx) : Receipt b i j := walk_sound (b:=b) (i:=i) (j:=j) (receipts (stripe i) b) (by dsimp [stripe];omega) (by dsimp [stripe];omega) (Nat.zero_le _) j.isLt
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSharp
