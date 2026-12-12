module

public import DiskCovering.N30.Lower.B18.K10.Zero.Mount
meta import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Turns
meta import DiskCovering.N30.Lower.B18.K10.Zero.Mount

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroRates

def rates : List (ℚ×ℚ):=[
  (-850/1000,848528/1000000),
  (-830/1000,871275/1000000),
  (-600/1000,1148417/1000000),
  (-300/1000,1551504/1000000),
  (0/1000,2000000/1000000),
  (200/1000,2324368/1000000),
  (270/1000,2442568/1000000),
  (400/1000,2668654/1000000),
  (430/1000,2722049/1000000),
  (650/1000,4084271/1000000),
  (660/1000,4147103/1000000)]

private theorem all_paid : rates.all (fun r=>K9.Shell.Zero.B18Actual.NineZeroTurns.check r.1 r.2 16 0 6.2832)=true:=by native_decide

theorem paid (r : ℚ×ℚ) (mem : r∈rates) : K9.Shell.Zero.B18Actual.NineZeroTurns.check r.1 r.2 16 0 6.2832=true:=
  List.all_eq_true.mp all_paid r mem

end DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroRates
