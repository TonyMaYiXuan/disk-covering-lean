module

public import DiskCovering.Exact.Certificate.FastFin

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Circles.B18Actual.TenBareCircleData
def single : List (Nat×Nat):=[(900,153000),(950,128000),(1000,83800),(1050,99700),(1100,52100)]
def plain : List (Nat×Nat):=[(900,67424),(925,72716),(950,32536),(975,92120),(1000,31752),(1025,39102),(1050,31262),(1075,12054),(1100,41454),(1125,22246)]
def rowsArr : Array (Bool×Nat×Nat×Nat) := #[(true,1590,0,349),(true,1590,1586,65),(true,1590,1685,111),(true,1590,1740,137),(true,1160,0,237),(true,1380,0,290),(true,1000,0,201),(true,1240,0,256),(false,1000,0,189),(false,1500,0,309),(false,1600,0,343),(false,1680,0,370),(false,1720,0,374),(false,1740,0,377),(false,1500,1586,45),(false,1000,1586,14),(false,1560,1586,55),(false,1600,1586,64),(false,1620,1586,68),(false,1620,1660,94),(false,1620,1700,111),(false,1620,1720,124),(false,1620,1750,139)]
theorem rowsArr_size : rowsArr.size = 23 := rfl
def rows (i : Fin 23) : Bool×Nat×Nat×Nat := rowsArr[i.val]'(by rw [rowsArr_size]; exact i.isLt)
end DiskCovering.N30.Lower.B18.K10.Bare.Circles.B18Actual.TenBareCircleData
