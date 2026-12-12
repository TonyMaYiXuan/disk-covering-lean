module

public import DiskCovering.N24.Lower.B15.Radial.SevenRadiusCell
meta import DiskCovering.N24.Lower.B15.Radial.SevenRadiusCell

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.SevenRadiusData
open Energy.SupportCapacity DiskCovering.N24.Lower.B15.Radial.SevenGapData DiskCovering.N24.Lower.B15.Radial.SevenRadiusCell

private def lattice (n : ℕ) : ℚ := (n:ℚ)/1000000000000
private def iv (a b : ℕ) : Exact.Interval.Bounds := ⟨lattice a,lattice b⟩

def ordinary : Energy.SupportCapacity.TangentCertificate.Certificate := ⟨.F, lattice 58500000000, lattice 140495164284, lattice 184550502777, lattice 750000000000, iv 182750331553 182750331554, iv 983159354487 983159354488, iv 427186328838 427186328839, iv 163631342658 163631342660, iv 2116555593526 2116555593541⟩
theorem checked : Energy.SupportCapacity.TangentCertificate.check r cap ordinary=true := by native_decide
theorem margin : 2*(7/40)+5*ordinary.intercept-(3/4)*(1-8*cap)<1 := by decide +kernel

def row (i : Fin 20) : Cell :=
  ((
  _root_.Matrix.vecCons (⟨lattice 0, lattice 999921044203, lattice 245301651000, lattice 2076291537895, lattice 74377466507, lattice 79977163639⟩) <|
  _root_.Matrix.vecCons (⟨lattice 12566039883, lattice 999684189283, lattice 244979580017, lattice 2076638930840, lattice 74348411816, lattice 79962532085⟩) <|
  _root_.Matrix.vecCons (⟨lattice 25130095443, lattice 999289472640, lattice 244011020830, lattice 2078978265050, lattice 74152380291, lattice 79864150134⟩) <|
  _root_.Matrix.vecCons (⟨lattice 37690182669, lattice 998736956606, lattice 242388840737, lattice 2083338871897, lattice 73785200575, lattice 79681440757⟩) <|
  _root_.Matrix.vecCons (⟨lattice 50244318179, lattice 998026728428, lattice 240100829808, lattice 2089770882218, lattice 73239340871, lattice 79413538942⟩) <|
  _root_.Matrix.vecCons (⟨lattice 62790519529, lattice 997158900260, lattice 237129185553, lattice 2098347327091, lattice 72503435654, lattice 79059251034⟩) <|
  _root_.Matrix.vecCons (⟨lattice 75326805527, lattice 996133609143, lattice 233449721252, lattice 2109167365086, lattice 71561525366, lattice 78616992155⟩) <|
  _root_.Matrix.vecCons (⟨lattice 87851196550, lattice 994951016981, lattice 229030712456, lattice 2122360984537, lattice 70391891232, lattice 78084695003⟩) <|
  _root_.Matrix.vecCons (⟨lattice 100361714851, lattice 993611310520, lattice 223831244860, lattice 2138095738540, lattice 68965282316, lattice 77459679299⟩) <|
  _root_.Matrix.vecCons (⟨lattice 112856384873, lattice 992114701314, lattice 217798843837, lattice 2156586408287, lattice 67242179009, lattice 76738464670⟩) <|
  _root_.Matrix.vecCons (⟨lattice 125333233564, lattice 990461425696, lattice 210866025115, lattice 2178109064504, lattice 65168443756, lattice 75916498610⟩) <|
  _root_.Matrix.vecCons (⟨lattice 137790290684, lattice 988651744737, lattice 202945154603, lattice 2203022021788, lattice 62668106549, lattice 74987751413⟩) <|
  _root_.Matrix.vecCons (⟨lattice 150225589120, lattice 986685944207, lattice 193920531035, lattice 2231798114444, lattice 59630684975, lattice 73944092431⟩) <|
  _root_.Matrix.vecCons (⟨lattice 162637165194, lattice 984564334529, lattice 183635651444, lattice 2265076610042, lattice 55887096925, lattice 72774286692⟩) <|
  _root_.Matrix.vecCons (⟨lattice 175023058975, lattice 982287250728, lattice 171871547414, lattice 2303751523930, lattice 51158699804, lattice 71462286842⟩) <|
  _root_.Matrix.vecCons (⟨lattice 187381314585, lattice 979855052384, lattice 158307115847, lattice 2349133335172, lattice 44930843761, lattice 69984102007⟩) <|
  _root_.Matrix.vecCons (⟨lattice 199709980514, lattice 977268123568, lattice 142438841846, lattice 2403276245058, lattice 36042805387, lattice 68301452082⟩) <|
  _root_.Matrix.vecCons (⟨lattice 212007109922, lattice 974526872786, lattice 123393214262, lattice 2469742886174, lattice 20200340844, lattice 66346913406⟩) <|
  _root_.Matrix.vecCons (⟨lattice 224270760949, lattice 971631732914, lattice 99375679956, lattice 2555850722578, lattice 0, lattice 0⟩) <|
  _root_.Matrix.vecCons (⟨lattice 236498997023, lattice 968583161128, lattice 65123915657, lattice 2683054075616, lattice 0, lattice 0⟩) <|
  _root_.Matrix.vecEmpty)) i
private theorem check_0 : check 0 (row 0)=true := by native_decide
private theorem check_1 : check 1 (row 1)=true := by native_decide
private theorem check_2 : check 2 (row 2)=true := by native_decide
private theorem check_3 : check 3 (row 3)=true := by native_decide
private theorem check_4 : check 4 (row 4)=true := by native_decide
private theorem check_5 : check 5 (row 5)=true := by native_decide
private theorem check_6 : check 6 (row 6)=true := by native_decide
private theorem check_7 : check 7 (row 7)=true := by native_decide
private theorem check_8 : check 8 (row 8)=true := by native_decide
private theorem check_9 : check 9 (row 9)=true := by native_decide
private theorem check_10 : check 10 (row 10)=true := by native_decide
private theorem check_11 : check 11 (row 11)=true := by native_decide
private theorem check_12 : check 12 (row 12)=true := by native_decide
private theorem check_13 : check 13 (row 13)=true := by native_decide
private theorem check_14 : check 14 (row 14)=true := by native_decide
private theorem check_15 : check 15 (row 15)=true := by native_decide
private theorem check_16 : check 16 (row 16)=true := by native_decide
private theorem check_17 : check 17 (row 17)=true := by native_decide
private theorem check_18 : check 18 (row 18)=true := by native_decide
private theorem check_19 : check 19 (row 19)=true := by native_decide

theorem all (i : Fin 20) : check i (row i)=true := by
  fin_cases i
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19

end DiskCovering.N24.Lower.B15.Radial.SevenRadiusData
