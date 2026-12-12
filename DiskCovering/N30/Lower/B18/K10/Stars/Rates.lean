module

public import DiskCovering.N30.Lower.B18.K10.Stars.Owners
meta import DiskCovering.N30.Lower.B18.K10.Stars.Owners

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarRates
open B17.FullStars B17.FullStars.FullStarRates DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
def layer0 : Rate:=⟨15000,750008,0,0,[9583,26540,33902,1736,-21038,-35352,-28090,0,0,0], [56782,24405,0,0,0,0,0,0,0,0], [14197,8398,0,0,0,0,0,0,0,0],[-706,-2217,-9173,6187,-25000],0,0,0,0⟩
def layer1 : Rate:=⟨15000,736180,0,0,[6439,24006,31728,-355,-20535,-37451,-43432,0,0,0], [61809,28370,0,0,0,0,0,0,0,0], [15453,9763,0,0,0,0,0,0,0,0],[-6103,-2134,-3892,-778,-25000],0,0,0,0⟩
def layer2 : Rate:=⟨15000,741252,0,0,[5573,23056,33114,1997,-20605,-36317,0,0,0,0], [63775,31831,0,0,0,0,0,0,0,0], [15945,10954,0,0,0,0,0,0,0,0],[-4578,-2527,-5506,-805,-25000],0,0,0,0⟩
def layer3 : Rate:=⟨15000,727897,0,0,[4015,22309,31196,1504,-22006,-31050,0,0,0,0], [68358,31246,0,0,0,0,0,0,0,0], [17091,10752,0,0,0,0,0,0,0,0],[-7703,-2942,-2965,-6349,-25000],0,0,0,0⟩
def layer4 : Rate:=⟨15000,865809,0,0,[15400,28160,25022,-8148,-31688,-46371,-60697,0,0,0], [53561,22999,0,0,0,0,0,0,0,0], [13391,7914,0,0,0,0,0,0,0,0],[-4699,-1535,-4834,-1023,-25000],100546,0,0,0⟩
def layer5 : Rate:=⟨15000,851739,0,0,[12748,28346,26523,-7315,-27184,-42635,0,0,0,0], [57255,20991,0,0,0,0,0,0,0,0], [14315,7224,0,0,0,0,0,0,0,0],[-8593,-2688,-1876,-6269,-25000],99394,0,0,0⟩
abbrev Layer:=Fin 6
def rates : Layer→Rate:=![layer0,layer1,layer2,layer3,layer4,layer5]
def a : Layer→Nat:=![2,2,3,3,3,3]
def b : Layer→Nat:=![3,4,3,4,3,4]
def ear : Layer→Nat:=![0,0,0,0,1,1]
def low : Layer→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price:=![⟨47220,18224,6271⟩,⟨46404,7042,2424⟩,⟨24451,0,0⟩,⟨20255,0,0⟩,⟨12937,0,0⟩,⟨8875,0,0⟩]
def high : Layer→DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget.Price:=![⟨36871,0,0⟩,⟨-5662,0,0⟩,⟨33746,0,0⟩,⟨-11430,0,0⟩,⟨23048,0,0⟩,⟨-20016,0,0⟩]
theorem all_valid : ∀i : Layer,B17.FullStars.FullStarRates.valid (rates i)=true ∧ active (a i+3) (low i)=true ∧ active (b i+3) (high i)=true:=by native_decide

end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarRates
