module

public import DiskCovering.N30.Lower.B18.K10.Ears.Chain
meta import DiskCovering.N30.Lower.B18.K10.Ears.Chain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPotentials

def length : Nat:=69
def heights : Fin 4→Array Int:=![#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[1897,1865,1833,1803,1772,1743,1715,1635,1526,1426,1335,1252,1178,1112,1057,995,931,867,803,740,678,617,559,502,448,397,348,302,258,218,181,148,117,90,66,45,28,14,4,0,0,0,0,0,6,16,30,46,65,86,109,134,162,191,223,256,290,326,363,401,441,481,521,563,604,646,688,730,750],
  #[2183,2154,2126,2098,2071,2045,2020,1996,1974,1953,1935,1918,1813,1696,1582,1470,1361,1255,1153,1054,959,868,781,698,619,546,476,411,350,294,243,196,154,116,84,56,34,16,4,0,0,0,0,0,6,20,36,57,83,111,144,179,217,258,302,349,398,450,503,559,615,675,736,798,750,750,750,750,750],
  #[2215,2187,2159,2131,2105,2079,2055,2032,2010,1991,1973,1957,1928,1817,1690,1567,1448,1333,1222,1116,1013,916,822,734,649,571,497,427,363,304,250,202,158,120,85,56,34,16,4,0,0,0,0,0,6,20,36,57,84,113,146,184,224,268,313,363,415,470,527,586,647,711,776,843,750,750,750,750,750]]
def loss : Fin 4→ℚ:=![2215/10000,750/10000,121/10000,0/10000]
def rate (j : Fin 4) (k : Fin length) : ℚ:=((heights j).getD k.val 0:ℚ)/10000
def mix {α : Type} [Field α] (z x y : α) := (1-z)*x+z*y
private theorem recorded : ∀j : Fin 4,∀k : Fin length,0≤rate j k ∧ rate 3 k-rate j k≤loss j:=by native_decide
private theorem base : ∀k : Fin length,rate 0 k=0:=by native_decide

noncomputable section
def value (j : Fin 4) (k l : Fin length) (z : ℝ) : ℝ:=mix z (rate j k:ℝ) (rate j l:ℝ)

theorem zero (k l : Fin length) (z : ℝ) : value 0 k l z=0:=by simp [value,mix,base]
theorem bound (j : Fin 4) (k l : Fin length) {z : ℝ} (z0 : 0≤z) (z1 : z≤1) :
    value 3 k l z-value j k l z≤(loss j:ℝ):=by
  have a : (rate 3 k:ℝ)-(rate j k:ℝ)≤(loss j:ℝ):=by exact_mod_cast (recorded j k).2
  have b : (rate 3 l:ℝ)-(rate j l:ℝ)≤(loss j:ℝ):=by exact_mod_cast (recorded j l).2
  have d:=mul_le_mul_of_nonneg_left a (sub_nonneg.mpr z1)
  have e:=mul_le_mul_of_nonneg_left b z0
  dsimp only [value,mix];nlinarith only [d,e]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPotentials
