module

public import DiskCovering.N29.Lower.B18.Replay
meta import DiskCovering.N29.Lower.B18.Replay

@[expose] public section

namespace DiskCovering.N29.Lower.Classification.SmallDeep
open scoped BigOperators
/- Forty original physical radii from the offline certificate generator, SHA256 62d4b768796d4d8001ed705274d5651260375054a3534291dffe7e1a9ac94bc0. -/
def weightData : Vector ℚ 40 := #v[(0/1), (0/1), (8357/200000), (16691/500000), (6709/250000), (4511/200000), (9759/500000), (17241/1000000), (7731/500000), (3507/250000), (6421/500000), (11841/1000000), (10981/1000000), (10233/1000000), (2393/250000), (8983/1000000), (132/15625), (1593/200000), (7507/1000000), (3553/500000), (1663/250000), (3187/500000), (1131/200000), (5779/1000000), (3687/1000000), (0/1), (22573/1000000), (5893/200000), (0/1), (49/500000), (1009/250000), (783/250000), (3961/1000000), (1983/1000000), (0/1), (0/1), (0/1), (0/1), (0/1), (423717/1000000)]
def weight (k : Fin 40) : ℚ := weightData.get k
def mu : ℚ := (196603/1000000)
def shellCap : ℚ := (152097/1000000)
def outerCap : ℚ := (47589/500000)
theorem valid : (∀ k,0≤weight k) ∧ mu+∑ k,weight k=1 := by native_decide
end DiskCovering.N29.Lower.Classification.SmallDeep
