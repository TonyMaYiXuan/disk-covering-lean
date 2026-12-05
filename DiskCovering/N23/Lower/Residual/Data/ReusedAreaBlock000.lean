module

public import DiskCovering.N23.Lower.Residual.Source
meta import DiskCovering.N23.Lower.Residual.Source

@[expose] public section

namespace DiskCovering.N23.Residual.ReusedAreaBlock000

def code : CompactData.Payload := ⟨126, "1 2 2a e l 7 2 1 1 2 2 2 3 0 0 1 dw 2j 5a 23 22 3o f3 bq b2 b4 bq c7 aa 9y 9l ai 9g 8t 8p ad 9e 82 7u aq 81 5t 5d 5e 71 cn 8b 10 8b 7i 8e 1a 6i 1u 9m 8d 8l bc 31 29 1u 2j 7m 5x 2c 3t 24 2j 2g 13 2f 4t 3w 4d 25 38 38 45 69 2d 2u 1p 3a 29 2n 3v 9g au 29 30 2g 3d 26 3d 6a c9 do 2a 2j 2d 45 1r 4x 8j ff fz 22 2e 1s e s 1n -t y 3 10 l w 9 m -5 m 1p -12 74vn2h 5qq6dq8"⟩
attribute [irreducible] code

def parsed : Option (List Record) := Decode.rows code
theorem parsed_binding : parsed = Decode.rows code := rfl

attribute [irreducible] parsed

theorem decoded_size : (parsed.map List.length) = some 1 := by
  rw [parsed_binding]
  native_decide

end DiskCovering.N23.Residual.ReusedAreaBlock000
