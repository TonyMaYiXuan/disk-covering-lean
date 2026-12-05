module

public import DiskCovering.N23.Lower.Residual.Source
meta import DiskCovering.N23.Lower.Residual.Source

@[expose] public section

namespace DiskCovering.N23.Residual.AreaBlock063

def code : CompactData.Payload := ⟨174, "1 6 i f n 7 2 2 2 2 2 2 3 0 7 0 1 7 0 5 6 0 5 7 1 2 7 2 3 7 3 4 7 4 5 7 1 1jk 39 x2 q4 n0 yp 1gc u4 ry 11y 15h va um 143 143 un va 15h 11z ry u4 1gc yq n0 q5 x3 14e p8 p3 p2 p8 14e cd an jz 6b 67 8l xv tc ov c0 hg mu 4m 4n 5g 1bw 1eb vz 90 ak bt 8d 79 8x vo sf qf 8g aa aw aa 8g aw ua p2 p2 79 8d 8x ak 90 bt vo qf sf 4n 4m 5g hg c0 mu 1bw vy 1ea an cd jz 6b 67 8l xv tc ov 5s 5s 6f 8f 9r 8t lq lp 7y 1hy 1hy sd b4 bz dr eb eb hx bz b4 dr 9r 8f 8t f h f -2e 2b z 1c 15 14 28 -2d d j -4 56 -4 biya1n 6dp3394w"⟩
attribute [irreducible] code

def parsed : Option (List Record) := Decode.rows code
attribute [irreducible] parsed

theorem parsed_binding : parsed = Decode.rows code := by unfold parsed; rfl

theorem decoded_size : (parsed.map List.length) = some 1 := by
  rw [parsed_binding]
  native_decide

end DiskCovering.N23.Residual.AreaBlock063
