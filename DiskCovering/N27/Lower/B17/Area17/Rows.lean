module

public import DiskCovering.N27.Lower.B17.Area17.Geometry

@[expose] public section

namespace DiskCovering.N27.Classification.Area17

open Area IntegerGram Area.Hermitian

noncomputable section

def Refuted (s : Shape) : Prop := ∀ (z : Fin 80 → Point) (r : ℝ),
  0≤r → r≤upperRadius → Model s z r → False

end
end DiskCovering.N27.Classification.Area17
