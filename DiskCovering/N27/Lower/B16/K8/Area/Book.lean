module

public import DiskCovering.N27.Lower.B16.K8.Area.ChoiceBlocks

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight

def choices : Std.HashMap Nat Nat := Std.HashMap.ofList (List.flatten [
  ChoiceBlock00.rows,
  ChoiceBlock01.rows,
  ChoiceBlock02.rows,
  ChoiceBlock03.rows,
  ChoiceBlock04.rows,
  ChoiceBlock05.rows,
  ChoiceBlock06.rows,
  ChoiceBlock07.rows,
  ChoiceBlock08.rows
])

end DiskCovering.N27.Lower.B16.K8.Area.Classification.B16AreaEight
