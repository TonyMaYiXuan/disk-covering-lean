module

public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ChoiceBlock00
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ChoiceBlock01
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ChoiceBlock02
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ChoiceBlock03
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ChoiceBlock04
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ChoiceBlock05
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ChoiceBlock06
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ChoiceBlock07
public import DiskCovering.N27.Lower.B16.Classification.B16AreaEight.ChoiceBlock08

@[expose] public section

namespace DiskCovering.N27.Classification.B16AreaEight

def choices : Std.HashMap Nat Nat := Std.HashMap.ofList (List.flatten [
  DiskCovering.N27.Classification.B16AreaEight.ChoiceBlock00.rows,
  DiskCovering.N27.Classification.B16AreaEight.ChoiceBlock01.rows,
  DiskCovering.N27.Classification.B16AreaEight.ChoiceBlock02.rows,
  DiskCovering.N27.Classification.B16AreaEight.ChoiceBlock03.rows,
  DiskCovering.N27.Classification.B16AreaEight.ChoiceBlock04.rows,
  DiskCovering.N27.Classification.B16AreaEight.ChoiceBlock05.rows,
  DiskCovering.N27.Classification.B16AreaEight.ChoiceBlock06.rows,
  DiskCovering.N27.Classification.B16AreaEight.ChoiceBlock07.rows,
  DiskCovering.N27.Classification.B16AreaEight.ChoiceBlock08.rows
])

end DiskCovering.N27.Classification.B16AreaEight
