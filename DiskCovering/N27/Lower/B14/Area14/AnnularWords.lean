module

public import DiskCovering.N27.Lower.B14.Area14.WordChecks.Section00
public import DiskCovering.N27.Lower.B14.Area14.WordChecks.Section01
public import DiskCovering.N27.Lower.B14.Area14.WordChecks.Section02
public import DiskCovering.N27.Lower.B14.Area14.WordChecks.Section03
public import DiskCovering.N27.Lower.B14.Area14.WordChecks.Section04
public import DiskCovering.N27.Lower.B14.Area14.WordChecks.Section05
public import DiskCovering.N27.Lower.B14.Area14.WordChecks.Section06
public import DiskCovering.N27.Lower.B14.Area14.WordChecks.Section07

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

set_option maxRecDepth 100000

def wordBank : WordBlock := joinWordBlocks [WordChecks.Section00.block,WordChecks.Section01.block,WordChecks.Section02.block,WordChecks.Section03.block,WordChecks.Section04.block,WordChecks.Section05.block,WordChecks.Section06.block,WordChecks.Section07.block]

theorem excluded_of_word {w : List Nat} (h : w ∈ wordBank.val) :
    DiskCovering.N27.Area.B14.Excluded false w := wordBank.property w h

end DiskCovering.N27.Classification.Area14
