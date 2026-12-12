module

public import DiskCovering.N29.Lower.B17.Central.SearchData
meta import DiskCovering.N29.Lower.B17.Central.SearchData

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk

theorem six_six_rep : sixSixSeed.card=9 ∧ search sixSixSeed 3=true ∧
    sixSixSeed⊆DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.moved (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.patterns[427]?.getD 0) (3,true,true) := by native_decide
theorem high_rep : highSeed.card=9 ∧ search highSeed 3=true ∧
    highSeed⊆largeStar.image (fun f=>f.map (DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Catalog.embedding (4,false,true))) := by native_decide

theorem representative {g : Complex} (good : required g) (seed : sixSixSeed⊆g ∨ highSeed⊆g) : Matches g := by
  rcases seed with h|h
  · exact search_sound good h 3 (by rw [six_six_rep.1,good.1]) six_six_rep.2.1
  · exact search_sound good h 3 (by rw [high_rep.1,good.1]) high_rep.2.1

end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Disk
