module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G000Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G001Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G002Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G003Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G004Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G005Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G006Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G007Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G008Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G009Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G010Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G011Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G012Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G013Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G014Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G015Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G016Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G017Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G018Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G019Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G020Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G021Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G022Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G023Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G024Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G025Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G026Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G027Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G028Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G029Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G030Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G031Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G032Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G033Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G034Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G035Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G036Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G037Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G038Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G039Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G040Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G041Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G042Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G043Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G044Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G045Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G046Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G047Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G048Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G049Sound
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Groups.G050Sound

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle

def b17Entry (i : Fin 15655) : PhaseClosure.FiniteExitBank.Entry 16 := by
  have hi := i.isLt
  by_cases h7800 : i.val < 7800
  · by_cases h3744 : i.val < 3744
    · by_cases h1872 : i.val < 1872
      · by_cases h936 : i.val < 936
        · by_cases h312 : i.val < 312
          · exact G000.localEntry ⟨i.val-0,by omega⟩
          · by_cases h624 : i.val < 624
            · exact G001.localEntry ⟨i.val-312,by omega⟩
            · exact G002.localEntry ⟨i.val-624,by omega⟩
        · by_cases h1248 : i.val < 1248
          · exact G003.localEntry ⟨i.val-936,by omega⟩
          · by_cases h1560 : i.val < 1560
            · exact G004.localEntry ⟨i.val-1248,by omega⟩
            · exact G005.localEntry ⟨i.val-1560,by omega⟩
      · by_cases h2808 : i.val < 2808
        · by_cases h2184 : i.val < 2184
          · exact G006.localEntry ⟨i.val-1872,by omega⟩
          · by_cases h2496 : i.val < 2496
            · exact G007.localEntry ⟨i.val-2184,by omega⟩
            · exact G008.localEntry ⟨i.val-2496,by omega⟩
        · by_cases h3120 : i.val < 3120
          · exact G009.localEntry ⟨i.val-2808,by omega⟩
          · by_cases h3432 : i.val < 3432
            · exact G010.localEntry ⟨i.val-3120,by omega⟩
            · exact G011.localEntry ⟨i.val-3432,by omega⟩
    · by_cases h5616 : i.val < 5616
      · by_cases h4680 : i.val < 4680
        · by_cases h4056 : i.val < 4056
          · exact G012.localEntry ⟨i.val-3744,by omega⟩
          · by_cases h4368 : i.val < 4368
            · exact G013.localEntry ⟨i.val-4056,by omega⟩
            · exact G014.localEntry ⟨i.val-4368,by omega⟩
        · by_cases h4992 : i.val < 4992
          · exact G015.localEntry ⟨i.val-4680,by omega⟩
          · by_cases h5304 : i.val < 5304
            · exact G016.localEntry ⟨i.val-4992,by omega⟩
            · exact G017.localEntry ⟨i.val-5304,by omega⟩
      · by_cases h6552 : i.val < 6552
        · by_cases h5928 : i.val < 5928
          · exact G018.localEntry ⟨i.val-5616,by omega⟩
          · by_cases h6240 : i.val < 6240
            · exact G019.localEntry ⟨i.val-5928,by omega⟩
            · exact G020.localEntry ⟨i.val-6240,by omega⟩
        · by_cases h7176 : i.val < 7176
          · by_cases h6864 : i.val < 6864
            · exact G021.localEntry ⟨i.val-6552,by omega⟩
            · exact G022.localEntry ⟨i.val-6864,by omega⟩
          · by_cases h7488 : i.val < 7488
            · exact G023.localEntry ⟨i.val-7176,by omega⟩
            · exact G024.localEntry ⟨i.val-7488,by omega⟩
  · by_cases h11856 : i.val < 11856
    · by_cases h9672 : i.val < 9672
      · by_cases h8736 : i.val < 8736
        · by_cases h8112 : i.val < 8112
          · exact G025.localEntry ⟨i.val-7800,by omega⟩
          · by_cases h8424 : i.val < 8424
            · exact G026.localEntry ⟨i.val-8112,by omega⟩
            · exact G027.localEntry ⟨i.val-8424,by omega⟩
        · by_cases h9048 : i.val < 9048
          · exact G028.localEntry ⟨i.val-8736,by omega⟩
          · by_cases h9360 : i.val < 9360
            · exact G029.localEntry ⟨i.val-9048,by omega⟩
            · exact G030.localEntry ⟨i.val-9360,by omega⟩
      · by_cases h10608 : i.val < 10608
        · by_cases h9984 : i.val < 9984
          · exact G031.localEntry ⟨i.val-9672,by omega⟩
          · by_cases h10296 : i.val < 10296
            · exact G032.localEntry ⟨i.val-9984,by omega⟩
            · exact G033.localEntry ⟨i.val-10296,by omega⟩
        · by_cases h11232 : i.val < 11232
          · by_cases h10920 : i.val < 10920
            · exact G034.localEntry ⟨i.val-10608,by omega⟩
            · exact G035.localEntry ⟨i.val-10920,by omega⟩
          · by_cases h11544 : i.val < 11544
            · exact G036.localEntry ⟨i.val-11232,by omega⟩
            · exact G037.localEntry ⟨i.val-11544,by omega⟩
    · by_cases h13728 : i.val < 13728
      · by_cases h12792 : i.val < 12792
        · by_cases h12168 : i.val < 12168
          · exact G038.localEntry ⟨i.val-11856,by omega⟩
          · by_cases h12480 : i.val < 12480
            · exact G039.localEntry ⟨i.val-12168,by omega⟩
            · exact G040.localEntry ⟨i.val-12480,by omega⟩
        · by_cases h13104 : i.val < 13104
          · exact G041.localEntry ⟨i.val-12792,by omega⟩
          · by_cases h13416 : i.val < 13416
            · exact G042.localEntry ⟨i.val-13104,by omega⟩
            · exact G043.localEntry ⟨i.val-13416,by omega⟩
      · by_cases h14664 : i.val < 14664
        · by_cases h14040 : i.val < 14040
          · exact G044.localEntry ⟨i.val-13728,by omega⟩
          · by_cases h14352 : i.val < 14352
            · exact G045.localEntry ⟨i.val-14040,by omega⟩
            · exact G046.localEntry ⟨i.val-14352,by omega⟩
        · by_cases h15280 : i.val < 15280
          · by_cases h14976 : i.val < 14976
            · exact G047.localEntry ⟨i.val-14664,by omega⟩
            · exact G048.localEntry ⟨i.val-14976,by omega⟩
          · by_cases h15580 : i.val < 15580
            · exact G049.localEntry ⟨i.val-15280,by omega⟩
            · exact G050.localEntry ⟨i.val-15580,by omega⟩

end DiskCovering.N27.Posterior.PathCycle
