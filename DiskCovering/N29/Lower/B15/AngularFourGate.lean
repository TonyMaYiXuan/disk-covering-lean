module

public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block000
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block001
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block002
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block003
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block004
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block005
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block006
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block007
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block008
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block009
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block010
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block011
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block012
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block013
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block014
public import DiskCovering.N29.Lower.B15.AngularFourBlocks.Block015

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four
theorem correct_all (i : Id) : correct i=true := by
  by_cases b0 : i.val<96
  · let j : Fin 96 := ⟨i.val-0,by omega⟩
    have e : (⟨0+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block000.checked j
  by_cases b1 : i.val<192
  · let j : Fin 96 := ⟨i.val-96,by omega⟩
    have e : (⟨96+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block001.checked j
  by_cases b2 : i.val<288
  · let j : Fin 96 := ⟨i.val-192,by omega⟩
    have e : (⟨192+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block002.checked j
  by_cases b3 : i.val<384
  · let j : Fin 96 := ⟨i.val-288,by omega⟩
    have e : (⟨288+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block003.checked j
  by_cases b4 : i.val<480
  · let j : Fin 96 := ⟨i.val-384,by omega⟩
    have e : (⟨384+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block004.checked j
  by_cases b5 : i.val<576
  · let j : Fin 96 := ⟨i.val-480,by omega⟩
    have e : (⟨480+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block005.checked j
  by_cases b6 : i.val<672
  · let j : Fin 96 := ⟨i.val-576,by omega⟩
    have e : (⟨576+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block006.checked j
  by_cases b7 : i.val<768
  · let j : Fin 96 := ⟨i.val-672,by omega⟩
    have e : (⟨672+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block007.checked j
  by_cases b8 : i.val<864
  · let j : Fin 96 := ⟨i.val-768,by omega⟩
    have e : (⟨768+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block008.checked j
  by_cases b9 : i.val<960
  · let j : Fin 96 := ⟨i.val-864,by omega⟩
    have e : (⟨864+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block009.checked j
  by_cases b10 : i.val<1056
  · let j : Fin 96 := ⟨i.val-960,by omega⟩
    have e : (⟨960+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block010.checked j
  by_cases b11 : i.val<1152
  · let j : Fin 96 := ⟨i.val-1056,by omega⟩
    have e : (⟨1056+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block011.checked j
  by_cases b12 : i.val<1248
  · let j : Fin 96 := ⟨i.val-1152,by omega⟩
    have e : (⟨1152+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block012.checked j
  by_cases b13 : i.val<1344
  · let j : Fin 96 := ⟨i.val-1248,by omega⟩
    have e : (⟨1248+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block013.checked j
  by_cases b14 : i.val<1440
  · let j : Fin 96 := ⟨i.val-1344,by omega⟩
    have e : (⟨1344+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block014.checked j
  by_cases b15 : i.val<1536
  · let j : Fin 96 := ⟨i.val-1440,by omega⟩
    have e : (⟨1440+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block015.checked j
  by_cases b16 : i.val<1632
  · let j : Fin 96 := ⟨i.val-1536,by omega⟩
    have e : (⟨1536+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block016.checked j
  by_cases b17 : i.val<1728
  · let j : Fin 96 := ⟨i.val-1632,by omega⟩
    have e : (⟨1632+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block017.checked j
  by_cases b18 : i.val<1824
  · let j : Fin 96 := ⟨i.val-1728,by omega⟩
    have e : (⟨1728+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block018.checked j
  by_cases b19 : i.val<1920
  · let j : Fin 96 := ⟨i.val-1824,by omega⟩
    have e : (⟨1824+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block019.checked j
  by_cases b20 : i.val<2016
  · let j : Fin 96 := ⟨i.val-1920,by omega⟩
    have e : (⟨1920+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block020.checked j
  by_cases b21 : i.val<2112
  · let j : Fin 96 := ⟨i.val-2016,by omega⟩
    have e : (⟨2016+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block021.checked j
  by_cases b22 : i.val<2208
  · let j : Fin 96 := ⟨i.val-2112,by omega⟩
    have e : (⟨2112+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block022.checked j
  by_cases b23 : i.val<2304
  · let j : Fin 96 := ⟨i.val-2208,by omega⟩
    have e : (⟨2208+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block023.checked j
  by_cases b24 : i.val<2400
  · let j : Fin 96 := ⟨i.val-2304,by omega⟩
    have e : (⟨2304+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block024.checked j
  by_cases b25 : i.val<2496
  · let j : Fin 96 := ⟨i.val-2400,by omega⟩
    have e : (⟨2400+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block025.checked j
  by_cases b26 : i.val<2592
  · let j : Fin 96 := ⟨i.val-2496,by omega⟩
    have e : (⟨2496+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block026.checked j
  by_cases b27 : i.val<2688
  · let j : Fin 96 := ⟨i.val-2592,by omega⟩
    have e : (⟨2592+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block027.checked j
  by_cases b28 : i.val<2784
  · let j : Fin 96 := ⟨i.val-2688,by omega⟩
    have e : (⟨2688+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block028.checked j
  by_cases b29 : i.val<2880
  · let j : Fin 96 := ⟨i.val-2784,by omega⟩
    have e : (⟨2784+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block029.checked j
  by_cases b30 : i.val<2976
  · let j : Fin 96 := ⟨i.val-2880,by omega⟩
    have e : (⟨2880+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block030.checked j
  by_cases b31 : i.val<3072
  · let j : Fin 96 := ⟨i.val-2976,by omega⟩
    have e : (⟨2976+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block031.checked j
  by_cases b32 : i.val<3168
  · let j : Fin 96 := ⟨i.val-3072,by omega⟩
    have e : (⟨3072+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block032.checked j
  by_cases b33 : i.val<3264
  · let j : Fin 96 := ⟨i.val-3168,by omega⟩
    have e : (⟨3168+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block033.checked j
  by_cases b34 : i.val<3360
  · let j : Fin 96 := ⟨i.val-3264,by omega⟩
    have e : (⟨3264+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block034.checked j
  by_cases b35 : i.val<3456
  · let j : Fin 96 := ⟨i.val-3360,by omega⟩
    have e : (⟨3360+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block035.checked j
  by_cases b36 : i.val<3552
  · let j : Fin 96 := ⟨i.val-3456,by omega⟩
    have e : (⟨3456+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block036.checked j
  by_cases b37 : i.val<3648
  · let j : Fin 96 := ⟨i.val-3552,by omega⟩
    have e : (⟨3552+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block037.checked j
  by_cases b38 : i.val<3744
  · let j : Fin 96 := ⟨i.val-3648,by omega⟩
    have e : (⟨3648+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block038.checked j
  by_cases b39 : i.val<3840
  · let j : Fin 96 := ⟨i.val-3744,by omega⟩
    have e : (⟨3744+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block039.checked j
  by_cases b40 : i.val<3936
  · let j : Fin 96 := ⟨i.val-3840,by omega⟩
    have e : (⟨3840+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block040.checked j
  by_cases b41 : i.val<4032
  · let j : Fin 96 := ⟨i.val-3936,by omega⟩
    have e : (⟨3936+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block041.checked j
  by_cases b42 : i.val<4128
  · let j : Fin 96 := ⟨i.val-4032,by omega⟩
    have e : (⟨4032+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block042.checked j
  by_cases b43 : i.val<4224
  · let j : Fin 96 := ⟨i.val-4128,by omega⟩
    have e : (⟨4128+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block043.checked j
  by_cases b44 : i.val<4320
  · let j : Fin 96 := ⟨i.val-4224,by omega⟩
    have e : (⟨4224+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block044.checked j
  by_cases b45 : i.val<4416
  · let j : Fin 96 := ⟨i.val-4320,by omega⟩
    have e : (⟨4320+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block045.checked j
  by_cases b46 : i.val<4512
  · let j : Fin 96 := ⟨i.val-4416,by omega⟩
    have e : (⟨4416+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block046.checked j
  by_cases b47 : i.val<4608
  · let j : Fin 96 := ⟨i.val-4512,by omega⟩
    have e : (⟨4512+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block047.checked j
  by_cases b48 : i.val<4704
  · let j : Fin 96 := ⟨i.val-4608,by omega⟩
    have e : (⟨4608+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block048.checked j
  by_cases b49 : i.val<4800
  · let j : Fin 96 := ⟨i.val-4704,by omega⟩
    have e : (⟨4704+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block049.checked j
  by_cases b50 : i.val<4896
  · let j : Fin 96 := ⟨i.val-4800,by omega⟩
    have e : (⟨4800+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block050.checked j
  by_cases b51 : i.val<4992
  · let j : Fin 96 := ⟨i.val-4896,by omega⟩
    have e : (⟨4896+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block051.checked j
  by_cases b52 : i.val<5088
  · let j : Fin 96 := ⟨i.val-4992,by omega⟩
    have e : (⟨4992+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block052.checked j
  by_cases b53 : i.val<5184
  · let j : Fin 96 := ⟨i.val-5088,by omega⟩
    have e : (⟨5088+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block053.checked j
  by_cases b54 : i.val<5280
  · let j : Fin 96 := ⟨i.val-5184,by omega⟩
    have e : (⟨5184+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block054.checked j
  by_cases b55 : i.val<5376
  · let j : Fin 96 := ⟨i.val-5280,by omega⟩
    have e : (⟨5280+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block055.checked j
  by_cases b56 : i.val<5472
  · let j : Fin 96 := ⟨i.val-5376,by omega⟩
    have e : (⟨5376+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block056.checked j
  by_cases b57 : i.val<5568
  · let j : Fin 96 := ⟨i.val-5472,by omega⟩
    have e : (⟨5472+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block057.checked j
  by_cases b58 : i.val<5664
  · let j : Fin 96 := ⟨i.val-5568,by omega⟩
    have e : (⟨5568+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block058.checked j
  by_cases b59 : i.val<5760
  · let j : Fin 96 := ⟨i.val-5664,by omega⟩
    have e : (⟨5664+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block059.checked j
  by_cases b60 : i.val<5856
  · let j : Fin 96 := ⟨i.val-5760,by omega⟩
    have e : (⟨5760+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block060.checked j
  by_cases b61 : i.val<5952
  · let j : Fin 96 := ⟨i.val-5856,by omega⟩
    have e : (⟨5856+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block061.checked j
  by_cases b62 : i.val<6048
  · let j : Fin 96 := ⟨i.val-5952,by omega⟩
    have e : (⟨5952+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block062.checked j
  by_cases b63 : i.val<6144
  · let j : Fin 96 := ⟨i.val-6048,by omega⟩
    have e : (⟨6048+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block063.checked j
  by_cases b64 : i.val<6240
  · let j : Fin 96 := ⟨i.val-6144,by omega⟩
    have e : (⟨6144+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block064.checked j
  by_cases b65 : i.val<6336
  · let j : Fin 96 := ⟨i.val-6240,by omega⟩
    have e : (⟨6240+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block065.checked j
  by_cases b66 : i.val<6432
  · let j : Fin 96 := ⟨i.val-6336,by omega⟩
    have e : (⟨6336+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
    exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block066.checked j
  let j : Fin 58 := ⟨i.val-6432,by omega⟩
  have e : (⟨6432+j.val,by omega⟩ : Id)=i := Fin.ext (by dsimp [j]; omega)
  exact e ▸ AngularFourBlocks.Classification.OwnerAnnulus.Fifteen.Angular.Four.Block067.checked j
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four
