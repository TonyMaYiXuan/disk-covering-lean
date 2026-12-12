module

public import DiskCovering.N29.Lower.Candidate.FlowPackedFourAnchors
public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Block000
public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Block001
public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Block002
public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Block003
public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Block004
public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Block005
public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Block006
public import DiskCovering.N29.Lower.Candidate.FlowBlocks.Block007

-- Candidate sparse Schur ranks per block: 768

@[expose] public section

namespace DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
open FlowBlocks.FlowRoot.Colex (NonnegativeRange nonnegativeRange_join sparseSchurRange_sound)

private theorem range_0_1536 : NonnegativeRange 0 1536 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block000.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block001.checked)

private theorem range_1536_3072 : NonnegativeRange 1536 3072 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block002.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block003.checked)

private theorem range_3072_4608 : NonnegativeRange 3072 4608 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block004.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block005.checked)

private theorem range_4608_6144 : NonnegativeRange 4608 6144 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block006.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block007.checked)

private theorem range_6144_7680 : NonnegativeRange 6144 7680 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block008.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block009.checked)

private theorem range_7680_9216 : NonnegativeRange 7680 9216 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block010.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block011.checked)

private theorem range_9216_10752 : NonnegativeRange 9216 10752 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block012.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block013.checked)

private theorem range_10752_12288 : NonnegativeRange 10752 12288 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block014.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block015.checked)

private theorem range_12288_13824 : NonnegativeRange 12288 13824 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block016.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block017.checked)

private theorem range_13824_15360 : NonnegativeRange 13824 15360 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block018.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block019.checked)

private theorem range_15360_16896 : NonnegativeRange 15360 16896 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block020.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block021.checked)

private theorem range_16896_18432 : NonnegativeRange 16896 18432 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block022.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block023.checked)

private theorem range_18432_19968 : NonnegativeRange 18432 19968 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block024.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block025.checked)

private theorem range_19968_21504 : NonnegativeRange 19968 21504 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block026.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block027.checked)

private theorem range_21504_23040 : NonnegativeRange 21504 23040 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block028.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block029.checked)

private theorem range_23040_24576 : NonnegativeRange 23040 24576 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block030.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block031.checked)

private theorem range_24576_26112 : NonnegativeRange 24576 26112 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block032.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block033.checked)

private theorem range_26112_27648 : NonnegativeRange 26112 27648 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block034.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block035.checked)

private theorem range_27648_29184 : NonnegativeRange 27648 29184 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block036.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block037.checked)

private theorem range_29184_30720 : NonnegativeRange 29184 30720 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block038.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block039.checked)

private theorem range_30720_32256 : NonnegativeRange 30720 32256 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block040.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block041.checked)

private theorem range_32256_33792 : NonnegativeRange 32256 33792 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block042.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block043.checked)

private theorem range_33792_35328 : NonnegativeRange 33792 35328 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block044.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block045.checked)

private theorem range_35328_36864 : NonnegativeRange 35328 36864 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block046.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block047.checked)

private theorem range_36864_38400 : NonnegativeRange 36864 38400 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block048.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block049.checked)

private theorem range_38400_39936 : NonnegativeRange 38400 39936 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block050.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block051.checked)

private theorem range_39936_41472 : NonnegativeRange 39936 41472 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block052.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block053.checked)

private theorem range_41472_43008 : NonnegativeRange 41472 43008 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block054.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block055.checked)

private theorem range_43008_44544 : NonnegativeRange 43008 44544 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block056.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block057.checked)

private theorem range_44544_46080 : NonnegativeRange 44544 46080 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block058.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block059.checked)

private theorem range_46080_47616 : NonnegativeRange 46080 47616 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block060.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block061.checked)

private theorem range_47616_49152 : NonnegativeRange 47616 49152 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block062.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block063.checked)

private theorem range_49152_50688 : NonnegativeRange 49152 50688 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block064.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block065.checked)

private theorem range_50688_52224 : NonnegativeRange 50688 52224 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block066.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block067.checked)

private theorem range_52224_53760 : NonnegativeRange 52224 53760 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block068.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block069.checked)

private theorem range_53760_55296 : NonnegativeRange 53760 55296 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block070.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block071.checked)

private theorem range_55296_56832 : NonnegativeRange 55296 56832 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block072.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block073.checked)

private theorem range_56832_58368 : NonnegativeRange 56832 58368 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block074.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block075.checked)

private theorem range_58368_59904 : NonnegativeRange 58368 59904 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block076.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block077.checked)

private theorem range_59904_61440 : NonnegativeRange 59904 61440 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block078.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block079.checked)

private theorem range_61440_62976 : NonnegativeRange 61440 62976 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block080.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block081.checked)

private theorem range_62976_64512 : NonnegativeRange 62976 64512 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block082.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block083.checked)

private theorem range_64512_66048 : NonnegativeRange 64512 66048 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block084.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block085.checked)

private theorem range_66048_67584 : NonnegativeRange 66048 67584 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block086.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block087.checked)

private theorem range_67584_69120 : NonnegativeRange 67584 69120 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block088.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block089.checked)

private theorem range_69120_70656 : NonnegativeRange 69120 70656 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block090.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block091.checked)

private theorem range_70656_72192 : NonnegativeRange 70656 72192 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block092.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block093.checked)

private theorem range_72192_73728 : NonnegativeRange 72192 73728 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block094.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block095.checked)

private theorem range_73728_74613 : NonnegativeRange 73728 74613 :=
  nonnegativeRange_join (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block096.checked) (sparseSchurRange_sound FlowBlocks.FlowRoot.Colex.Block097.checked)

private theorem range_0_3072 : NonnegativeRange 0 3072 :=
  nonnegativeRange_join range_0_1536 range_1536_3072

private theorem range_3072_6144 : NonnegativeRange 3072 6144 :=
  nonnegativeRange_join range_3072_4608 range_4608_6144

private theorem range_6144_9216 : NonnegativeRange 6144 9216 :=
  nonnegativeRange_join range_6144_7680 range_7680_9216

private theorem range_9216_12288 : NonnegativeRange 9216 12288 :=
  nonnegativeRange_join range_9216_10752 range_10752_12288

private theorem range_12288_15360 : NonnegativeRange 12288 15360 :=
  nonnegativeRange_join range_12288_13824 range_13824_15360

private theorem range_15360_18432 : NonnegativeRange 15360 18432 :=
  nonnegativeRange_join range_15360_16896 range_16896_18432

private theorem range_18432_21504 : NonnegativeRange 18432 21504 :=
  nonnegativeRange_join range_18432_19968 range_19968_21504

private theorem range_21504_24576 : NonnegativeRange 21504 24576 :=
  nonnegativeRange_join range_21504_23040 range_23040_24576

private theorem range_24576_27648 : NonnegativeRange 24576 27648 :=
  nonnegativeRange_join range_24576_26112 range_26112_27648

private theorem range_27648_30720 : NonnegativeRange 27648 30720 :=
  nonnegativeRange_join range_27648_29184 range_29184_30720

private theorem range_30720_33792 : NonnegativeRange 30720 33792 :=
  nonnegativeRange_join range_30720_32256 range_32256_33792

private theorem range_33792_36864 : NonnegativeRange 33792 36864 :=
  nonnegativeRange_join range_33792_35328 range_35328_36864

private theorem range_36864_39936 : NonnegativeRange 36864 39936 :=
  nonnegativeRange_join range_36864_38400 range_38400_39936

private theorem range_39936_43008 : NonnegativeRange 39936 43008 :=
  nonnegativeRange_join range_39936_41472 range_41472_43008

private theorem range_43008_46080 : NonnegativeRange 43008 46080 :=
  nonnegativeRange_join range_43008_44544 range_44544_46080

private theorem range_46080_49152 : NonnegativeRange 46080 49152 :=
  nonnegativeRange_join range_46080_47616 range_47616_49152

private theorem range_49152_52224 : NonnegativeRange 49152 52224 :=
  nonnegativeRange_join range_49152_50688 range_50688_52224

private theorem range_52224_55296 : NonnegativeRange 52224 55296 :=
  nonnegativeRange_join range_52224_53760 range_53760_55296

private theorem range_55296_58368 : NonnegativeRange 55296 58368 :=
  nonnegativeRange_join range_55296_56832 range_56832_58368

private theorem range_58368_61440 : NonnegativeRange 58368 61440 :=
  nonnegativeRange_join range_58368_59904 range_59904_61440

private theorem range_61440_64512 : NonnegativeRange 61440 64512 :=
  nonnegativeRange_join range_61440_62976 range_62976_64512

private theorem range_64512_67584 : NonnegativeRange 64512 67584 :=
  nonnegativeRange_join range_64512_66048 range_66048_67584

private theorem range_67584_70656 : NonnegativeRange 67584 70656 :=
  nonnegativeRange_join range_67584_69120 range_69120_70656

private theorem range_70656_73728 : NonnegativeRange 70656 73728 :=
  nonnegativeRange_join range_70656_72192 range_72192_73728

private theorem range_0_6144 : NonnegativeRange 0 6144 :=
  nonnegativeRange_join range_0_3072 range_3072_6144

private theorem range_6144_12288 : NonnegativeRange 6144 12288 :=
  nonnegativeRange_join range_6144_9216 range_9216_12288

private theorem range_12288_18432 : NonnegativeRange 12288 18432 :=
  nonnegativeRange_join range_12288_15360 range_15360_18432

private theorem range_18432_24576 : NonnegativeRange 18432 24576 :=
  nonnegativeRange_join range_18432_21504 range_21504_24576

private theorem range_24576_30720 : NonnegativeRange 24576 30720 :=
  nonnegativeRange_join range_24576_27648 range_27648_30720

private theorem range_30720_36864 : NonnegativeRange 30720 36864 :=
  nonnegativeRange_join range_30720_33792 range_33792_36864

private theorem range_36864_43008 : NonnegativeRange 36864 43008 :=
  nonnegativeRange_join range_36864_39936 range_39936_43008

private theorem range_43008_49152 : NonnegativeRange 43008 49152 :=
  nonnegativeRange_join range_43008_46080 range_46080_49152

private theorem range_49152_55296 : NonnegativeRange 49152 55296 :=
  nonnegativeRange_join range_49152_52224 range_52224_55296

private theorem range_55296_61440 : NonnegativeRange 55296 61440 :=
  nonnegativeRange_join range_55296_58368 range_58368_61440

private theorem range_61440_67584 : NonnegativeRange 61440 67584 :=
  nonnegativeRange_join range_61440_64512 range_64512_67584

private theorem range_67584_73728 : NonnegativeRange 67584 73728 :=
  nonnegativeRange_join range_67584_70656 range_70656_73728

private theorem range_0_12288 : NonnegativeRange 0 12288 :=
  nonnegativeRange_join range_0_6144 range_6144_12288

private theorem range_12288_24576 : NonnegativeRange 12288 24576 :=
  nonnegativeRange_join range_12288_18432 range_18432_24576

private theorem range_24576_36864 : NonnegativeRange 24576 36864 :=
  nonnegativeRange_join range_24576_30720 range_30720_36864

private theorem range_36864_49152 : NonnegativeRange 36864 49152 :=
  nonnegativeRange_join range_36864_43008 range_43008_49152

private theorem range_49152_61440 : NonnegativeRange 49152 61440 :=
  nonnegativeRange_join range_49152_55296 range_55296_61440

private theorem range_61440_73728 : NonnegativeRange 61440 73728 :=
  nonnegativeRange_join range_61440_67584 range_67584_73728

private theorem range_0_24576 : NonnegativeRange 0 24576 :=
  nonnegativeRange_join range_0_12288 range_12288_24576

private theorem range_24576_49152 : NonnegativeRange 24576 49152 :=
  nonnegativeRange_join range_24576_36864 range_36864_49152

private theorem range_49152_73728 : NonnegativeRange 49152 73728 :=
  nonnegativeRange_join range_49152_61440 range_61440_73728

private theorem range_0_49152 : NonnegativeRange 0 49152 :=
  nonnegativeRange_join range_0_24576 range_24576_49152

private theorem range_49152_74613 : NonnegativeRange 49152 74613 :=
  nonnegativeRange_join range_49152_73728 range_73728_74613

private theorem range_0_74613 : NonnegativeRange 0 74613 :=
  nonnegativeRange_join range_0_49152 range_49152_74613

theorem all_sparse_schur : NonnegativeRange 0 74613 := range_0_74613

/-- Preserve the previously checked physical four-anchor prefix. -/
theorem checked_complement (j : Slot) (lower : 7 ≤ j.val) :
    coefficientNonneg (index j) := by
  by_cases before : j.val < 84
  · intro v
    have ok := check_of_chunk (lo := 7) (width := 77) checked_complement_prefix j lower before
    exact (Exact.Matrix.RationalLDL.check_sound _ ok).posSemidef.dotProduct_mulVec_nonneg v
  · exact all_sparse_schur j (Nat.zero_le _) j.isLt

theorem remaining : RemainingChecks := remaining_of_colex checked_complement

end DiskCovering.N29.Lower.Candidate.FlowRoot.Colex
