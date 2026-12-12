module

public import DiskCovering.N27.Root.CircuitDerivatives.Part01

@[expose] public section

section
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Root.CircuitDerivatives.Circuit
open DiskCovering.N27.Root.Circuit (n1369 n146 n147 n1650 n1907 n2134 n2275 n2312 n2317 n2322 n244 n2535 n2756 n2921 n3022 n304 n3081 n3111 n3116 n3121 n3314 n3465 n3668 n3774 n3833 n3863 n3868 n3873 n4040 n4130 n418 n421 n4222 n4396 n4485 n4518 n4523 n4528 n4631 n4680 n4729 n4801 n489 n4906 n4936 n4941 n4946 n4947 n4950 n4962 n4965 n4972 n4975 n4986 n4989 n4995 n4998 n5003 n5004 n5005 n5006 n5007 n5008 n5009 n5010 n5011 n5012 n5013 n5014 n5015 n5016 n5017 n5018 n5019 n5020 n5021 n5022 n5023 n5024 n5025 n5026 n5027 n5028 n5029 n5030 n5031 n5032 n5033 n5034 n5035 n5036 n5037 n5038 n5039 n5040 n5041 n5042 n5043 n5044 n5045 n5046 n5047 n5048 n5049 n5050 n5051 n5052 n5053 n5054 n5055 n5056 n5057 n5058 n5059 n5060 n5061 n5062 n5063 n5064 n5065 n5066 n5067 n5068 n5069 n5070 n5071 n5072 n5073 n5074 n5075 n5076 n5077 n5078 n5079 n5080 n5081 n5082 n5083 n5084 n5085 n5086 n5087 n5088 n5089 n5090 n5091 n5092 n5093 n5094 n5095 n5096 n5097 n5098 n511 n5477 n5479 n5480 n5482 n5483 n5485 n5486 n5488 n5489 n5490 n5491 n5492 n5501 n5503 n5504 n5506 n5507 n5509 n5510 n5512 n5513 n5514 n5515 n5516 n5525 n5527 n5528 n5530 n5531 n5533 n5534 n5536 n5537 n5538 n5539 n5540 n5549 n5551 n5552 n5554 n5555 n5557 n5558 n5560 n5561 n5562 n5563 n5564 n5570 n5572 n5573 n5575 n5576 n5578 n5579 n5581 n5582 n5583 n5584 n5585 n5589 n5591 n5592 n5594 n5595 n5597 n5598 n5600 n5601 n5602 n5603 n5604 n5606 n5607 n5609 n5610 n5612 n5613 n5615 n5616 n5617 n5618 n5619 n5621 n5622 n5624 n5625 n5627 n5628 n5630 n5631 n5632 n5633 n5634 n5636 n5637 n5639 n5640 n5642 n5643 n5645 n5646 n5648 n5649 n5651 n5652 n5654 n5655 n5656 n5657 n5658 n5660 n5661 n5663 n5664 n5666 n5667 n5669 n5670 n5672 n5673 n5675 n5676 n5678 n5679 n5680 n5681 n5682 n5684 n5685 n5687 n5688 n5690 n5691 n5693 n5694 n5696 n5697 n5699 n5700 n5702 n5703 n5704 n5705 n5706 n5708 n5709 n5711 n5712 n5714 n5715 n5717 n5718 n572 n5720 n5721 n5723 n5724 n5726 n5727 n5728 n5729 n5730 n5732 n5733 n5735 n5736 n5738 n5739 n5741 n5742 n5744 n5745 n5747 n5748 n5749 n575 n5750 n5751 n5752 n5754 n5755 n5757 n5758 n5760 n5761 n5763 n5764 n5766 n5767 n5768 n5769 n5770 n5772 n5773 n5775 n5776 n5778 n5779 n5781 n5782 n5783 n5784 n5785 n5787 n5788 n5790 n5791 n5793 n5794 n5796 n5797 n5798 n5799 n5800 n5802 n5803 n5805 n5806 n5808 n5809 n5811 n5812 n5814 n5815 n5817 n5818 n5820 n5821 n5822 n5823 n5824 n5826 n5827 n5829 n5830 n5832 n5833 n5835 n5836 n5838 n5839 n5841 n5842 n5844 n5845 n5846 n5847 n5848 n5850 n5851 n5853 n5854 n5856 n5857 n5859 n5860 n5862 n5863 n5865 n5866 n5868 n5869 n5870 n5871 n5872 n5874 n5875 n5877 n5878 n5880 n5881 n5883 n5884 n5886 n5887 n5889 n5890 n5892 n5893 n5894 n5895 n5896 n5898 n5899 n5901 n5902 n5904 n5905 n5907 n5908 n5910 n5911 n5913 n5914 n5915 n5916 n5917 n5918 n5920 n5921 n5923 n5924 n5926 n5927 n5929 n5930 n5932 n5933 n5934 n5935 n5936 n5938 n5939 n5941 n5942 n5944 n5945 n5947 n5948 n5949 n5950 n5951 n5953 n5954 n5956 n5957 n5959 n5960 n5962 n5963 n5964 n5965 n5966 n5968 n5969 n5971 n5972 n5974 n5975 n5977 n5978 n5980 n5981 n5983 n5984 n5986 n5987 n5989 n5990 n5991 n5992 n5994 n5995 n5997 n5998 n6000 n6001 n6003 n6004 n6006 n6007 n6009 n6010 n6012 n6013 n6015 n6016 n6017 n6018 n6020 n6021 n6023 n6024 n6026 n6027 n6029 n6030 n6032 n6033 n6035 n6036 n6038 n6039 n6041 n6042 n6043 n6044 n6046 n6047 n6049 n6050 n6052 n6053 n6055 n6056 n6058 n6059 n6061 n6062 n6064 n6065 n6067 n6068 n6069 n6070 n6072 n6073 n6075 n6076 n6078 n6079 n6081 n6082 n6084 n6085 n6087 n6088 n6090 n6091 n6092 n6093 n6094 n6096 n6097 n6099 n6100 n6102 n6103 n6105 n6106 n6108 n6109 n6111 n6112 n6113 n6114 n6116 n6117 n6119 n6120 n6122 n6123 n6125 n6126 n6128 n6129 n6130 n6131 n6133 n6134 n6136 n6137 n6139 n6140 n6142 n6143 n6145 n6146 n6147 n6148 n6150 n6151 n6153 n6154 n6156 n6157 n6159 n6160 n6162 n6163 n6165 n6166 n6168 n6169 n6171 n6172 n6173 n6174 n6176 n6177 n6179 n618 n6180 n6182 n6183 n6185 n6186 n6188 n6189 n6191 n6192 n6194 n6195 n6197 n6198 n6199 n6200 n6202 n6203 n6205 n6206 n6208 n6209 n6211 n6212 n6214 n6215 n6217 n6218 n6220 n6221 n6223 n6224 n6225 n6226 n6228 n6229 n6231 n6232 n6234 n6235 n6237 n6238 n6240 n6241 n6243 n6244 n6246 n6247 n6249 n6250 n6251 n6252 n6254 n6255 n6257 n6258 n6260 n6261 n6263 n6264 n6266 n6267 n6269 n6270 n6272 n6273 n6274 n6275 n6276 n6278 n6279 n6281 n6282 n6284 n6285 n6287 n6288 n6290 n6291 n6293 n6294 n6295 n6296 n6298 n6299 n6301 n6302 n6304 n6305 n6307 n6308 n6310 n6311 n6312 n6313 n6315 n6316 n6318 n6319 n6321 n6322 n6324 n6325 n6327 n6328 n6329 n6330 n647 n708 n711 n716 n753 n77 n826 n829 n839 n900 n903 n917 n95)

theorem drv5003_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5003 (Function.update z (0 : Fin 8) t))
      (n5477 z) (z 0) :=
  (drv5000_0 z hz).add (drv5002_0 z hz)

theorem drv5003_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5003 (Function.update z (1 : Fin 8) t))
      (n5501 z) (z 1) :=
  (drv5000_1 z hz).add (drv5002_1 z hz)

theorem drv5003_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5003 (Function.update z (2 : Fin 8) t))
      (n5525 z) (z 2) :=
  (drv5000_2 z hz).add (drv5002_2 z hz)

theorem drv5003_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5003 (Function.update z (3 : Fin 8) t))
      (n5549 z) (z 3) :=
  (drv5000_3 z hz).add (drv5002_3 z hz)

theorem drv5003_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5003 (Function.update z (4 : Fin 8) t))
      (n5570 z) (z 4) :=
  (drv5000_4 z hz).add (drv5002_4 z hz)

theorem drv5003_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5003 (Function.update z (5 : Fin 8) t))
      (n5589 z) (z 5) :=
  (drv5000_5 z hz).add (drv5002_5 z hz)

theorem drv5003_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5003 (Function.update z (6 : Fin 8) t))
      (n5589 z) (z 6) :=
  (drv5000_6 z hz).add (drv5002_6 z hz)

theorem drv5003_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5003 (Function.update z (7 : Fin 8) t))
      (n5589 z) (z 7) :=
  (drv5000_7 z hz).add (drv5002_7 z hz)

theorem drv5004_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5004 (Function.update z (0 : Fin 8) t))
      (n5479 z) (z 0) :=
  update_mul_at z 0 n4962 n421 (n147 z) (n1369 z)
    (drv4962_0 z hz) (drv421_0 z hz)

theorem drv5004_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5004 (Function.update z (1 : Fin 8) t))
      (n5503 z) (z 1) :=
  update_mul_at z 1 n4962 n421 (n147 z) (n1650 z)
    (drv4962_1 z hz) (drv421_1 z hz)

theorem drv5004_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5004 (Function.update z (2 : Fin 8) t))
      (n5527 z) (z 2) :=
  update_mul_at z 2 n4962 n421 (n147 z) (n1907 z)
    (drv4962_2 z hz) (drv421_2 z hz)

theorem drv5004_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5004 (Function.update z (3 : Fin 8) t))
      (n5551 z) (z 3) :=
  update_mul_at z 3 n4962 n421 (n147 z) (n2134 z)
    (drv4962_3 z hz) (drv421_3 z hz)

theorem drv5004_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5004 (Function.update z (4 : Fin 8) t))
      (n5572 z) (z 4) :=
  update_mul_at z 4 n4962 n421 (n147 z) (n2275 z)
    (drv4962_4 z hz) (drv421_4 z hz)

theorem drv5004_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5004 (Function.update z (5 : Fin 8) t))
      (n5591 z) (z 5) :=
  update_mul_at z 5 n4962 n421 (n147 z) (n2312 z)
    (drv4962_5 z hz) (drv421_5 z hz)

theorem drv5004_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5004 (Function.update z (6 : Fin 8) t))
      (n5606 z) (z 6) :=
  update_mul_at z 6 n4962 n421 (n147 z) (n2317 z)
    (drv4962_6 z hz) (drv421_6 z hz)

theorem drv5004_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5004 (Function.update z (7 : Fin 8) t))
      (n5621 z) (z 7) :=
  update_mul_at z 7 n4962 n421 (n147 z) (n2322 z)
    (drv4962_7 z hz) (drv421_7 z hz)

theorem drv5005_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5005 (Function.update z (0 : Fin 8) t))
      (n5480 z) (z 0) :=
  (drv5003_0 z hz).add (drv5004_0 z hz)

theorem drv5005_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5005 (Function.update z (1 : Fin 8) t))
      (n5504 z) (z 1) :=
  (drv5003_1 z hz).add (drv5004_1 z hz)

theorem drv5005_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5005 (Function.update z (2 : Fin 8) t))
      (n5528 z) (z 2) :=
  (drv5003_2 z hz).add (drv5004_2 z hz)

theorem drv5005_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5005 (Function.update z (3 : Fin 8) t))
      (n5552 z) (z 3) :=
  (drv5003_3 z hz).add (drv5004_3 z hz)

theorem drv5005_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5005 (Function.update z (4 : Fin 8) t))
      (n5573 z) (z 4) :=
  (drv5003_4 z hz).add (drv5004_4 z hz)

theorem drv5005_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5005 (Function.update z (5 : Fin 8) t))
      (n5592 z) (z 5) :=
  (drv5003_5 z hz).add (drv5004_5 z hz)

theorem drv5005_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5005 (Function.update z (6 : Fin 8) t))
      (n5607 z) (z 6) :=
  (drv5003_6 z hz).add (drv5004_6 z hz)

theorem drv5005_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5005 (Function.update z (7 : Fin 8) t))
      (n5622 z) (z 7) :=
  (drv5003_7 z hz).add (drv5004_7 z hz)

theorem drv5006_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5006 (Function.update z (0 : Fin 8) t))
      (n5482 z) (z 0) :=
  update_mul_at z 0 n4986 n575 (n147 z) (n2535 z)
    (drv4986_0 z hz) (drv575_0 z hz)

theorem drv5006_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5006 (Function.update z (1 : Fin 8) t))
      (n5506 z) (z 1) :=
  update_mul_at z 1 n4986 n575 (n147 z) (n2756 z)
    (drv4986_1 z hz) (drv575_1 z hz)

theorem drv5006_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5006 (Function.update z (2 : Fin 8) t))
      (n5530 z) (z 2) :=
  update_mul_at z 2 n4986 n575 (n147 z) (n2921 z)
    (drv4986_2 z hz) (drv575_2 z hz)

theorem drv5006_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5006 (Function.update z (3 : Fin 8) t))
      (n5554 z) (z 3) :=
  update_mul_at z 3 n4986 n575 (n147 z) (n3022 z)
    (drv4986_3 z hz) (drv575_3 z hz)

theorem drv5006_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5006 (Function.update z (4 : Fin 8) t))
      (n5575 z) (z 4) :=
  update_mul_at z 4 n4986 n575 (n147 z) (n3081 z)
    (drv4986_4 z hz) (drv575_4 z hz)

theorem drv5006_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5006 (Function.update z (5 : Fin 8) t))
      (n5594 z) (z 5) :=
  update_mul_at z 5 n4986 n575 (n147 z) (n3111 z)
    (drv4986_5 z hz) (drv575_5 z hz)

theorem drv5006_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5006 (Function.update z (6 : Fin 8) t))
      (n5609 z) (z 6) :=
  update_mul_at z 6 n4986 n575 (n147 z) (n3116 z)
    (drv4986_6 z hz) (drv575_6 z hz)

theorem drv5006_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5006 (Function.update z (7 : Fin 8) t))
      (n5624 z) (z 7) :=
  update_mul_at z 7 n4986 n575 (n147 z) (n3121 z)
    (drv4986_7 z hz) (drv575_7 z hz)

theorem drv5007_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5007 (Function.update z (0 : Fin 8) t))
      (n5483 z) (z 0) :=
  (drv5005_0 z hz).add (drv5006_0 z hz)

theorem drv5007_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5007 (Function.update z (1 : Fin 8) t))
      (n5507 z) (z 1) :=
  (drv5005_1 z hz).add (drv5006_1 z hz)

theorem drv5007_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5007 (Function.update z (2 : Fin 8) t))
      (n5531 z) (z 2) :=
  (drv5005_2 z hz).add (drv5006_2 z hz)

theorem drv5007_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5007 (Function.update z (3 : Fin 8) t))
      (n5555 z) (z 3) :=
  (drv5005_3 z hz).add (drv5006_3 z hz)

theorem drv5007_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5007 (Function.update z (4 : Fin 8) t))
      (n5576 z) (z 4) :=
  (drv5005_4 z hz).add (drv5006_4 z hz)

theorem drv5007_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5007 (Function.update z (5 : Fin 8) t))
      (n5595 z) (z 5) :=
  (drv5005_5 z hz).add (drv5006_5 z hz)

theorem drv5007_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5007 (Function.update z (6 : Fin 8) t))
      (n5610 z) (z 6) :=
  (drv5005_6 z hz).add (drv5006_6 z hz)

theorem drv5007_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5007 (Function.update z (7 : Fin 8) t))
      (n5625 z) (z 7) :=
  (drv5005_7 z hz).add (drv5006_7 z hz)

theorem drv5008_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5008 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5008, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-7752261988459043 / 10000000000000000) : ℚ) : ℝ)

theorem drv5008_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5008 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5008, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-7752261988459043 / 10000000000000000) : ℚ) : ℝ)

theorem drv5008_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5008 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5008, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-7752261988459043 / 10000000000000000) : ℚ) : ℝ)

theorem drv5008_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5008 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5008, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-7752261988459043 / 10000000000000000) : ℚ) : ℝ)

theorem drv5008_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5008 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5008, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-7752261988459043 / 10000000000000000) : ℚ) : ℝ)

theorem drv5008_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5008 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5008, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-7752261988459043 / 10000000000000000) : ℚ) : ℝ)

theorem drv5008_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5008 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5008, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-7752261988459043 / 10000000000000000) : ℚ) : ℝ)

theorem drv5008_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5008 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5008, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-7752261988459043 / 10000000000000000) : ℚ) : ℝ)

theorem drv5009_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5009 (Function.update z (0 : Fin 8) t))
      (n5485 z) (z 0) :=
  update_mul_at z 0 n5008 n711 (n147 z) (n3314 z)
    (drv5008_0 z hz) (drv711_0 z hz)

theorem drv5009_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5009 (Function.update z (1 : Fin 8) t))
      (n5509 z) (z 1) :=
  update_mul_at z 1 n5008 n711 (n147 z) (n3465 z)
    (drv5008_1 z hz) (drv711_1 z hz)

theorem drv5009_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5009 (Function.update z (2 : Fin 8) t))
      (n5533 z) (z 2) :=
  update_mul_at z 2 n5008 n711 (n147 z) (n3668 z)
    (drv5008_2 z hz) (drv711_2 z hz)

theorem drv5009_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5009 (Function.update z (3 : Fin 8) t))
      (n5557 z) (z 3) :=
  update_mul_at z 3 n5008 n711 (n147 z) (n3774 z)
    (drv5008_3 z hz) (drv711_3 z hz)

theorem drv5009_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5009 (Function.update z (4 : Fin 8) t))
      (n5578 z) (z 4) :=
  update_mul_at z 4 n5008 n711 (n147 z) (n3833 z)
    (drv5008_4 z hz) (drv711_4 z hz)

theorem drv5009_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5009 (Function.update z (5 : Fin 8) t))
      (n5597 z) (z 5) :=
  update_mul_at z 5 n5008 n711 (n147 z) (n3863 z)
    (drv5008_5 z hz) (drv711_5 z hz)

theorem drv5009_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5009 (Function.update z (6 : Fin 8) t))
      (n5612 z) (z 6) :=
  update_mul_at z 6 n5008 n711 (n147 z) (n3868 z)
    (drv5008_6 z hz) (drv711_6 z hz)

theorem drv5009_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5009 (Function.update z (7 : Fin 8) t))
      (n5627 z) (z 7) :=
  update_mul_at z 7 n5008 n711 (n147 z) (n3873 z)
    (drv5008_7 z hz) (drv711_7 z hz)

theorem drv5010_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5010 (Function.update z (0 : Fin 8) t))
      (n5486 z) (z 0) :=
  (drv5007_0 z hz).add (drv5009_0 z hz)

theorem drv5010_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5010 (Function.update z (1 : Fin 8) t))
      (n5510 z) (z 1) :=
  (drv5007_1 z hz).add (drv5009_1 z hz)

theorem drv5010_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5010 (Function.update z (2 : Fin 8) t))
      (n5534 z) (z 2) :=
  (drv5007_2 z hz).add (drv5009_2 z hz)

theorem drv5010_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5010 (Function.update z (3 : Fin 8) t))
      (n5558 z) (z 3) :=
  (drv5007_3 z hz).add (drv5009_3 z hz)

theorem drv5010_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5010 (Function.update z (4 : Fin 8) t))
      (n5579 z) (z 4) :=
  (drv5007_4 z hz).add (drv5009_4 z hz)

theorem drv5010_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5010 (Function.update z (5 : Fin 8) t))
      (n5598 z) (z 5) :=
  (drv5007_5 z hz).add (drv5009_5 z hz)

theorem drv5010_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5010 (Function.update z (6 : Fin 8) t))
      (n5613 z) (z 6) :=
  (drv5007_6 z hz).add (drv5009_6 z hz)

theorem drv5010_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5010 (Function.update z (7 : Fin 8) t))
      (n5628 z) (z 7) :=
  (drv5007_7 z hz).add (drv5009_7 z hz)

theorem drv5011_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5011 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5011, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-14534795386406539 / 10000000000000000) : ℚ) : ℝ)

theorem drv5011_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5011 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5011, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-14534795386406539 / 10000000000000000) : ℚ) : ℝ)

theorem drv5011_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5011 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5011, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-14534795386406539 / 10000000000000000) : ℚ) : ℝ)

theorem drv5011_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5011 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5011, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-14534795386406539 / 10000000000000000) : ℚ) : ℝ)

theorem drv5011_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5011 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5011, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-14534795386406539 / 10000000000000000) : ℚ) : ℝ)

theorem drv5011_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5011 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5011, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-14534795386406539 / 10000000000000000) : ℚ) : ℝ)

theorem drv5011_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5011 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5011, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-14534795386406539 / 10000000000000000) : ℚ) : ℝ)

theorem drv5011_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5011 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5011, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-14534795386406539 / 10000000000000000) : ℚ) : ℝ)

theorem drv5012_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5012 (Function.update z (0 : Fin 8) t))
      (n5488 z) (z 0) :=
  update_mul_at z 0 n5011 n829 (n147 z) (n4040 z)
    (drv5011_0 z hz) (drv829_0 z hz)

theorem drv5012_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5012 (Function.update z (1 : Fin 8) t))
      (n5512 z) (z 1) :=
  update_mul_at z 1 n5011 n829 (n147 z) (n4130 z)
    (drv5011_1 z hz) (drv829_1 z hz)

theorem drv5012_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5012 (Function.update z (2 : Fin 8) t))
      (n5536 z) (z 2) :=
  update_mul_at z 2 n5011 n829 (n147 z) (n4222 z)
    (drv5011_2 z hz) (drv829_2 z hz)

theorem drv5012_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5012 (Function.update z (3 : Fin 8) t))
      (n5560 z) (z 3) :=
  update_mul_at z 3 n5011 n829 (n147 z) (n4396 z)
    (drv5011_3 z hz) (drv829_3 z hz)

theorem drv5012_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5012 (Function.update z (4 : Fin 8) t))
      (n5581 z) (z 4) :=
  update_mul_at z 4 n5011 n829 (n147 z) (n4485 z)
    (drv5011_4 z hz) (drv829_4 z hz)

theorem drv5012_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5012 (Function.update z (5 : Fin 8) t))
      (n5600 z) (z 5) :=
  update_mul_at z 5 n5011 n829 (n147 z) (n4518 z)
    (drv5011_5 z hz) (drv829_5 z hz)

theorem drv5012_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5012 (Function.update z (6 : Fin 8) t))
      (n5615 z) (z 6) :=
  update_mul_at z 6 n5011 n829 (n147 z) (n4523 z)
    (drv5011_6 z hz) (drv829_6 z hz)

theorem drv5012_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5012 (Function.update z (7 : Fin 8) t))
      (n5630 z) (z 7) :=
  update_mul_at z 7 n5011 n829 (n147 z) (n4528 z)
    (drv5011_7 z hz) (drv829_7 z hz)

theorem drv5013_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5013 (Function.update z (0 : Fin 8) t))
      (n5489 z) (z 0) :=
  (drv5010_0 z hz).add (drv5012_0 z hz)

theorem drv5013_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5013 (Function.update z (1 : Fin 8) t))
      (n5513 z) (z 1) :=
  (drv5010_1 z hz).add (drv5012_1 z hz)

theorem drv5013_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5013 (Function.update z (2 : Fin 8) t))
      (n5537 z) (z 2) :=
  (drv5010_2 z hz).add (drv5012_2 z hz)

theorem drv5013_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5013 (Function.update z (3 : Fin 8) t))
      (n5561 z) (z 3) :=
  (drv5010_3 z hz).add (drv5012_3 z hz)

theorem drv5013_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5013 (Function.update z (4 : Fin 8) t))
      (n5582 z) (z 4) :=
  (drv5010_4 z hz).add (drv5012_4 z hz)

theorem drv5013_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5013 (Function.update z (5 : Fin 8) t))
      (n5601 z) (z 5) :=
  (drv5010_5 z hz).add (drv5012_5 z hz)

theorem drv5013_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5013 (Function.update z (6 : Fin 8) t))
      (n5616 z) (z 6) :=
  (drv5010_6 z hz).add (drv5012_6 z hz)

theorem drv5013_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5013 (Function.update z (7 : Fin 8) t))
      (n5631 z) (z 7) :=
  (drv5010_7 z hz).add (drv5012_7 z hz)

theorem drv5014_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5014 (Function.update z (0 : Fin 8) t))
      (n5490 z) (z 0) :=
  (drv5013_0 z hz).add (drv4968_0 z hz)

theorem drv5014_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5014 (Function.update z (1 : Fin 8) t))
      (n5514 z) (z 1) :=
  (drv5013_1 z hz).add (drv4968_1 z hz)

theorem drv5014_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5014 (Function.update z (2 : Fin 8) t))
      (n5538 z) (z 2) :=
  (drv5013_2 z hz).add (drv4968_2 z hz)

theorem drv5014_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5014 (Function.update z (3 : Fin 8) t))
      (n5562 z) (z 3) :=
  (drv5013_3 z hz).add (drv4968_3 z hz)

theorem drv5014_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5014 (Function.update z (4 : Fin 8) t))
      (n5583 z) (z 4) :=
  (drv5013_4 z hz).add (drv4968_4 z hz)

theorem drv5014_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5014 (Function.update z (5 : Fin 8) t))
      (n5602 z) (z 5) :=
  (drv5013_5 z hz).add (drv4968_5 z hz)

theorem drv5014_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5014 (Function.update z (6 : Fin 8) t))
      (n5617 z) (z 6) :=
  (drv5013_6 z hz).add (drv4968_6 z hz)

theorem drv5014_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5014 (Function.update z (7 : Fin 8) t))
      (n5632 z) (z 7) :=
  (drv5013_7 z hz).add (drv4968_7 z hz)

theorem drv5015_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5015 (Function.update z (0 : Fin 8) t))
      (n5491 z) (z 0) :=
  (drv5014_0 z hz).neg

theorem drv5015_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5015 (Function.update z (1 : Fin 8) t))
      (n5515 z) (z 1) :=
  (drv5014_1 z hz).neg

theorem drv5015_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5015 (Function.update z (2 : Fin 8) t))
      (n5539 z) (z 2) :=
  (drv5014_2 z hz).neg

theorem drv5015_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5015 (Function.update z (3 : Fin 8) t))
      (n5563 z) (z 3) :=
  (drv5014_3 z hz).neg

theorem drv5015_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5015 (Function.update z (4 : Fin 8) t))
      (n5584 z) (z 4) :=
  (drv5014_4 z hz).neg

theorem drv5015_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5015 (Function.update z (5 : Fin 8) t))
      (n5603 z) (z 5) :=
  (drv5014_5 z hz).neg

theorem drv5015_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5015 (Function.update z (6 : Fin 8) t))
      (n5618 z) (z 6) :=
  (drv5014_6 z hz).neg

theorem drv5015_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5015 (Function.update z (7 : Fin 8) t))
      (n5633 z) (z 7) :=
  (drv5014_7 z hz).neg

theorem drv5016_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5016 (Function.update z (0 : Fin 8) t))
      (n5492 z) (z 0) :=
  (drv2_0 z hz).add (drv5015_0 z hz)

theorem drv5016_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5016 (Function.update z (1 : Fin 8) t))
      (n5516 z) (z 1) :=
  (drv2_1 z hz).add (drv5015_1 z hz)

theorem drv5016_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5016 (Function.update z (2 : Fin 8) t))
      (n5540 z) (z 2) :=
  (drv2_2 z hz).add (drv5015_2 z hz)

theorem drv5016_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5016 (Function.update z (3 : Fin 8) t))
      (n5564 z) (z 3) :=
  (drv2_3 z hz).add (drv5015_3 z hz)

theorem drv5016_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5016 (Function.update z (4 : Fin 8) t))
      (n5585 z) (z 4) :=
  (drv2_4 z hz).add (drv5015_4 z hz)

theorem drv5016_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5016 (Function.update z (5 : Fin 8) t))
      (n5604 z) (z 5) :=
  (drv2_5 z hz).add (drv5015_5 z hz)

theorem drv5016_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5016 (Function.update z (6 : Fin 8) t))
      (n5619 z) (z 6) :=
  (drv2_6 z hz).add (drv5015_6 z hz)

theorem drv5016_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5016 (Function.update z (7 : Fin 8) t))
      (n5634 z) (z 7) :=
  (drv2_7 z hz).add (drv5015_7 z hz)

theorem drv5017_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5017 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5017, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-14683242497739957 / 10000000000000000) : ℚ) : ℝ)

theorem drv5017_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5017 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5017, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-14683242497739957 / 10000000000000000) : ℚ) : ℝ)

theorem drv5017_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5017 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5017, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-14683242497739957 / 10000000000000000) : ℚ) : ℝ)

theorem drv5017_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5017 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5017, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-14683242497739957 / 10000000000000000) : ℚ) : ℝ)

theorem drv5017_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5017 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5017, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-14683242497739957 / 10000000000000000) : ℚ) : ℝ)

theorem drv5017_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5017 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5017, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-14683242497739957 / 10000000000000000) : ℚ) : ℝ)

theorem drv5017_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5017 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5017, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-14683242497739957 / 10000000000000000) : ℚ) : ℝ)

theorem drv5017_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5017 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5017, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-14683242497739957 / 10000000000000000) : ℚ) : ℝ)

theorem drv5018_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5018 (Function.update z (0 : Fin 8) t))
      (n5636 z) (z 0) :=
  update_mul_at z 0 n5017 n77 (n147 z) (n244 z)
    (drv5017_0 z hz) (drv77_0 z hz)

theorem drv5018_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5018 (Function.update z (1 : Fin 8) t))
      (n5660 z) (z 1) :=
  update_mul_at z 1 n5017 n77 (n147 z) (n489 z)
    (drv5017_1 z hz) (drv77_1 z hz)

theorem drv5018_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5018 (Function.update z (2 : Fin 8) t))
      (n5684 z) (z 2) :=
  update_mul_at z 2 n5017 n77 (n147 z) (n618 z)
    (drv5017_2 z hz) (drv77_2 z hz)

theorem drv5018_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5018 (Function.update z (3 : Fin 8) t))
      (n5708 z) (z 3) :=
  update_mul_at z 3 n5017 n77 (n147 z) (n716 z)
    (drv5017_3 z hz) (drv77_3 z hz)

theorem drv5018_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5018 (Function.update z (4 : Fin 8) t))
      (n5708 z) (z 4) :=
  update_mul_at z 4 n5017 n77 (n147 z) (n716 z)
    (drv5017_4 z hz) (drv77_4 z hz)

theorem drv5018_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5018 (Function.update z (5 : Fin 8) t))
      (n5708 z) (z 5) :=
  update_mul_at z 5 n5017 n77 (n147 z) (n716 z)
    (drv5017_5 z hz) (drv77_5 z hz)

theorem drv5018_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5018 (Function.update z (6 : Fin 8) t))
      (n5708 z) (z 6) :=
  update_mul_at z 6 n5017 n77 (n147 z) (n716 z)
    (drv5017_6 z hz) (drv77_6 z hz)

theorem drv5018_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5018 (Function.update z (7 : Fin 8) t))
      (n5708 z) (z 7) :=
  update_mul_at z 7 n5017 n77 (n147 z) (n716 z)
    (drv5017_7 z hz) (drv77_7 z hz)

theorem drv5019_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5019 (Function.update z (0 : Fin 8) t))
      (n5637 z) (z 0) :=
  (drv147_0 z hz).add (drv5018_0 z hz)

theorem drv5019_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5019 (Function.update z (1 : Fin 8) t))
      (n5661 z) (z 1) :=
  (drv147_1 z hz).add (drv5018_1 z hz)

theorem drv5019_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5019 (Function.update z (2 : Fin 8) t))
      (n5685 z) (z 2) :=
  (drv147_2 z hz).add (drv5018_2 z hz)

theorem drv5019_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5019 (Function.update z (3 : Fin 8) t))
      (n5709 z) (z 3) :=
  (drv147_3 z hz).add (drv5018_3 z hz)

theorem drv5019_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5019 (Function.update z (4 : Fin 8) t))
      (n5709 z) (z 4) :=
  (drv147_4 z hz).add (drv5018_4 z hz)

theorem drv5019_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5019 (Function.update z (5 : Fin 8) t))
      (n5709 z) (z 5) :=
  (drv147_5 z hz).add (drv5018_5 z hz)

theorem drv5019_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5019 (Function.update z (6 : Fin 8) t))
      (n5709 z) (z 6) :=
  (drv147_6 z hz).add (drv5018_6 z hz)

theorem drv5019_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5019 (Function.update z (7 : Fin 8) t))
      (n5709 z) (z 7) :=
  (drv147_7 z hz).add (drv5018_7 z hz)

theorem drv5020_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5020 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5020, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((2781137565918837 / 400000000000000) : ℚ) : ℝ)

theorem drv5020_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5020 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5020, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((2781137565918837 / 400000000000000) : ℚ) : ℝ)

theorem drv5020_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5020 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5020, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((2781137565918837 / 400000000000000) : ℚ) : ℝ)

theorem drv5020_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5020 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5020, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((2781137565918837 / 400000000000000) : ℚ) : ℝ)

theorem drv5020_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5020 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5020, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((2781137565918837 / 400000000000000) : ℚ) : ℝ)

theorem drv5020_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5020 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5020, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((2781137565918837 / 400000000000000) : ℚ) : ℝ)

theorem drv5020_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5020 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5020, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((2781137565918837 / 400000000000000) : ℚ) : ℝ)

theorem drv5020_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5020 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5020, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((2781137565918837 / 400000000000000) : ℚ) : ℝ)

theorem drv5021_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5021 (Function.update z (0 : Fin 8) t))
      (n5639 z) (z 0) :=
  update_mul_at z 0 n5020 n95 (n147 z) (n304 z)
    (drv5020_0 z hz) (drv95_0 z hz)

theorem drv5021_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5021 (Function.update z (1 : Fin 8) t))
      (n5663 z) (z 1) :=
  update_mul_at z 1 n5020 n95 (n147 z) (n511 z)
    (drv5020_1 z hz) (drv95_1 z hz)

theorem drv5021_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5021 (Function.update z (2 : Fin 8) t))
      (n5687 z) (z 2) :=
  update_mul_at z 2 n5020 n95 (n147 z) (n647 z)
    (drv5020_2 z hz) (drv95_2 z hz)

theorem drv5021_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5021 (Function.update z (3 : Fin 8) t))
      (n5711 z) (z 3) :=
  update_mul_at z 3 n5020 n95 (n147 z) (n753 z)
    (drv5020_3 z hz) (drv95_3 z hz)

theorem drv5021_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5021 (Function.update z (4 : Fin 8) t))
      (n5732 z) (z 4) :=
  update_mul_at z 4 n5020 n95 (n147 z) (n839 z)
    (drv5020_4 z hz) (drv95_4 z hz)

theorem drv5021_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5021 (Function.update z (5 : Fin 8) t))
      (n5663 z) (z 5) :=
  update_mul_at z 5 n5020 n95 (n147 z) (n511 z)
    (drv5020_5 z hz) (drv95_5 z hz)

theorem drv5021_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5021 (Function.update z (6 : Fin 8) t))
      (n5663 z) (z 6) :=
  update_mul_at z 6 n5020 n95 (n147 z) (n511 z)
    (drv5020_6 z hz) (drv95_6 z hz)

theorem drv5021_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5021 (Function.update z (7 : Fin 8) t))
      (n5663 z) (z 7) :=
  update_mul_at z 7 n5020 n95 (n147 z) (n511 z)
    (drv5020_7 z hz) (drv95_7 z hz)

theorem drv5022_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5022 (Function.update z (0 : Fin 8) t))
      (n5640 z) (z 0) :=
  (drv5019_0 z hz).add (drv5021_0 z hz)

theorem drv5022_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5022 (Function.update z (1 : Fin 8) t))
      (n5664 z) (z 1) :=
  (drv5019_1 z hz).add (drv5021_1 z hz)

theorem drv5022_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5022 (Function.update z (2 : Fin 8) t))
      (n5688 z) (z 2) :=
  (drv5019_2 z hz).add (drv5021_2 z hz)

theorem drv5022_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5022 (Function.update z (3 : Fin 8) t))
      (n5712 z) (z 3) :=
  (drv5019_3 z hz).add (drv5021_3 z hz)

theorem drv5022_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5022 (Function.update z (4 : Fin 8) t))
      (n5733 z) (z 4) :=
  (drv5019_4 z hz).add (drv5021_4 z hz)

theorem drv5022_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5022 (Function.update z (5 : Fin 8) t))
      (n5752 z) (z 5) :=
  (drv5019_5 z hz).add (drv5021_5 z hz)

theorem drv5022_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5022 (Function.update z (6 : Fin 8) t))
      (n5752 z) (z 6) :=
  (drv5019_6 z hz).add (drv5021_6 z hz)

theorem drv5022_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5022 (Function.update z (7 : Fin 8) t))
      (n5752 z) (z 7) :=
  (drv5019_7 z hz).add (drv5021_7 z hz)

theorem drv5023_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5023 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5023, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-11425576901902611 / 1250000000000000) : ℚ) : ℝ)

theorem drv5023_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5023 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5023, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-11425576901902611 / 1250000000000000) : ℚ) : ℝ)

theorem drv5023_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5023 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5023, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-11425576901902611 / 1250000000000000) : ℚ) : ℝ)

theorem drv5023_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5023 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5023, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-11425576901902611 / 1250000000000000) : ℚ) : ℝ)

theorem drv5023_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5023 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5023, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-11425576901902611 / 1250000000000000) : ℚ) : ℝ)

theorem drv5023_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5023 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5023, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-11425576901902611 / 1250000000000000) : ℚ) : ℝ)

theorem drv5023_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5023 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5023, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-11425576901902611 / 1250000000000000) : ℚ) : ℝ)

theorem drv5023_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5023 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5023, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-11425576901902611 / 1250000000000000) : ℚ) : ℝ)

theorem drv5024_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5024 (Function.update z (0 : Fin 8) t))
      (n5642 z) (z 0) :=
  update_mul_at z 0 n5023 n146 (n147 z) (n418 z)
    (drv5023_0 z hz) (drv146_0 z hz)

theorem drv5024_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5024 (Function.update z (1 : Fin 8) t))
      (n5666 z) (z 1) :=
  update_mul_at z 1 n5023 n146 (n147 z) (n572 z)
    (drv5023_1 z hz) (drv146_1 z hz)

theorem drv5024_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5024 (Function.update z (2 : Fin 8) t))
      (n5690 z) (z 2) :=
  update_mul_at z 2 n5023 n146 (n147 z) (n708 z)
    (drv5023_2 z hz) (drv146_2 z hz)

theorem drv5024_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5024 (Function.update z (3 : Fin 8) t))
      (n5714 z) (z 3) :=
  update_mul_at z 3 n5023 n146 (n147 z) (n826 z)
    (drv5023_3 z hz) (drv146_3 z hz)

theorem drv5024_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5024 (Function.update z (4 : Fin 8) t))
      (n5735 z) (z 4) :=
  update_mul_at z 4 n5023 n146 (n147 z) (n900 z)
    (drv5023_4 z hz) (drv146_4 z hz)

theorem drv5024_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5024 (Function.update z (5 : Fin 8) t))
      (n5754 z) (z 5) :=
  update_mul_at z 5 n5023 n146 (n147 z) (n917 z)
    (drv5023_5 z hz) (drv146_5 z hz)

theorem drv5024_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5024 (Function.update z (6 : Fin 8) t))
      (n5754 z) (z 6) :=
  update_mul_at z 6 n5023 n146 (n147 z) (n917 z)
    (drv5023_6 z hz) (drv146_6 z hz)

theorem drv5024_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5024 (Function.update z (7 : Fin 8) t))
      (n5754 z) (z 7) :=
  update_mul_at z 7 n5023 n146 (n147 z) (n917 z)
    (drv5023_7 z hz) (drv146_7 z hz)

theorem drv5025_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5025 (Function.update z (0 : Fin 8) t))
      (n5643 z) (z 0) :=
  (drv5022_0 z hz).add (drv5024_0 z hz)

theorem drv5025_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5025 (Function.update z (1 : Fin 8) t))
      (n5667 z) (z 1) :=
  (drv5022_1 z hz).add (drv5024_1 z hz)

theorem drv5025_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5025 (Function.update z (2 : Fin 8) t))
      (n5691 z) (z 2) :=
  (drv5022_2 z hz).add (drv5024_2 z hz)

theorem drv5025_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5025 (Function.update z (3 : Fin 8) t))
      (n5715 z) (z 3) :=
  (drv5022_3 z hz).add (drv5024_3 z hz)

theorem drv5025_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5025 (Function.update z (4 : Fin 8) t))
      (n5736 z) (z 4) :=
  (drv5022_4 z hz).add (drv5024_4 z hz)

theorem drv5025_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5025 (Function.update z (5 : Fin 8) t))
      (n5755 z) (z 5) :=
  (drv5022_5 z hz).add (drv5024_5 z hz)

theorem drv5025_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5025 (Function.update z (6 : Fin 8) t))
      (n5755 z) (z 6) :=
  (drv5022_6 z hz).add (drv5024_6 z hz)

theorem drv5025_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5025 (Function.update z (7 : Fin 8) t))
      (n5755 z) (z 7) :=
  (drv5022_7 z hz).add (drv5024_7 z hz)

theorem drv5026_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5026 (Function.update z (0 : Fin 8) t))
      (n5645 z) (z 0) :=
  update_mul_at z 0 n4965 n421 (n147 z) (n1369 z)
    (drv4965_0 z hz) (drv421_0 z hz)

theorem drv5026_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5026 (Function.update z (1 : Fin 8) t))
      (n5669 z) (z 1) :=
  update_mul_at z 1 n4965 n421 (n147 z) (n1650 z)
    (drv4965_1 z hz) (drv421_1 z hz)

theorem drv5026_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5026 (Function.update z (2 : Fin 8) t))
      (n5693 z) (z 2) :=
  update_mul_at z 2 n4965 n421 (n147 z) (n1907 z)
    (drv4965_2 z hz) (drv421_2 z hz)

theorem drv5026_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5026 (Function.update z (3 : Fin 8) t))
      (n5717 z) (z 3) :=
  update_mul_at z 3 n4965 n421 (n147 z) (n2134 z)
    (drv4965_3 z hz) (drv421_3 z hz)

theorem drv5026_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5026 (Function.update z (4 : Fin 8) t))
      (n5738 z) (z 4) :=
  update_mul_at z 4 n4965 n421 (n147 z) (n2275 z)
    (drv4965_4 z hz) (drv421_4 z hz)

theorem drv5026_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5026 (Function.update z (5 : Fin 8) t))
      (n5757 z) (z 5) :=
  update_mul_at z 5 n4965 n421 (n147 z) (n2312 z)
    (drv4965_5 z hz) (drv421_5 z hz)

theorem drv5026_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5026 (Function.update z (6 : Fin 8) t))
      (n5772 z) (z 6) :=
  update_mul_at z 6 n4965 n421 (n147 z) (n2317 z)
    (drv4965_6 z hz) (drv421_6 z hz)

theorem drv5026_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5026 (Function.update z (7 : Fin 8) t))
      (n5787 z) (z 7) :=
  update_mul_at z 7 n4965 n421 (n147 z) (n2322 z)
    (drv4965_7 z hz) (drv421_7 z hz)

theorem drv5027_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5027 (Function.update z (0 : Fin 8) t))
      (n5646 z) (z 0) :=
  (drv5025_0 z hz).add (drv5026_0 z hz)

theorem drv5027_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5027 (Function.update z (1 : Fin 8) t))
      (n5670 z) (z 1) :=
  (drv5025_1 z hz).add (drv5026_1 z hz)

theorem drv5027_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5027 (Function.update z (2 : Fin 8) t))
      (n5694 z) (z 2) :=
  (drv5025_2 z hz).add (drv5026_2 z hz)

theorem drv5027_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5027 (Function.update z (3 : Fin 8) t))
      (n5718 z) (z 3) :=
  (drv5025_3 z hz).add (drv5026_3 z hz)

theorem drv5027_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5027 (Function.update z (4 : Fin 8) t))
      (n5739 z) (z 4) :=
  (drv5025_4 z hz).add (drv5026_4 z hz)

theorem drv5027_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5027 (Function.update z (5 : Fin 8) t))
      (n5758 z) (z 5) :=
  (drv5025_5 z hz).add (drv5026_5 z hz)

theorem drv5027_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5027 (Function.update z (6 : Fin 8) t))
      (n5773 z) (z 6) :=
  (drv5025_6 z hz).add (drv5026_6 z hz)

theorem drv5027_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5027 (Function.update z (7 : Fin 8) t))
      (n5788 z) (z 7) :=
  (drv5025_7 z hz).add (drv5026_7 z hz)

theorem drv5028_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5028 (Function.update z (0 : Fin 8) t))
      (n5648 z) (z 0) :=
  update_mul_at z 0 n4989 n575 (n147 z) (n2535 z)
    (drv4989_0 z hz) (drv575_0 z hz)

theorem drv5028_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5028 (Function.update z (1 : Fin 8) t))
      (n5672 z) (z 1) :=
  update_mul_at z 1 n4989 n575 (n147 z) (n2756 z)
    (drv4989_1 z hz) (drv575_1 z hz)

theorem drv5028_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5028 (Function.update z (2 : Fin 8) t))
      (n5696 z) (z 2) :=
  update_mul_at z 2 n4989 n575 (n147 z) (n2921 z)
    (drv4989_2 z hz) (drv575_2 z hz)

theorem drv5028_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5028 (Function.update z (3 : Fin 8) t))
      (n5720 z) (z 3) :=
  update_mul_at z 3 n4989 n575 (n147 z) (n3022 z)
    (drv4989_3 z hz) (drv575_3 z hz)

theorem drv5028_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5028 (Function.update z (4 : Fin 8) t))
      (n5741 z) (z 4) :=
  update_mul_at z 4 n4989 n575 (n147 z) (n3081 z)
    (drv4989_4 z hz) (drv575_4 z hz)

theorem drv5028_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5028 (Function.update z (5 : Fin 8) t))
      (n5760 z) (z 5) :=
  update_mul_at z 5 n4989 n575 (n147 z) (n3111 z)
    (drv4989_5 z hz) (drv575_5 z hz)

theorem drv5028_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5028 (Function.update z (6 : Fin 8) t))
      (n5775 z) (z 6) :=
  update_mul_at z 6 n4989 n575 (n147 z) (n3116 z)
    (drv4989_6 z hz) (drv575_6 z hz)

theorem drv5028_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5028 (Function.update z (7 : Fin 8) t))
      (n5790 z) (z 7) :=
  update_mul_at z 7 n4989 n575 (n147 z) (n3121 z)
    (drv4989_7 z hz) (drv575_7 z hz)

theorem drv5029_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5029 (Function.update z (0 : Fin 8) t))
      (n5649 z) (z 0) :=
  (drv5027_0 z hz).add (drv5028_0 z hz)

theorem drv5029_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5029 (Function.update z (1 : Fin 8) t))
      (n5673 z) (z 1) :=
  (drv5027_1 z hz).add (drv5028_1 z hz)

theorem drv5029_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5029 (Function.update z (2 : Fin 8) t))
      (n5697 z) (z 2) :=
  (drv5027_2 z hz).add (drv5028_2 z hz)

theorem drv5029_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5029 (Function.update z (3 : Fin 8) t))
      (n5721 z) (z 3) :=
  (drv5027_3 z hz).add (drv5028_3 z hz)

theorem drv5029_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5029 (Function.update z (4 : Fin 8) t))
      (n5742 z) (z 4) :=
  (drv5027_4 z hz).add (drv5028_4 z hz)

theorem drv5029_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5029 (Function.update z (5 : Fin 8) t))
      (n5761 z) (z 5) :=
  (drv5027_5 z hz).add (drv5028_5 z hz)

theorem drv5029_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5029 (Function.update z (6 : Fin 8) t))
      (n5776 z) (z 6) :=
  (drv5027_6 z hz).add (drv5028_6 z hz)

theorem drv5029_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5029 (Function.update z (7 : Fin 8) t))
      (n5791 z) (z 7) :=
  (drv5027_7 z hz).add (drv5028_7 z hz)

theorem drv5030_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5030 (Function.update z (0 : Fin 8) t))
      (n5651 z) (z 0) :=
  update_mul_at z 0 n5011 n711 (n147 z) (n3314 z)
    (drv5011_0 z hz) (drv711_0 z hz)

theorem drv5030_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5030 (Function.update z (1 : Fin 8) t))
      (n5675 z) (z 1) :=
  update_mul_at z 1 n5011 n711 (n147 z) (n3465 z)
    (drv5011_1 z hz) (drv711_1 z hz)

theorem drv5030_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5030 (Function.update z (2 : Fin 8) t))
      (n5699 z) (z 2) :=
  update_mul_at z 2 n5011 n711 (n147 z) (n3668 z)
    (drv5011_2 z hz) (drv711_2 z hz)

theorem drv5030_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5030 (Function.update z (3 : Fin 8) t))
      (n5723 z) (z 3) :=
  update_mul_at z 3 n5011 n711 (n147 z) (n3774 z)
    (drv5011_3 z hz) (drv711_3 z hz)

theorem drv5030_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5030 (Function.update z (4 : Fin 8) t))
      (n5744 z) (z 4) :=
  update_mul_at z 4 n5011 n711 (n147 z) (n3833 z)
    (drv5011_4 z hz) (drv711_4 z hz)

theorem drv5030_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5030 (Function.update z (5 : Fin 8) t))
      (n5763 z) (z 5) :=
  update_mul_at z 5 n5011 n711 (n147 z) (n3863 z)
    (drv5011_5 z hz) (drv711_5 z hz)

theorem drv5030_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5030 (Function.update z (6 : Fin 8) t))
      (n5778 z) (z 6) :=
  update_mul_at z 6 n5011 n711 (n147 z) (n3868 z)
    (drv5011_6 z hz) (drv711_6 z hz)

theorem drv5030_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5030 (Function.update z (7 : Fin 8) t))
      (n5793 z) (z 7) :=
  update_mul_at z 7 n5011 n711 (n147 z) (n3873 z)
    (drv5011_7 z hz) (drv711_7 z hz)

theorem drv5031_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5031 (Function.update z (0 : Fin 8) t))
      (n5652 z) (z 0) :=
  (drv5029_0 z hz).add (drv5030_0 z hz)

theorem drv5031_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5031 (Function.update z (1 : Fin 8) t))
      (n5676 z) (z 1) :=
  (drv5029_1 z hz).add (drv5030_1 z hz)

theorem drv5031_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5031 (Function.update z (2 : Fin 8) t))
      (n5700 z) (z 2) :=
  (drv5029_2 z hz).add (drv5030_2 z hz)

theorem drv5031_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5031 (Function.update z (3 : Fin 8) t))
      (n5724 z) (z 3) :=
  (drv5029_3 z hz).add (drv5030_3 z hz)

theorem drv5031_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5031 (Function.update z (4 : Fin 8) t))
      (n5745 z) (z 4) :=
  (drv5029_4 z hz).add (drv5030_4 z hz)

theorem drv5031_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5031 (Function.update z (5 : Fin 8) t))
      (n5764 z) (z 5) :=
  (drv5029_5 z hz).add (drv5030_5 z hz)

theorem drv5031_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5031 (Function.update z (6 : Fin 8) t))
      (n5779 z) (z 6) :=
  (drv5029_6 z hz).add (drv5030_6 z hz)

theorem drv5031_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5031 (Function.update z (7 : Fin 8) t))
      (n5794 z) (z 7) :=
  (drv5029_7 z hz).add (drv5030_7 z hz)

theorem drv5032_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5032 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5032, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-8418620990683727 / 500000000000000) : ℚ) : ℝ)

theorem drv5032_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5032 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5032, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-8418620990683727 / 500000000000000) : ℚ) : ℝ)

theorem drv5032_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5032 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5032, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-8418620990683727 / 500000000000000) : ℚ) : ℝ)

theorem drv5032_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5032 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5032, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-8418620990683727 / 500000000000000) : ℚ) : ℝ)

theorem drv5032_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5032 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5032, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-8418620990683727 / 500000000000000) : ℚ) : ℝ)

theorem drv5032_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5032 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5032, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-8418620990683727 / 500000000000000) : ℚ) : ℝ)

theorem drv5032_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5032 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5032, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-8418620990683727 / 500000000000000) : ℚ) : ℝ)

theorem drv5032_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5032 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5032, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-8418620990683727 / 500000000000000) : ℚ) : ℝ)

theorem drv5033_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5033 (Function.update z (0 : Fin 8) t))
      (n5654 z) (z 0) :=
  update_mul_at z 0 n5032 n829 (n147 z) (n4040 z)
    (drv5032_0 z hz) (drv829_0 z hz)

theorem drv5033_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5033 (Function.update z (1 : Fin 8) t))
      (n5678 z) (z 1) :=
  update_mul_at z 1 n5032 n829 (n147 z) (n4130 z)
    (drv5032_1 z hz) (drv829_1 z hz)

theorem drv5033_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5033 (Function.update z (2 : Fin 8) t))
      (n5702 z) (z 2) :=
  update_mul_at z 2 n5032 n829 (n147 z) (n4222 z)
    (drv5032_2 z hz) (drv829_2 z hz)

theorem drv5033_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5033 (Function.update z (3 : Fin 8) t))
      (n5726 z) (z 3) :=
  update_mul_at z 3 n5032 n829 (n147 z) (n4396 z)
    (drv5032_3 z hz) (drv829_3 z hz)

theorem drv5033_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5033 (Function.update z (4 : Fin 8) t))
      (n5747 z) (z 4) :=
  update_mul_at z 4 n5032 n829 (n147 z) (n4485 z)
    (drv5032_4 z hz) (drv829_4 z hz)

theorem drv5033_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5033 (Function.update z (5 : Fin 8) t))
      (n5766 z) (z 5) :=
  update_mul_at z 5 n5032 n829 (n147 z) (n4518 z)
    (drv5032_5 z hz) (drv829_5 z hz)

theorem drv5033_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5033 (Function.update z (6 : Fin 8) t))
      (n5781 z) (z 6) :=
  update_mul_at z 6 n5032 n829 (n147 z) (n4523 z)
    (drv5032_6 z hz) (drv829_6 z hz)

theorem drv5033_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5033 (Function.update z (7 : Fin 8) t))
      (n5796 z) (z 7) :=
  update_mul_at z 7 n5032 n829 (n147 z) (n4528 z)
    (drv5032_7 z hz) (drv829_7 z hz)

theorem drv5034_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5034 (Function.update z (0 : Fin 8) t))
      (n5655 z) (z 0) :=
  (drv5031_0 z hz).add (drv5033_0 z hz)

theorem drv5034_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5034 (Function.update z (1 : Fin 8) t))
      (n5679 z) (z 1) :=
  (drv5031_1 z hz).add (drv5033_1 z hz)

theorem drv5034_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5034 (Function.update z (2 : Fin 8) t))
      (n5703 z) (z 2) :=
  (drv5031_2 z hz).add (drv5033_2 z hz)

theorem drv5034_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5034 (Function.update z (3 : Fin 8) t))
      (n5727 z) (z 3) :=
  (drv5031_3 z hz).add (drv5033_3 z hz)

theorem drv5034_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5034 (Function.update z (4 : Fin 8) t))
      (n5748 z) (z 4) :=
  (drv5031_4 z hz).add (drv5033_4 z hz)

theorem drv5034_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5034 (Function.update z (5 : Fin 8) t))
      (n5767 z) (z 5) :=
  (drv5031_5 z hz).add (drv5033_5 z hz)

theorem drv5034_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5034 (Function.update z (6 : Fin 8) t))
      (n5782 z) (z 6) :=
  (drv5031_6 z hz).add (drv5033_6 z hz)

theorem drv5034_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5034 (Function.update z (7 : Fin 8) t))
      (n5797 z) (z 7) :=
  (drv5031_7 z hz).add (drv5033_7 z hz)

theorem drv5035_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5035 (Function.update z (0 : Fin 8) t))
      (n5656 z) (z 0) :=
  (drv5034_0 z hz).add (drv4968_0 z hz)

theorem drv5035_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5035 (Function.update z (1 : Fin 8) t))
      (n5680 z) (z 1) :=
  (drv5034_1 z hz).add (drv4968_1 z hz)

theorem drv5035_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5035 (Function.update z (2 : Fin 8) t))
      (n5704 z) (z 2) :=
  (drv5034_2 z hz).add (drv4968_2 z hz)

theorem drv5035_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5035 (Function.update z (3 : Fin 8) t))
      (n5728 z) (z 3) :=
  (drv5034_3 z hz).add (drv4968_3 z hz)

theorem drv5035_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5035 (Function.update z (4 : Fin 8) t))
      (n5749 z) (z 4) :=
  (drv5034_4 z hz).add (drv4968_4 z hz)

theorem drv5035_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5035 (Function.update z (5 : Fin 8) t))
      (n5768 z) (z 5) :=
  (drv5034_5 z hz).add (drv4968_5 z hz)

theorem drv5035_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5035 (Function.update z (6 : Fin 8) t))
      (n5783 z) (z 6) :=
  (drv5034_6 z hz).add (drv4968_6 z hz)

theorem drv5035_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5035 (Function.update z (7 : Fin 8) t))
      (n5798 z) (z 7) :=
  (drv5034_7 z hz).add (drv4968_7 z hz)

theorem drv5036_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5036 (Function.update z (0 : Fin 8) t))
      (n5657 z) (z 0) :=
  (drv5035_0 z hz).neg

theorem drv5036_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5036 (Function.update z (1 : Fin 8) t))
      (n5681 z) (z 1) :=
  (drv5035_1 z hz).neg

theorem drv5036_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5036 (Function.update z (2 : Fin 8) t))
      (n5705 z) (z 2) :=
  (drv5035_2 z hz).neg

theorem drv5036_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5036 (Function.update z (3 : Fin 8) t))
      (n5729 z) (z 3) :=
  (drv5035_3 z hz).neg

theorem drv5036_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5036 (Function.update z (4 : Fin 8) t))
      (n5750 z) (z 4) :=
  (drv5035_4 z hz).neg

theorem drv5036_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5036 (Function.update z (5 : Fin 8) t))
      (n5769 z) (z 5) :=
  (drv5035_5 z hz).neg

theorem drv5036_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5036 (Function.update z (6 : Fin 8) t))
      (n5784 z) (z 6) :=
  (drv5035_6 z hz).neg

theorem drv5036_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5036 (Function.update z (7 : Fin 8) t))
      (n5799 z) (z 7) :=
  (drv5035_7 z hz).neg

theorem drv5037_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5037 (Function.update z (0 : Fin 8) t))
      (n5658 z) (z 0) :=
  (drv3_0 z hz).add (drv5036_0 z hz)

theorem drv5037_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5037 (Function.update z (1 : Fin 8) t))
      (n5682 z) (z 1) :=
  (drv3_1 z hz).add (drv5036_1 z hz)

theorem drv5037_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5037 (Function.update z (2 : Fin 8) t))
      (n5706 z) (z 2) :=
  (drv3_2 z hz).add (drv5036_2 z hz)

theorem drv5037_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5037 (Function.update z (3 : Fin 8) t))
      (n5730 z) (z 3) :=
  (drv3_3 z hz).add (drv5036_3 z hz)

theorem drv5037_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5037 (Function.update z (4 : Fin 8) t))
      (n5751 z) (z 4) :=
  (drv3_4 z hz).add (drv5036_4 z hz)

theorem drv5037_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5037 (Function.update z (5 : Fin 8) t))
      (n5770 z) (z 5) :=
  (drv3_5 z hz).add (drv5036_5 z hz)

theorem drv5037_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5037 (Function.update z (6 : Fin 8) t))
      (n5785 z) (z 6) :=
  (drv3_6 z hz).add (drv5036_6 z hz)

theorem drv5037_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5037 (Function.update z (7 : Fin 8) t))
      (n5800 z) (z 7) :=
  (drv3_7 z hz).add (drv5036_7 z hz)

theorem drv5038_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5038 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5038, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-563347655553189 / 10000000000000000) : ℚ) : ℝ)

theorem drv5038_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5038 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5038, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-563347655553189 / 10000000000000000) : ℚ) : ℝ)

theorem drv5038_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5038 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5038, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-563347655553189 / 10000000000000000) : ℚ) : ℝ)

theorem drv5038_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5038 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5038, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-563347655553189 / 10000000000000000) : ℚ) : ℝ)

theorem drv5038_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5038 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5038, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-563347655553189 / 10000000000000000) : ℚ) : ℝ)

theorem drv5038_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5038 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5038, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-563347655553189 / 10000000000000000) : ℚ) : ℝ)

theorem drv5038_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5038 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5038, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-563347655553189 / 10000000000000000) : ℚ) : ℝ)

theorem drv5038_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5038 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5038, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-563347655553189 / 10000000000000000) : ℚ) : ℝ)

theorem drv5039_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5039 (Function.update z (0 : Fin 8) t))
      (n5802 z) (z 0) :=
  update_mul_at z 0 n5038 n77 (n147 z) (n244 z)
    (drv5038_0 z hz) (drv77_0 z hz)

theorem drv5039_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5039 (Function.update z (1 : Fin 8) t))
      (n5826 z) (z 1) :=
  update_mul_at z 1 n5038 n77 (n147 z) (n489 z)
    (drv5038_1 z hz) (drv77_1 z hz)

theorem drv5039_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5039 (Function.update z (2 : Fin 8) t))
      (n5850 z) (z 2) :=
  update_mul_at z 2 n5038 n77 (n147 z) (n618 z)
    (drv5038_2 z hz) (drv77_2 z hz)

theorem drv5039_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5039 (Function.update z (3 : Fin 8) t))
      (n5874 z) (z 3) :=
  update_mul_at z 3 n5038 n77 (n147 z) (n716 z)
    (drv5038_3 z hz) (drv77_3 z hz)

theorem drv5039_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5039 (Function.update z (4 : Fin 8) t))
      (n5874 z) (z 4) :=
  update_mul_at z 4 n5038 n77 (n147 z) (n716 z)
    (drv5038_4 z hz) (drv77_4 z hz)

theorem drv5039_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5039 (Function.update z (5 : Fin 8) t))
      (n5874 z) (z 5) :=
  update_mul_at z 5 n5038 n77 (n147 z) (n716 z)
    (drv5038_5 z hz) (drv77_5 z hz)

theorem drv5039_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5039 (Function.update z (6 : Fin 8) t))
      (n5874 z) (z 6) :=
  update_mul_at z 6 n5038 n77 (n147 z) (n716 z)
    (drv5038_6 z hz) (drv77_6 z hz)

theorem drv5039_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5039 (Function.update z (7 : Fin 8) t))
      (n5874 z) (z 7) :=
  update_mul_at z 7 n5038 n77 (n147 z) (n716 z)
    (drv5038_7 z hz) (drv77_7 z hz)

theorem drv5040_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5040 (Function.update z (0 : Fin 8) t))
      (n5803 z) (z 0) :=
  (drv147_0 z hz).add (drv5039_0 z hz)

theorem drv5040_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5040 (Function.update z (1 : Fin 8) t))
      (n5827 z) (z 1) :=
  (drv147_1 z hz).add (drv5039_1 z hz)

theorem drv5040_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5040 (Function.update z (2 : Fin 8) t))
      (n5851 z) (z 2) :=
  (drv147_2 z hz).add (drv5039_2 z hz)

theorem drv5040_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5040 (Function.update z (3 : Fin 8) t))
      (n5875 z) (z 3) :=
  (drv147_3 z hz).add (drv5039_3 z hz)

theorem drv5040_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5040 (Function.update z (4 : Fin 8) t))
      (n5875 z) (z 4) :=
  (drv147_4 z hz).add (drv5039_4 z hz)

theorem drv5040_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5040 (Function.update z (5 : Fin 8) t))
      (n5875 z) (z 5) :=
  (drv147_5 z hz).add (drv5039_5 z hz)

theorem drv5040_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5040 (Function.update z (6 : Fin 8) t))
      (n5875 z) (z 6) :=
  (drv147_6 z hz).add (drv5039_6 z hz)

theorem drv5040_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5040 (Function.update z (7 : Fin 8) t))
      (n5875 z) (z 7) :=
  (drv147_7 z hz).add (drv5039_7 z hz)

theorem drv5041_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5041 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5041, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-2818157576406097 / 10000000000000000) : ℚ) : ℝ)

theorem drv5041_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5041 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5041, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-2818157576406097 / 10000000000000000) : ℚ) : ℝ)

theorem drv5041_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5041 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5041, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-2818157576406097 / 10000000000000000) : ℚ) : ℝ)

theorem drv5041_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5041 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5041, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-2818157576406097 / 10000000000000000) : ℚ) : ℝ)

theorem drv5041_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5041 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5041, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-2818157576406097 / 10000000000000000) : ℚ) : ℝ)

theorem drv5041_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5041 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5041, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-2818157576406097 / 10000000000000000) : ℚ) : ℝ)

theorem drv5041_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5041 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5041, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-2818157576406097 / 10000000000000000) : ℚ) : ℝ)

theorem drv5041_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5041 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5041, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-2818157576406097 / 10000000000000000) : ℚ) : ℝ)

theorem drv5042_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5042 (Function.update z (0 : Fin 8) t))
      (n5805 z) (z 0) :=
  update_mul_at z 0 n5041 n95 (n147 z) (n304 z)
    (drv5041_0 z hz) (drv95_0 z hz)

theorem drv5042_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5042 (Function.update z (1 : Fin 8) t))
      (n5829 z) (z 1) :=
  update_mul_at z 1 n5041 n95 (n147 z) (n511 z)
    (drv5041_1 z hz) (drv95_1 z hz)

theorem drv5042_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5042 (Function.update z (2 : Fin 8) t))
      (n5853 z) (z 2) :=
  update_mul_at z 2 n5041 n95 (n147 z) (n647 z)
    (drv5041_2 z hz) (drv95_2 z hz)

theorem drv5042_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5042 (Function.update z (3 : Fin 8) t))
      (n5877 z) (z 3) :=
  update_mul_at z 3 n5041 n95 (n147 z) (n753 z)
    (drv5041_3 z hz) (drv95_3 z hz)

theorem drv5042_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5042 (Function.update z (4 : Fin 8) t))
      (n5898 z) (z 4) :=
  update_mul_at z 4 n5041 n95 (n147 z) (n839 z)
    (drv5041_4 z hz) (drv95_4 z hz)

theorem drv5042_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5042 (Function.update z (5 : Fin 8) t))
      (n5829 z) (z 5) :=
  update_mul_at z 5 n5041 n95 (n147 z) (n511 z)
    (drv5041_5 z hz) (drv95_5 z hz)

theorem drv5042_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5042 (Function.update z (6 : Fin 8) t))
      (n5829 z) (z 6) :=
  update_mul_at z 6 n5041 n95 (n147 z) (n511 z)
    (drv5041_6 z hz) (drv95_6 z hz)

theorem drv5042_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5042 (Function.update z (7 : Fin 8) t))
      (n5829 z) (z 7) :=
  update_mul_at z 7 n5041 n95 (n147 z) (n511 z)
    (drv5041_7 z hz) (drv95_7 z hz)

theorem drv5043_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5043 (Function.update z (0 : Fin 8) t))
      (n5806 z) (z 0) :=
  (drv5040_0 z hz).add (drv5042_0 z hz)

theorem drv5043_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5043 (Function.update z (1 : Fin 8) t))
      (n5830 z) (z 1) :=
  (drv5040_1 z hz).add (drv5042_1 z hz)

theorem drv5043_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5043 (Function.update z (2 : Fin 8) t))
      (n5854 z) (z 2) :=
  (drv5040_2 z hz).add (drv5042_2 z hz)

theorem drv5043_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5043 (Function.update z (3 : Fin 8) t))
      (n5878 z) (z 3) :=
  (drv5040_3 z hz).add (drv5042_3 z hz)

theorem drv5043_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5043 (Function.update z (4 : Fin 8) t))
      (n5899 z) (z 4) :=
  (drv5040_4 z hz).add (drv5042_4 z hz)

theorem drv5043_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5043 (Function.update z (5 : Fin 8) t))
      (n5918 z) (z 5) :=
  (drv5040_5 z hz).add (drv5042_5 z hz)

theorem drv5043_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5043 (Function.update z (6 : Fin 8) t))
      (n5918 z) (z 6) :=
  (drv5040_6 z hz).add (drv5042_6 z hz)

theorem drv5043_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5043 (Function.update z (7 : Fin 8) t))
      (n5918 z) (z 7) :=
  (drv5040_7 z hz).add (drv5042_7 z hz)

theorem drv5044_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5044 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5044, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-2485809122244497 / 10000000000000000) : ℚ) : ℝ)

theorem drv5044_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5044 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5044, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-2485809122244497 / 10000000000000000) : ℚ) : ℝ)

theorem drv5044_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5044 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5044, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-2485809122244497 / 10000000000000000) : ℚ) : ℝ)

theorem drv5044_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5044 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5044, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-2485809122244497 / 10000000000000000) : ℚ) : ℝ)

theorem drv5044_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5044 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5044, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-2485809122244497 / 10000000000000000) : ℚ) : ℝ)

theorem drv5044_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5044 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5044, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-2485809122244497 / 10000000000000000) : ℚ) : ℝ)

theorem drv5044_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5044 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5044, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-2485809122244497 / 10000000000000000) : ℚ) : ℝ)

theorem drv5044_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5044 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5044, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-2485809122244497 / 10000000000000000) : ℚ) : ℝ)

theorem drv5045_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5045 (Function.update z (0 : Fin 8) t))
      (n5808 z) (z 0) :=
  update_mul_at z 0 n5044 n146 (n147 z) (n418 z)
    (drv5044_0 z hz) (drv146_0 z hz)

theorem drv5045_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5045 (Function.update z (1 : Fin 8) t))
      (n5832 z) (z 1) :=
  update_mul_at z 1 n5044 n146 (n147 z) (n572 z)
    (drv5044_1 z hz) (drv146_1 z hz)

theorem drv5045_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5045 (Function.update z (2 : Fin 8) t))
      (n5856 z) (z 2) :=
  update_mul_at z 2 n5044 n146 (n147 z) (n708 z)
    (drv5044_2 z hz) (drv146_2 z hz)

theorem drv5045_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5045 (Function.update z (3 : Fin 8) t))
      (n5880 z) (z 3) :=
  update_mul_at z 3 n5044 n146 (n147 z) (n826 z)
    (drv5044_3 z hz) (drv146_3 z hz)

theorem drv5045_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5045 (Function.update z (4 : Fin 8) t))
      (n5901 z) (z 4) :=
  update_mul_at z 4 n5044 n146 (n147 z) (n900 z)
    (drv5044_4 z hz) (drv146_4 z hz)

theorem drv5045_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5045 (Function.update z (5 : Fin 8) t))
      (n5920 z) (z 5) :=
  update_mul_at z 5 n5044 n146 (n147 z) (n917 z)
    (drv5044_5 z hz) (drv146_5 z hz)

theorem drv5045_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5045 (Function.update z (6 : Fin 8) t))
      (n5920 z) (z 6) :=
  update_mul_at z 6 n5044 n146 (n147 z) (n917 z)
    (drv5044_6 z hz) (drv146_6 z hz)

theorem drv5045_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5045 (Function.update z (7 : Fin 8) t))
      (n5920 z) (z 7) :=
  update_mul_at z 7 n5044 n146 (n147 z) (n917 z)
    (drv5044_7 z hz) (drv146_7 z hz)

theorem drv5046_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5046 (Function.update z (0 : Fin 8) t))
      (n5809 z) (z 0) :=
  (drv5043_0 z hz).add (drv5045_0 z hz)

theorem drv5046_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5046 (Function.update z (1 : Fin 8) t))
      (n5833 z) (z 1) :=
  (drv5043_1 z hz).add (drv5045_1 z hz)

theorem drv5046_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5046 (Function.update z (2 : Fin 8) t))
      (n5857 z) (z 2) :=
  (drv5043_2 z hz).add (drv5045_2 z hz)

theorem drv5046_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5046 (Function.update z (3 : Fin 8) t))
      (n5881 z) (z 3) :=
  (drv5043_3 z hz).add (drv5045_3 z hz)

theorem drv5046_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5046 (Function.update z (4 : Fin 8) t))
      (n5902 z) (z 4) :=
  (drv5043_4 z hz).add (drv5045_4 z hz)

theorem drv5046_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5046 (Function.update z (5 : Fin 8) t))
      (n5921 z) (z 5) :=
  (drv5043_5 z hz).add (drv5045_5 z hz)

theorem drv5046_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5046 (Function.update z (6 : Fin 8) t))
      (n5921 z) (z 6) :=
  (drv5043_6 z hz).add (drv5045_6 z hz)

theorem drv5046_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5046 (Function.update z (7 : Fin 8) t))
      (n5921 z) (z 7) :=
  (drv5043_7 z hz).add (drv5045_7 z hz)

theorem drv5047_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5047 (Function.update z (0 : Fin 8) t))
      (n5811 z) (z 0) :=
  update_mul_at z 0 n147 n421 (n147 z) (n1369 z)
    (drv147_0 z hz) (drv421_0 z hz)

theorem drv5047_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5047 (Function.update z (1 : Fin 8) t))
      (n5835 z) (z 1) :=
  update_mul_at z 1 n147 n421 (n147 z) (n1650 z)
    (drv147_1 z hz) (drv421_1 z hz)

theorem drv5047_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5047 (Function.update z (2 : Fin 8) t))
      (n5859 z) (z 2) :=
  update_mul_at z 2 n147 n421 (n147 z) (n1907 z)
    (drv147_2 z hz) (drv421_2 z hz)

theorem drv5047_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5047 (Function.update z (3 : Fin 8) t))
      (n5883 z) (z 3) :=
  update_mul_at z 3 n147 n421 (n147 z) (n2134 z)
    (drv147_3 z hz) (drv421_3 z hz)

theorem drv5047_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5047 (Function.update z (4 : Fin 8) t))
      (n5904 z) (z 4) :=
  update_mul_at z 4 n147 n421 (n147 z) (n2275 z)
    (drv147_4 z hz) (drv421_4 z hz)

theorem drv5047_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5047 (Function.update z (5 : Fin 8) t))
      (n5923 z) (z 5) :=
  update_mul_at z 5 n147 n421 (n147 z) (n2312 z)
    (drv147_5 z hz) (drv421_5 z hz)

theorem drv5047_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5047 (Function.update z (6 : Fin 8) t))
      (n5938 z) (z 6) :=
  update_mul_at z 6 n147 n421 (n147 z) (n2317 z)
    (drv147_6 z hz) (drv421_6 z hz)

theorem drv5047_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5047 (Function.update z (7 : Fin 8) t))
      (n5953 z) (z 7) :=
  update_mul_at z 7 n147 n421 (n147 z) (n2322 z)
    (drv147_7 z hz) (drv421_7 z hz)

theorem drv5048_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5048 (Function.update z (0 : Fin 8) t))
      (n5812 z) (z 0) :=
  (drv5046_0 z hz).add (drv5047_0 z hz)

theorem drv5048_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5048 (Function.update z (1 : Fin 8) t))
      (n5836 z) (z 1) :=
  (drv5046_1 z hz).add (drv5047_1 z hz)

theorem drv5048_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5048 (Function.update z (2 : Fin 8) t))
      (n5860 z) (z 2) :=
  (drv5046_2 z hz).add (drv5047_2 z hz)

theorem drv5048_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5048 (Function.update z (3 : Fin 8) t))
      (n5884 z) (z 3) :=
  (drv5046_3 z hz).add (drv5047_3 z hz)

theorem drv5048_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5048 (Function.update z (4 : Fin 8) t))
      (n5905 z) (z 4) :=
  (drv5046_4 z hz).add (drv5047_4 z hz)

theorem drv5048_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5048 (Function.update z (5 : Fin 8) t))
      (n5924 z) (z 5) :=
  (drv5046_5 z hz).add (drv5047_5 z hz)

theorem drv5048_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5048 (Function.update z (6 : Fin 8) t))
      (n5939 z) (z 6) :=
  (drv5046_6 z hz).add (drv5047_6 z hz)

theorem drv5048_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5048 (Function.update z (7 : Fin 8) t))
      (n5954 z) (z 7) :=
  (drv5046_7 z hz).add (drv5047_7 z hz)

theorem drv5049_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5049 (Function.update z (0 : Fin 8) t))
      (n5814 z) (z 0) :=
  update_mul_at z 0 n147 n575 (n147 z) (n2535 z)
    (drv147_0 z hz) (drv575_0 z hz)

theorem drv5049_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5049 (Function.update z (1 : Fin 8) t))
      (n5838 z) (z 1) :=
  update_mul_at z 1 n147 n575 (n147 z) (n2756 z)
    (drv147_1 z hz) (drv575_1 z hz)

theorem drv5049_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5049 (Function.update z (2 : Fin 8) t))
      (n5862 z) (z 2) :=
  update_mul_at z 2 n147 n575 (n147 z) (n2921 z)
    (drv147_2 z hz) (drv575_2 z hz)

theorem drv5049_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5049 (Function.update z (3 : Fin 8) t))
      (n5886 z) (z 3) :=
  update_mul_at z 3 n147 n575 (n147 z) (n3022 z)
    (drv147_3 z hz) (drv575_3 z hz)

theorem drv5049_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5049 (Function.update z (4 : Fin 8) t))
      (n5907 z) (z 4) :=
  update_mul_at z 4 n147 n575 (n147 z) (n3081 z)
    (drv147_4 z hz) (drv575_4 z hz)

theorem drv5049_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5049 (Function.update z (5 : Fin 8) t))
      (n5926 z) (z 5) :=
  update_mul_at z 5 n147 n575 (n147 z) (n3111 z)
    (drv147_5 z hz) (drv575_5 z hz)

theorem drv5049_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5049 (Function.update z (6 : Fin 8) t))
      (n5941 z) (z 6) :=
  update_mul_at z 6 n147 n575 (n147 z) (n3116 z)
    (drv147_6 z hz) (drv575_6 z hz)

theorem drv5049_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5049 (Function.update z (7 : Fin 8) t))
      (n5956 z) (z 7) :=
  update_mul_at z 7 n147 n575 (n147 z) (n3121 z)
    (drv147_7 z hz) (drv575_7 z hz)

theorem drv5050_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5050 (Function.update z (0 : Fin 8) t))
      (n5815 z) (z 0) :=
  (drv5048_0 z hz).add (drv5049_0 z hz)

theorem drv5050_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5050 (Function.update z (1 : Fin 8) t))
      (n5839 z) (z 1) :=
  (drv5048_1 z hz).add (drv5049_1 z hz)

theorem drv5050_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5050 (Function.update z (2 : Fin 8) t))
      (n5863 z) (z 2) :=
  (drv5048_2 z hz).add (drv5049_2 z hz)

theorem drv5050_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5050 (Function.update z (3 : Fin 8) t))
      (n5887 z) (z 3) :=
  (drv5048_3 z hz).add (drv5049_3 z hz)

theorem drv5050_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5050 (Function.update z (4 : Fin 8) t))
      (n5908 z) (z 4) :=
  (drv5048_4 z hz).add (drv5049_4 z hz)

theorem drv5050_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5050 (Function.update z (5 : Fin 8) t))
      (n5927 z) (z 5) :=
  (drv5048_5 z hz).add (drv5049_5 z hz)

theorem drv5050_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5050 (Function.update z (6 : Fin 8) t))
      (n5942 z) (z 6) :=
  (drv5048_6 z hz).add (drv5049_6 z hz)

theorem drv5050_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5050 (Function.update z (7 : Fin 8) t))
      (n5957 z) (z 7) :=
  (drv5048_7 z hz).add (drv5049_7 z hz)

theorem drv5051_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5051 (Function.update z (0 : Fin 8) t))
      (n5817 z) (z 0) :=
  update_mul_at z 0 n147 n711 (n147 z) (n3314 z)
    (drv147_0 z hz) (drv711_0 z hz)

theorem drv5051_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5051 (Function.update z (1 : Fin 8) t))
      (n5841 z) (z 1) :=
  update_mul_at z 1 n147 n711 (n147 z) (n3465 z)
    (drv147_1 z hz) (drv711_1 z hz)

theorem drv5051_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5051 (Function.update z (2 : Fin 8) t))
      (n5865 z) (z 2) :=
  update_mul_at z 2 n147 n711 (n147 z) (n3668 z)
    (drv147_2 z hz) (drv711_2 z hz)

theorem drv5051_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5051 (Function.update z (3 : Fin 8) t))
      (n5889 z) (z 3) :=
  update_mul_at z 3 n147 n711 (n147 z) (n3774 z)
    (drv147_3 z hz) (drv711_3 z hz)

theorem drv5051_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5051 (Function.update z (4 : Fin 8) t))
      (n5910 z) (z 4) :=
  update_mul_at z 4 n147 n711 (n147 z) (n3833 z)
    (drv147_4 z hz) (drv711_4 z hz)

theorem drv5051_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5051 (Function.update z (5 : Fin 8) t))
      (n5929 z) (z 5) :=
  update_mul_at z 5 n147 n711 (n147 z) (n3863 z)
    (drv147_5 z hz) (drv711_5 z hz)

theorem drv5051_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5051 (Function.update z (6 : Fin 8) t))
      (n5944 z) (z 6) :=
  update_mul_at z 6 n147 n711 (n147 z) (n3868 z)
    (drv147_6 z hz) (drv711_6 z hz)

theorem drv5051_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5051 (Function.update z (7 : Fin 8) t))
      (n5959 z) (z 7) :=
  update_mul_at z 7 n147 n711 (n147 z) (n3873 z)
    (drv147_7 z hz) (drv711_7 z hz)

theorem drv5052_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5052 (Function.update z (0 : Fin 8) t))
      (n5818 z) (z 0) :=
  (drv5050_0 z hz).add (drv5051_0 z hz)

theorem drv5052_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5052 (Function.update z (1 : Fin 8) t))
      (n5842 z) (z 1) :=
  (drv5050_1 z hz).add (drv5051_1 z hz)

theorem drv5052_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5052 (Function.update z (2 : Fin 8) t))
      (n5866 z) (z 2) :=
  (drv5050_2 z hz).add (drv5051_2 z hz)

theorem drv5052_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5052 (Function.update z (3 : Fin 8) t))
      (n5890 z) (z 3) :=
  (drv5050_3 z hz).add (drv5051_3 z hz)

theorem drv5052_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5052 (Function.update z (4 : Fin 8) t))
      (n5911 z) (z 4) :=
  (drv5050_4 z hz).add (drv5051_4 z hz)

theorem drv5052_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5052 (Function.update z (5 : Fin 8) t))
      (n5930 z) (z 5) :=
  (drv5050_5 z hz).add (drv5051_5 z hz)

theorem drv5052_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5052 (Function.update z (6 : Fin 8) t))
      (n5945 z) (z 6) :=
  (drv5050_6 z hz).add (drv5051_6 z hz)

theorem drv5052_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5052 (Function.update z (7 : Fin 8) t))
      (n5960 z) (z 7) :=
  (drv5050_7 z hz).add (drv5051_7 z hz)

theorem drv5053_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5053 (Function.update z (0 : Fin 8) t))
      (n5820 z) (z 0) :=
  update_mul_at z 0 n147 n829 (n147 z) (n4040 z)
    (drv147_0 z hz) (drv829_0 z hz)

theorem drv5053_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5053 (Function.update z (1 : Fin 8) t))
      (n5844 z) (z 1) :=
  update_mul_at z 1 n147 n829 (n147 z) (n4130 z)
    (drv147_1 z hz) (drv829_1 z hz)

theorem drv5053_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5053 (Function.update z (2 : Fin 8) t))
      (n5868 z) (z 2) :=
  update_mul_at z 2 n147 n829 (n147 z) (n4222 z)
    (drv147_2 z hz) (drv829_2 z hz)

theorem drv5053_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5053 (Function.update z (3 : Fin 8) t))
      (n5892 z) (z 3) :=
  update_mul_at z 3 n147 n829 (n147 z) (n4396 z)
    (drv147_3 z hz) (drv829_3 z hz)

theorem drv5053_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5053 (Function.update z (4 : Fin 8) t))
      (n5913 z) (z 4) :=
  update_mul_at z 4 n147 n829 (n147 z) (n4485 z)
    (drv147_4 z hz) (drv829_4 z hz)

theorem drv5053_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5053 (Function.update z (5 : Fin 8) t))
      (n5932 z) (z 5) :=
  update_mul_at z 5 n147 n829 (n147 z) (n4518 z)
    (drv147_5 z hz) (drv829_5 z hz)

theorem drv5053_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5053 (Function.update z (6 : Fin 8) t))
      (n5947 z) (z 6) :=
  update_mul_at z 6 n147 n829 (n147 z) (n4523 z)
    (drv147_6 z hz) (drv829_6 z hz)

theorem drv5053_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5053 (Function.update z (7 : Fin 8) t))
      (n5962 z) (z 7) :=
  update_mul_at z 7 n147 n829 (n147 z) (n4528 z)
    (drv147_7 z hz) (drv829_7 z hz)

theorem drv5054_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5054 (Function.update z (0 : Fin 8) t))
      (n5821 z) (z 0) :=
  (drv5052_0 z hz).add (drv5053_0 z hz)

theorem drv5054_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5054 (Function.update z (1 : Fin 8) t))
      (n5845 z) (z 1) :=
  (drv5052_1 z hz).add (drv5053_1 z hz)

theorem drv5054_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5054 (Function.update z (2 : Fin 8) t))
      (n5869 z) (z 2) :=
  (drv5052_2 z hz).add (drv5053_2 z hz)

theorem drv5054_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5054 (Function.update z (3 : Fin 8) t))
      (n5893 z) (z 3) :=
  (drv5052_3 z hz).add (drv5053_3 z hz)

theorem drv5054_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5054 (Function.update z (4 : Fin 8) t))
      (n5914 z) (z 4) :=
  (drv5052_4 z hz).add (drv5053_4 z hz)

theorem drv5054_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5054 (Function.update z (5 : Fin 8) t))
      (n5933 z) (z 5) :=
  (drv5052_5 z hz).add (drv5053_5 z hz)

theorem drv5054_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5054 (Function.update z (6 : Fin 8) t))
      (n5948 z) (z 6) :=
  (drv5052_6 z hz).add (drv5053_6 z hz)

theorem drv5054_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5054 (Function.update z (7 : Fin 8) t))
      (n5963 z) (z 7) :=
  (drv5052_7 z hz).add (drv5053_7 z hz)

theorem drv5055_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5055 (Function.update z (0 : Fin 8) t))
      (n5822 z) (z 0) :=
  (drv5054_0 z hz).add (drv4968_0 z hz)

theorem drv5055_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5055 (Function.update z (1 : Fin 8) t))
      (n5846 z) (z 1) :=
  (drv5054_1 z hz).add (drv4968_1 z hz)

theorem drv5055_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5055 (Function.update z (2 : Fin 8) t))
      (n5870 z) (z 2) :=
  (drv5054_2 z hz).add (drv4968_2 z hz)

theorem drv5055_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5055 (Function.update z (3 : Fin 8) t))
      (n5894 z) (z 3) :=
  (drv5054_3 z hz).add (drv4968_3 z hz)

theorem drv5055_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5055 (Function.update z (4 : Fin 8) t))
      (n5915 z) (z 4) :=
  (drv5054_4 z hz).add (drv4968_4 z hz)

theorem drv5055_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5055 (Function.update z (5 : Fin 8) t))
      (n5934 z) (z 5) :=
  (drv5054_5 z hz).add (drv4968_5 z hz)

theorem drv5055_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5055 (Function.update z (6 : Fin 8) t))
      (n5949 z) (z 6) :=
  (drv5054_6 z hz).add (drv4968_6 z hz)

theorem drv5055_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5055 (Function.update z (7 : Fin 8) t))
      (n5964 z) (z 7) :=
  (drv5054_7 z hz).add (drv4968_7 z hz)

theorem drv5056_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5056 (Function.update z (0 : Fin 8) t))
      (n5823 z) (z 0) :=
  (drv5055_0 z hz).neg

theorem drv5056_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5056 (Function.update z (1 : Fin 8) t))
      (n5847 z) (z 1) :=
  (drv5055_1 z hz).neg

theorem drv5056_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5056 (Function.update z (2 : Fin 8) t))
      (n5871 z) (z 2) :=
  (drv5055_2 z hz).neg

theorem drv5056_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5056 (Function.update z (3 : Fin 8) t))
      (n5895 z) (z 3) :=
  (drv5055_3 z hz).neg

theorem drv5056_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5056 (Function.update z (4 : Fin 8) t))
      (n5916 z) (z 4) :=
  (drv5055_4 z hz).neg

theorem drv5056_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5056 (Function.update z (5 : Fin 8) t))
      (n5935 z) (z 5) :=
  (drv5055_5 z hz).neg

theorem drv5056_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5056 (Function.update z (6 : Fin 8) t))
      (n5950 z) (z 6) :=
  (drv5055_6 z hz).neg

theorem drv5056_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5056 (Function.update z (7 : Fin 8) t))
      (n5965 z) (z 7) :=
  (drv5055_7 z hz).neg

theorem drv5057_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5057 (Function.update z (0 : Fin 8) t))
      (n5824 z) (z 0) :=
  (drv4_0 z hz).add (drv5056_0 z hz)

theorem drv5057_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5057 (Function.update z (1 : Fin 8) t))
      (n5848 z) (z 1) :=
  (drv4_1 z hz).add (drv5056_1 z hz)

theorem drv5057_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5057 (Function.update z (2 : Fin 8) t))
      (n5872 z) (z 2) :=
  (drv4_2 z hz).add (drv5056_2 z hz)

theorem drv5057_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5057 (Function.update z (3 : Fin 8) t))
      (n5896 z) (z 3) :=
  (drv4_3 z hz).add (drv5056_3 z hz)

theorem drv5057_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5057 (Function.update z (4 : Fin 8) t))
      (n5917 z) (z 4) :=
  (drv4_4 z hz).add (drv5056_4 z hz)

theorem drv5057_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5057 (Function.update z (5 : Fin 8) t))
      (n5936 z) (z 5) :=
  (drv4_5 z hz).add (drv5056_5 z hz)

theorem drv5057_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5057 (Function.update z (6 : Fin 8) t))
      (n5951 z) (z 6) :=
  (drv4_6 z hz).add (drv5056_6 z hz)

theorem drv5057_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5057 (Function.update z (7 : Fin 8) t))
      (n5966 z) (z 7) :=
  (drv4_7 z hz).add (drv5056_7 z hz)

theorem drv5058_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5058 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5058, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((47599037402361 / 312500000000000) : ℚ) : ℝ)

theorem drv5058_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5058 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5058, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((47599037402361 / 312500000000000) : ℚ) : ℝ)

theorem drv5058_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5058 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5058, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((47599037402361 / 312500000000000) : ℚ) : ℝ)

theorem drv5058_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5058 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5058, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((47599037402361 / 312500000000000) : ℚ) : ℝ)

theorem drv5058_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5058 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5058, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((47599037402361 / 312500000000000) : ℚ) : ℝ)

theorem drv5058_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5058 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5058, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((47599037402361 / 312500000000000) : ℚ) : ℝ)

theorem drv5058_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5058 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5058, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((47599037402361 / 312500000000000) : ℚ) : ℝ)

theorem drv5058_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5058 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5058, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((47599037402361 / 312500000000000) : ℚ) : ℝ)

theorem drv5059_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5059 (Function.update z (0 : Fin 8) t))
      (n5968 z) (z 0) :=
  update_mul_at z 0 n5058 n77 (n147 z) (n244 z)
    (drv5058_0 z hz) (drv77_0 z hz)

theorem drv5059_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5059 (Function.update z (1 : Fin 8) t))
      (n5994 z) (z 1) :=
  update_mul_at z 1 n5058 n77 (n147 z) (n489 z)
    (drv5058_1 z hz) (drv77_1 z hz)

theorem drv5059_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5059 (Function.update z (2 : Fin 8) t))
      (n6020 z) (z 2) :=
  update_mul_at z 2 n5058 n77 (n147 z) (n618 z)
    (drv5058_2 z hz) (drv77_2 z hz)

theorem drv5059_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5059 (Function.update z (3 : Fin 8) t))
      (n6046 z) (z 3) :=
  update_mul_at z 3 n5058 n77 (n147 z) (n716 z)
    (drv5058_3 z hz) (drv77_3 z hz)

theorem drv5059_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5059 (Function.update z (4 : Fin 8) t))
      (n6046 z) (z 4) :=
  update_mul_at z 4 n5058 n77 (n147 z) (n716 z)
    (drv5058_4 z hz) (drv77_4 z hz)

theorem drv5059_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5059 (Function.update z (5 : Fin 8) t))
      (n6046 z) (z 5) :=
  update_mul_at z 5 n5058 n77 (n147 z) (n716 z)
    (drv5058_5 z hz) (drv77_5 z hz)

theorem drv5059_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5059 (Function.update z (6 : Fin 8) t))
      (n6046 z) (z 6) :=
  update_mul_at z 6 n5058 n77 (n147 z) (n716 z)
    (drv5058_6 z hz) (drv77_6 z hz)

theorem drv5059_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5059 (Function.update z (7 : Fin 8) t))
      (n6046 z) (z 7) :=
  update_mul_at z 7 n5058 n77 (n147 z) (n716 z)
    (drv5058_7 z hz) (drv77_7 z hz)

theorem drv5060_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5060 (Function.update z (0 : Fin 8) t))
      (n5969 z) (z 0) :=
  (drv147_0 z hz).add (drv5059_0 z hz)

theorem drv5060_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5060 (Function.update z (1 : Fin 8) t))
      (n5995 z) (z 1) :=
  (drv147_1 z hz).add (drv5059_1 z hz)

theorem drv5060_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5060 (Function.update z (2 : Fin 8) t))
      (n6021 z) (z 2) :=
  (drv147_2 z hz).add (drv5059_2 z hz)

theorem drv5060_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5060 (Function.update z (3 : Fin 8) t))
      (n6047 z) (z 3) :=
  (drv147_3 z hz).add (drv5059_3 z hz)

theorem drv5060_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5060 (Function.update z (4 : Fin 8) t))
      (n6047 z) (z 4) :=
  (drv147_4 z hz).add (drv5059_4 z hz)

theorem drv5060_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5060 (Function.update z (5 : Fin 8) t))
      (n6047 z) (z 5) :=
  (drv147_5 z hz).add (drv5059_5 z hz)

theorem drv5060_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5060 (Function.update z (6 : Fin 8) t))
      (n6047 z) (z 6) :=
  (drv147_6 z hz).add (drv5059_6 z hz)

theorem drv5060_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5060 (Function.update z (7 : Fin 8) t))
      (n6047 z) (z 7) :=
  (drv147_7 z hz).add (drv5059_7 z hz)

theorem drv5061_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5061 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5061, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-2632083732693643 / 10000000000000000) : ℚ) : ℝ)

theorem drv5061_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5061 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5061, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-2632083732693643 / 10000000000000000) : ℚ) : ℝ)

theorem drv5061_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5061 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5061, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-2632083732693643 / 10000000000000000) : ℚ) : ℝ)

theorem drv5061_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5061 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5061, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-2632083732693643 / 10000000000000000) : ℚ) : ℝ)

theorem drv5061_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5061 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5061, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-2632083732693643 / 10000000000000000) : ℚ) : ℝ)

theorem drv5061_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5061 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5061, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-2632083732693643 / 10000000000000000) : ℚ) : ℝ)

theorem drv5061_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5061 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5061, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-2632083732693643 / 10000000000000000) : ℚ) : ℝ)

theorem drv5061_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5061 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5061, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-2632083732693643 / 10000000000000000) : ℚ) : ℝ)

theorem drv5062_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5062 (Function.update z (0 : Fin 8) t))
      (n5971 z) (z 0) :=
  update_mul_at z 0 n5061 n95 (n147 z) (n304 z)
    (drv5061_0 z hz) (drv95_0 z hz)

theorem drv5062_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5062 (Function.update z (1 : Fin 8) t))
      (n5997 z) (z 1) :=
  update_mul_at z 1 n5061 n95 (n147 z) (n511 z)
    (drv5061_1 z hz) (drv95_1 z hz)

theorem drv5062_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5062 (Function.update z (2 : Fin 8) t))
      (n6023 z) (z 2) :=
  update_mul_at z 2 n5061 n95 (n147 z) (n647 z)
    (drv5061_2 z hz) (drv95_2 z hz)

theorem drv5062_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5062 (Function.update z (3 : Fin 8) t))
      (n6049 z) (z 3) :=
  update_mul_at z 3 n5061 n95 (n147 z) (n753 z)
    (drv5061_3 z hz) (drv95_3 z hz)

theorem drv5062_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5062 (Function.update z (4 : Fin 8) t))
      (n6072 z) (z 4) :=
  update_mul_at z 4 n5061 n95 (n147 z) (n839 z)
    (drv5061_4 z hz) (drv95_4 z hz)

theorem drv5062_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5062 (Function.update z (5 : Fin 8) t))
      (n5997 z) (z 5) :=
  update_mul_at z 5 n5061 n95 (n147 z) (n511 z)
    (drv5061_5 z hz) (drv95_5 z hz)

theorem drv5062_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5062 (Function.update z (6 : Fin 8) t))
      (n5997 z) (z 6) :=
  update_mul_at z 6 n5061 n95 (n147 z) (n511 z)
    (drv5061_6 z hz) (drv95_6 z hz)

theorem drv5062_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5062 (Function.update z (7 : Fin 8) t))
      (n5997 z) (z 7) :=
  update_mul_at z 7 n5061 n95 (n147 z) (n511 z)
    (drv5061_7 z hz) (drv95_7 z hz)

theorem drv5063_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5063 (Function.update z (0 : Fin 8) t))
      (n5972 z) (z 0) :=
  (drv5060_0 z hz).add (drv5062_0 z hz)

theorem drv5063_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5063 (Function.update z (1 : Fin 8) t))
      (n5998 z) (z 1) :=
  (drv5060_1 z hz).add (drv5062_1 z hz)

theorem drv5063_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5063 (Function.update z (2 : Fin 8) t))
      (n6024 z) (z 2) :=
  (drv5060_2 z hz).add (drv5062_2 z hz)

theorem drv5063_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5063 (Function.update z (3 : Fin 8) t))
      (n6050 z) (z 3) :=
  (drv5060_3 z hz).add (drv5062_3 z hz)

theorem drv5063_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5063 (Function.update z (4 : Fin 8) t))
      (n6073 z) (z 4) :=
  (drv5060_4 z hz).add (drv5062_4 z hz)

theorem drv5063_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5063 (Function.update z (5 : Fin 8) t))
      (n6094 z) (z 5) :=
  (drv5060_5 z hz).add (drv5062_5 z hz)

theorem drv5063_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5063 (Function.update z (6 : Fin 8) t))
      (n6094 z) (z 6) :=
  (drv5060_6 z hz).add (drv5062_6 z hz)

theorem drv5063_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5063 (Function.update z (7 : Fin 8) t))
      (n6094 z) (z 7) :=
  (drv5060_7 z hz).add (drv5062_7 z hz)

theorem drv5064_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5064 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5064, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((638119696730153 / 1000000000000000) : ℚ) : ℝ)

theorem drv5064_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5064 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5064, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((638119696730153 / 1000000000000000) : ℚ) : ℝ)

theorem drv5064_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5064 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5064, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((638119696730153 / 1000000000000000) : ℚ) : ℝ)

theorem drv5064_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5064 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5064, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((638119696730153 / 1000000000000000) : ℚ) : ℝ)

theorem drv5064_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5064 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5064, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((638119696730153 / 1000000000000000) : ℚ) : ℝ)

theorem drv5064_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5064 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5064, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((638119696730153 / 1000000000000000) : ℚ) : ℝ)

theorem drv5064_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5064 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5064, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((638119696730153 / 1000000000000000) : ℚ) : ℝ)

theorem drv5064_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5064 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5064, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((638119696730153 / 1000000000000000) : ℚ) : ℝ)

theorem drv5065_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5065 (Function.update z (0 : Fin 8) t))
      (n5974 z) (z 0) :=
  update_mul_at z 0 n5064 n146 (n147 z) (n418 z)
    (drv5064_0 z hz) (drv146_0 z hz)

theorem drv5065_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5065 (Function.update z (1 : Fin 8) t))
      (n6000 z) (z 1) :=
  update_mul_at z 1 n5064 n146 (n147 z) (n572 z)
    (drv5064_1 z hz) (drv146_1 z hz)

theorem drv5065_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5065 (Function.update z (2 : Fin 8) t))
      (n6026 z) (z 2) :=
  update_mul_at z 2 n5064 n146 (n147 z) (n708 z)
    (drv5064_2 z hz) (drv146_2 z hz)

theorem drv5065_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5065 (Function.update z (3 : Fin 8) t))
      (n6052 z) (z 3) :=
  update_mul_at z 3 n5064 n146 (n147 z) (n826 z)
    (drv5064_3 z hz) (drv146_3 z hz)

theorem drv5065_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5065 (Function.update z (4 : Fin 8) t))
      (n6075 z) (z 4) :=
  update_mul_at z 4 n5064 n146 (n147 z) (n900 z)
    (drv5064_4 z hz) (drv146_4 z hz)

theorem drv5065_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5065 (Function.update z (5 : Fin 8) t))
      (n6096 z) (z 5) :=
  update_mul_at z 5 n5064 n146 (n147 z) (n917 z)
    (drv5064_5 z hz) (drv146_5 z hz)

theorem drv5065_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5065 (Function.update z (6 : Fin 8) t))
      (n6096 z) (z 6) :=
  update_mul_at z 6 n5064 n146 (n147 z) (n917 z)
    (drv5064_6 z hz) (drv146_6 z hz)

theorem drv5065_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5065 (Function.update z (7 : Fin 8) t))
      (n6096 z) (z 7) :=
  update_mul_at z 7 n5064 n146 (n147 z) (n917 z)
    (drv5064_7 z hz) (drv146_7 z hz)

theorem drv5066_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5066 (Function.update z (0 : Fin 8) t))
      (n5975 z) (z 0) :=
  (drv5063_0 z hz).add (drv5065_0 z hz)

theorem drv5066_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5066 (Function.update z (1 : Fin 8) t))
      (n6001 z) (z 1) :=
  (drv5063_1 z hz).add (drv5065_1 z hz)

theorem drv5066_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5066 (Function.update z (2 : Fin 8) t))
      (n6027 z) (z 2) :=
  (drv5063_2 z hz).add (drv5065_2 z hz)

theorem drv5066_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5066 (Function.update z (3 : Fin 8) t))
      (n6053 z) (z 3) :=
  (drv5063_3 z hz).add (drv5065_3 z hz)

theorem drv5066_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5066 (Function.update z (4 : Fin 8) t))
      (n6076 z) (z 4) :=
  (drv5063_4 z hz).add (drv5065_4 z hz)

theorem drv5066_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5066 (Function.update z (5 : Fin 8) t))
      (n6097 z) (z 5) :=
  (drv5063_5 z hz).add (drv5065_5 z hz)

theorem drv5066_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5066 (Function.update z (6 : Fin 8) t))
      (n6097 z) (z 6) :=
  (drv5063_6 z hz).add (drv5065_6 z hz)

theorem drv5066_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5066 (Function.update z (7 : Fin 8) t))
      (n6097 z) (z 7) :=
  (drv5063_7 z hz).add (drv5065_7 z hz)

theorem drv5067_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5067 (Function.update z (0 : Fin 8) t))
      (n5977 z) (z 0) :=
  update_mul_at z 0 n4947 n421 (n147 z) (n1369 z)
    (drv4947_0 z hz) (drv421_0 z hz)

theorem drv5067_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5067 (Function.update z (1 : Fin 8) t))
      (n6003 z) (z 1) :=
  update_mul_at z 1 n4947 n421 (n147 z) (n1650 z)
    (drv4947_1 z hz) (drv421_1 z hz)

theorem drv5067_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5067 (Function.update z (2 : Fin 8) t))
      (n6029 z) (z 2) :=
  update_mul_at z 2 n4947 n421 (n147 z) (n1907 z)
    (drv4947_2 z hz) (drv421_2 z hz)

theorem drv5067_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5067 (Function.update z (3 : Fin 8) t))
      (n6055 z) (z 3) :=
  update_mul_at z 3 n4947 n421 (n147 z) (n2134 z)
    (drv4947_3 z hz) (drv421_3 z hz)

theorem drv5067_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5067 (Function.update z (4 : Fin 8) t))
      (n6078 z) (z 4) :=
  update_mul_at z 4 n4947 n421 (n147 z) (n2275 z)
    (drv4947_4 z hz) (drv421_4 z hz)

theorem drv5067_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5067 (Function.update z (5 : Fin 8) t))
      (n6099 z) (z 5) :=
  update_mul_at z 5 n4947 n421 (n147 z) (n2312 z)
    (drv4947_5 z hz) (drv421_5 z hz)

theorem drv5067_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5067 (Function.update z (6 : Fin 8) t))
      (n6116 z) (z 6) :=
  update_mul_at z 6 n4947 n421 (n147 z) (n2317 z)
    (drv4947_6 z hz) (drv421_6 z hz)

theorem drv5067_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5067 (Function.update z (7 : Fin 8) t))
      (n6133 z) (z 7) :=
  update_mul_at z 7 n4947 n421 (n147 z) (n2322 z)
    (drv4947_7 z hz) (drv421_7 z hz)

theorem drv5068_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5068 (Function.update z (0 : Fin 8) t))
      (n5978 z) (z 0) :=
  (drv5066_0 z hz).add (drv5067_0 z hz)

theorem drv5068_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5068 (Function.update z (1 : Fin 8) t))
      (n6004 z) (z 1) :=
  (drv5066_1 z hz).add (drv5067_1 z hz)

theorem drv5068_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5068 (Function.update z (2 : Fin 8) t))
      (n6030 z) (z 2) :=
  (drv5066_2 z hz).add (drv5067_2 z hz)

theorem drv5068_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5068 (Function.update z (3 : Fin 8) t))
      (n6056 z) (z 3) :=
  (drv5066_3 z hz).add (drv5067_3 z hz)

theorem drv5068_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5068 (Function.update z (4 : Fin 8) t))
      (n6079 z) (z 4) :=
  (drv5066_4 z hz).add (drv5067_4 z hz)

theorem drv5068_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5068 (Function.update z (5 : Fin 8) t))
      (n6100 z) (z 5) :=
  (drv5066_5 z hz).add (drv5067_5 z hz)

theorem drv5068_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5068 (Function.update z (6 : Fin 8) t))
      (n6117 z) (z 6) :=
  (drv5066_6 z hz).add (drv5067_6 z hz)

theorem drv5068_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5068 (Function.update z (7 : Fin 8) t))
      (n6134 z) (z 7) :=
  (drv5066_7 z hz).add (drv5067_7 z hz)

theorem drv5069_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5069 (Function.update z (0 : Fin 8) t))
      (n5980 z) (z 0) :=
  update_mul_at z 0 n4972 n575 (n147 z) (n2535 z)
    (drv4972_0 z hz) (drv575_0 z hz)

theorem drv5069_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5069 (Function.update z (1 : Fin 8) t))
      (n6006 z) (z 1) :=
  update_mul_at z 1 n4972 n575 (n147 z) (n2756 z)
    (drv4972_1 z hz) (drv575_1 z hz)

theorem drv5069_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5069 (Function.update z (2 : Fin 8) t))
      (n6032 z) (z 2) :=
  update_mul_at z 2 n4972 n575 (n147 z) (n2921 z)
    (drv4972_2 z hz) (drv575_2 z hz)

theorem drv5069_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5069 (Function.update z (3 : Fin 8) t))
      (n6058 z) (z 3) :=
  update_mul_at z 3 n4972 n575 (n147 z) (n3022 z)
    (drv4972_3 z hz) (drv575_3 z hz)

theorem drv5069_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5069 (Function.update z (4 : Fin 8) t))
      (n6081 z) (z 4) :=
  update_mul_at z 4 n4972 n575 (n147 z) (n3081 z)
    (drv4972_4 z hz) (drv575_4 z hz)

theorem drv5069_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5069 (Function.update z (5 : Fin 8) t))
      (n6102 z) (z 5) :=
  update_mul_at z 5 n4972 n575 (n147 z) (n3111 z)
    (drv4972_5 z hz) (drv575_5 z hz)

theorem drv5069_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5069 (Function.update z (6 : Fin 8) t))
      (n6119 z) (z 6) :=
  update_mul_at z 6 n4972 n575 (n147 z) (n3116 z)
    (drv4972_6 z hz) (drv575_6 z hz)

theorem drv5069_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5069 (Function.update z (7 : Fin 8) t))
      (n6136 z) (z 7) :=
  update_mul_at z 7 n4972 n575 (n147 z) (n3121 z)
    (drv4972_7 z hz) (drv575_7 z hz)

theorem drv5070_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5070 (Function.update z (0 : Fin 8) t))
      (n5981 z) (z 0) :=
  (drv5068_0 z hz).add (drv5069_0 z hz)

theorem drv5070_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5070 (Function.update z (1 : Fin 8) t))
      (n6007 z) (z 1) :=
  (drv5068_1 z hz).add (drv5069_1 z hz)

theorem drv5070_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5070 (Function.update z (2 : Fin 8) t))
      (n6033 z) (z 2) :=
  (drv5068_2 z hz).add (drv5069_2 z hz)

theorem drv5070_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5070 (Function.update z (3 : Fin 8) t))
      (n6059 z) (z 3) :=
  (drv5068_3 z hz).add (drv5069_3 z hz)

theorem drv5070_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5070 (Function.update z (4 : Fin 8) t))
      (n6082 z) (z 4) :=
  (drv5068_4 z hz).add (drv5069_4 z hz)

theorem drv5070_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5070 (Function.update z (5 : Fin 8) t))
      (n6103 z) (z 5) :=
  (drv5068_5 z hz).add (drv5069_5 z hz)

theorem drv5070_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5070 (Function.update z (6 : Fin 8) t))
      (n6120 z) (z 6) :=
  (drv5068_6 z hz).add (drv5069_6 z hz)

theorem drv5070_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5070 (Function.update z (7 : Fin 8) t))
      (n6137 z) (z 7) :=
  (drv5068_7 z hz).add (drv5069_7 z hz)

theorem drv5071_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5071 (Function.update z (0 : Fin 8) t))
      (n5983 z) (z 0) :=
  update_mul_at z 0 n4995 n711 (n147 z) (n3314 z)
    (drv4995_0 z hz) (drv711_0 z hz)

theorem drv5071_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5071 (Function.update z (1 : Fin 8) t))
      (n6009 z) (z 1) :=
  update_mul_at z 1 n4995 n711 (n147 z) (n3465 z)
    (drv4995_1 z hz) (drv711_1 z hz)

theorem drv5071_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5071 (Function.update z (2 : Fin 8) t))
      (n6035 z) (z 2) :=
  update_mul_at z 2 n4995 n711 (n147 z) (n3668 z)
    (drv4995_2 z hz) (drv711_2 z hz)

theorem drv5071_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5071 (Function.update z (3 : Fin 8) t))
      (n6061 z) (z 3) :=
  update_mul_at z 3 n4995 n711 (n147 z) (n3774 z)
    (drv4995_3 z hz) (drv711_3 z hz)

theorem drv5071_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5071 (Function.update z (4 : Fin 8) t))
      (n6084 z) (z 4) :=
  update_mul_at z 4 n4995 n711 (n147 z) (n3833 z)
    (drv4995_4 z hz) (drv711_4 z hz)

theorem drv5071_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5071 (Function.update z (5 : Fin 8) t))
      (n6105 z) (z 5) :=
  update_mul_at z 5 n4995 n711 (n147 z) (n3863 z)
    (drv4995_5 z hz) (drv711_5 z hz)

theorem drv5071_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5071 (Function.update z (6 : Fin 8) t))
      (n6122 z) (z 6) :=
  update_mul_at z 6 n4995 n711 (n147 z) (n3868 z)
    (drv4995_6 z hz) (drv711_6 z hz)

theorem drv5071_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5071 (Function.update z (7 : Fin 8) t))
      (n6139 z) (z 7) :=
  update_mul_at z 7 n4995 n711 (n147 z) (n3873 z)
    (drv4995_7 z hz) (drv711_7 z hz)

theorem drv5072_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5072 (Function.update z (0 : Fin 8) t))
      (n5984 z) (z 0) :=
  (drv5070_0 z hz).add (drv5071_0 z hz)

theorem drv5072_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5072 (Function.update z (1 : Fin 8) t))
      (n6010 z) (z 1) :=
  (drv5070_1 z hz).add (drv5071_1 z hz)

theorem drv5072_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5072 (Function.update z (2 : Fin 8) t))
      (n6036 z) (z 2) :=
  (drv5070_2 z hz).add (drv5071_2 z hz)

theorem drv5072_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5072 (Function.update z (3 : Fin 8) t))
      (n6062 z) (z 3) :=
  (drv5070_3 z hz).add (drv5071_3 z hz)

theorem drv5072_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5072 (Function.update z (4 : Fin 8) t))
      (n6085 z) (z 4) :=
  (drv5070_4 z hz).add (drv5071_4 z hz)

theorem drv5072_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5072 (Function.update z (5 : Fin 8) t))
      (n6106 z) (z 5) :=
  (drv5070_5 z hz).add (drv5071_5 z hz)

theorem drv5072_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5072 (Function.update z (6 : Fin 8) t))
      (n6123 z) (z 6) :=
  (drv5070_6 z hz).add (drv5071_6 z hz)

theorem drv5072_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5072 (Function.update z (7 : Fin 8) t))
      (n6140 z) (z 7) :=
  (drv5070_7 z hz).add (drv5071_7 z hz)

theorem drv5073_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5073 (Function.update z (0 : Fin 8) t))
      (n5986 z) (z 0) :=
  update_mul_at z 0 n5017 n829 (n147 z) (n4040 z)
    (drv5017_0 z hz) (drv829_0 z hz)

theorem drv5073_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5073 (Function.update z (1 : Fin 8) t))
      (n6012 z) (z 1) :=
  update_mul_at z 1 n5017 n829 (n147 z) (n4130 z)
    (drv5017_1 z hz) (drv829_1 z hz)

theorem drv5073_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5073 (Function.update z (2 : Fin 8) t))
      (n6038 z) (z 2) :=
  update_mul_at z 2 n5017 n829 (n147 z) (n4222 z)
    (drv5017_2 z hz) (drv829_2 z hz)

theorem drv5073_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5073 (Function.update z (3 : Fin 8) t))
      (n6064 z) (z 3) :=
  update_mul_at z 3 n5017 n829 (n147 z) (n4396 z)
    (drv5017_3 z hz) (drv829_3 z hz)

theorem drv5073_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5073 (Function.update z (4 : Fin 8) t))
      (n6087 z) (z 4) :=
  update_mul_at z 4 n5017 n829 (n147 z) (n4485 z)
    (drv5017_4 z hz) (drv829_4 z hz)

theorem drv5073_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5073 (Function.update z (5 : Fin 8) t))
      (n6108 z) (z 5) :=
  update_mul_at z 5 n5017 n829 (n147 z) (n4518 z)
    (drv5017_5 z hz) (drv829_5 z hz)

theorem drv5073_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5073 (Function.update z (6 : Fin 8) t))
      (n6125 z) (z 6) :=
  update_mul_at z 6 n5017 n829 (n147 z) (n4523 z)
    (drv5017_6 z hz) (drv829_6 z hz)

theorem drv5073_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5073 (Function.update z (7 : Fin 8) t))
      (n6142 z) (z 7) :=
  update_mul_at z 7 n5017 n829 (n147 z) (n4528 z)
    (drv5017_7 z hz) (drv829_7 z hz)

theorem drv5074_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5074 (Function.update z (0 : Fin 8) t))
      (n5987 z) (z 0) :=
  (drv5072_0 z hz).add (drv5073_0 z hz)

theorem drv5074_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5074 (Function.update z (1 : Fin 8) t))
      (n6013 z) (z 1) :=
  (drv5072_1 z hz).add (drv5073_1 z hz)

theorem drv5074_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5074 (Function.update z (2 : Fin 8) t))
      (n6039 z) (z 2) :=
  (drv5072_2 z hz).add (drv5073_2 z hz)

theorem drv5074_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5074 (Function.update z (3 : Fin 8) t))
      (n6065 z) (z 3) :=
  (drv5072_3 z hz).add (drv5073_3 z hz)

theorem drv5074_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5074 (Function.update z (4 : Fin 8) t))
      (n6088 z) (z 4) :=
  (drv5072_4 z hz).add (drv5073_4 z hz)

theorem drv5074_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5074 (Function.update z (5 : Fin 8) t))
      (n6109 z) (z 5) :=
  (drv5072_5 z hz).add (drv5073_5 z hz)

theorem drv5074_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5074 (Function.update z (6 : Fin 8) t))
      (n6126 z) (z 6) :=
  (drv5072_6 z hz).add (drv5073_6 z hz)

theorem drv5074_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5074 (Function.update z (7 : Fin 8) t))
      (n6143 z) (z 7) :=
  (drv5072_7 z hz).add (drv5073_7 z hz)

theorem drv5075_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5075 (Function.update z (0 : Fin 8) t))
      (n5989 z) (z 0) :=
  update_mul_at z 0 n5038 n903 (n147 z) (n4631 z)
    (drv5038_0 z hz) (drv903_0 z hz)

theorem drv5075_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5075 (Function.update z (1 : Fin 8) t))
      (n6015 z) (z 1) :=
  update_mul_at z 1 n5038 n903 (n147 z) (n4680 z)
    (drv5038_1 z hz) (drv903_1 z hz)

theorem drv5075_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5075 (Function.update z (2 : Fin 8) t))
      (n6041 z) (z 2) :=
  update_mul_at z 2 n5038 n903 (n147 z) (n4729 z)
    (drv5038_2 z hz) (drv903_2 z hz)

theorem drv5075_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5075 (Function.update z (3 : Fin 8) t))
      (n6067 z) (z 3) :=
  update_mul_at z 3 n5038 n903 (n147 z) (n4801 z)
    (drv5038_3 z hz) (drv903_3 z hz)

theorem drv5075_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5075 (Function.update z (4 : Fin 8) t))
      (n6090 z) (z 4) :=
  update_mul_at z 4 n5038 n903 (n147 z) (n4906 z)
    (drv5038_4 z hz) (drv903_4 z hz)

theorem drv5075_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5075 (Function.update z (5 : Fin 8) t))
      (n6111 z) (z 5) :=
  update_mul_at z 5 n5038 n903 (n147 z) (n4936 z)
    (drv5038_5 z hz) (drv903_5 z hz)

theorem drv5075_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5075 (Function.update z (6 : Fin 8) t))
      (n6128 z) (z 6) :=
  update_mul_at z 6 n5038 n903 (n147 z) (n4941 z)
    (drv5038_6 z hz) (drv903_6 z hz)

theorem drv5075_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5075 (Function.update z (7 : Fin 8) t))
      (n6145 z) (z 7) :=
  update_mul_at z 7 n5038 n903 (n147 z) (n4946 z)
    (drv5038_7 z hz) (drv903_7 z hz)

theorem drv5076_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5076 (Function.update z (0 : Fin 8) t))
      (n5990 z) (z 0) :=
  (drv5074_0 z hz).add (drv5075_0 z hz)

theorem drv5076_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5076 (Function.update z (1 : Fin 8) t))
      (n6016 z) (z 1) :=
  (drv5074_1 z hz).add (drv5075_1 z hz)

theorem drv5076_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5076 (Function.update z (2 : Fin 8) t))
      (n6042 z) (z 2) :=
  (drv5074_2 z hz).add (drv5075_2 z hz)

theorem drv5076_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5076 (Function.update z (3 : Fin 8) t))
      (n6068 z) (z 3) :=
  (drv5074_3 z hz).add (drv5075_3 z hz)

theorem drv5076_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5076 (Function.update z (4 : Fin 8) t))
      (n6091 z) (z 4) :=
  (drv5074_4 z hz).add (drv5075_4 z hz)

theorem drv5076_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5076 (Function.update z (5 : Fin 8) t))
      (n6112 z) (z 5) :=
  (drv5074_5 z hz).add (drv5075_5 z hz)

theorem drv5076_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5076 (Function.update z (6 : Fin 8) t))
      (n6129 z) (z 6) :=
  (drv5074_6 z hz).add (drv5075_6 z hz)

theorem drv5076_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5076 (Function.update z (7 : Fin 8) t))
      (n6146 z) (z 7) :=
  (drv5074_7 z hz).add (drv5075_7 z hz)

theorem drv5077_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5077 (Function.update z (0 : Fin 8) t))
      (n5991 z) (z 0) :=
  (drv5076_0 z hz).neg

theorem drv5077_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5077 (Function.update z (1 : Fin 8) t))
      (n6017 z) (z 1) :=
  (drv5076_1 z hz).neg

theorem drv5077_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5077 (Function.update z (2 : Fin 8) t))
      (n6043 z) (z 2) :=
  (drv5076_2 z hz).neg

theorem drv5077_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5077 (Function.update z (3 : Fin 8) t))
      (n6069 z) (z 3) :=
  (drv5076_3 z hz).neg

theorem drv5077_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5077 (Function.update z (4 : Fin 8) t))
      (n6092 z) (z 4) :=
  (drv5076_4 z hz).neg

theorem drv5077_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5077 (Function.update z (5 : Fin 8) t))
      (n6113 z) (z 5) :=
  (drv5076_5 z hz).neg

theorem drv5077_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5077 (Function.update z (6 : Fin 8) t))
      (n6130 z) (z 6) :=
  (drv5076_6 z hz).neg

theorem drv5077_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5077 (Function.update z (7 : Fin 8) t))
      (n6147 z) (z 7) :=
  (drv5076_7 z hz).neg

theorem drv5078_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5078 (Function.update z (0 : Fin 8) t))
      (n5992 z) (z 0) :=
  (drv5_0 z hz).add (drv5077_0 z hz)

theorem drv5078_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5078 (Function.update z (1 : Fin 8) t))
      (n6018 z) (z 1) :=
  (drv5_1 z hz).add (drv5077_1 z hz)

theorem drv5078_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5078 (Function.update z (2 : Fin 8) t))
      (n6044 z) (z 2) :=
  (drv5_2 z hz).add (drv5077_2 z hz)

theorem drv5078_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5078 (Function.update z (3 : Fin 8) t))
      (n6070 z) (z 3) :=
  (drv5_3 z hz).add (drv5077_3 z hz)

theorem drv5078_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5078 (Function.update z (4 : Fin 8) t))
      (n6093 z) (z 4) :=
  (drv5_4 z hz).add (drv5077_4 z hz)

theorem drv5078_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5078 (Function.update z (5 : Fin 8) t))
      (n6114 z) (z 5) :=
  (drv5_5 z hz).add (drv5077_5 z hz)

theorem drv5078_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5078 (Function.update z (6 : Fin 8) t))
      (n6131 z) (z 6) :=
  (drv5_6 z hz).add (drv5077_6 z hz)

theorem drv5078_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5078 (Function.update z (7 : Fin 8) t))
      (n6148 z) (z 7) :=
  (drv5_7 z hz).add (drv5077_7 z hz)

theorem drv5079_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5079 (Function.update z (0 : Fin 8) t))
      (n6150 z) (z 0) :=
  update_mul_at z 0 n5061 n77 (n147 z) (n244 z)
    (drv5061_0 z hz) (drv77_0 z hz)

theorem drv5079_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5079 (Function.update z (1 : Fin 8) t))
      (n6176 z) (z 1) :=
  update_mul_at z 1 n5061 n77 (n147 z) (n489 z)
    (drv5061_1 z hz) (drv77_1 z hz)

theorem drv5079_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5079 (Function.update z (2 : Fin 8) t))
      (n6202 z) (z 2) :=
  update_mul_at z 2 n5061 n77 (n147 z) (n618 z)
    (drv5061_2 z hz) (drv77_2 z hz)

theorem drv5079_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5079 (Function.update z (3 : Fin 8) t))
      (n6228 z) (z 3) :=
  update_mul_at z 3 n5061 n77 (n147 z) (n716 z)
    (drv5061_3 z hz) (drv77_3 z hz)

theorem drv5079_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5079 (Function.update z (4 : Fin 8) t))
      (n6228 z) (z 4) :=
  update_mul_at z 4 n5061 n77 (n147 z) (n716 z)
    (drv5061_4 z hz) (drv77_4 z hz)

theorem drv5079_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5079 (Function.update z (5 : Fin 8) t))
      (n6228 z) (z 5) :=
  update_mul_at z 5 n5061 n77 (n147 z) (n716 z)
    (drv5061_5 z hz) (drv77_5 z hz)

theorem drv5079_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5079 (Function.update z (6 : Fin 8) t))
      (n6228 z) (z 6) :=
  update_mul_at z 6 n5061 n77 (n147 z) (n716 z)
    (drv5061_6 z hz) (drv77_6 z hz)

theorem drv5079_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5079 (Function.update z (7 : Fin 8) t))
      (n6228 z) (z 7) :=
  update_mul_at z 7 n5061 n77 (n147 z) (n716 z)
    (drv5061_7 z hz) (drv77_7 z hz)

theorem drv5080_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5080 (Function.update z (0 : Fin 8) t))
      (n6151 z) (z 0) :=
  (drv147_0 z hz).add (drv5079_0 z hz)

theorem drv5080_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5080 (Function.update z (1 : Fin 8) t))
      (n6177 z) (z 1) :=
  (drv147_1 z hz).add (drv5079_1 z hz)

theorem drv5080_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5080 (Function.update z (2 : Fin 8) t))
      (n6203 z) (z 2) :=
  (drv147_2 z hz).add (drv5079_2 z hz)

theorem drv5080_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5080 (Function.update z (3 : Fin 8) t))
      (n6229 z) (z 3) :=
  (drv147_3 z hz).add (drv5079_3 z hz)

theorem drv5080_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5080 (Function.update z (4 : Fin 8) t))
      (n6229 z) (z 4) :=
  (drv147_4 z hz).add (drv5079_4 z hz)

theorem drv5080_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5080 (Function.update z (5 : Fin 8) t))
      (n6229 z) (z 5) :=
  (drv147_5 z hz).add (drv5079_5 z hz)

theorem drv5080_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5080 (Function.update z (6 : Fin 8) t))
      (n6229 z) (z 6) :=
  (drv147_6 z hz).add (drv5079_6 z hz)

theorem drv5080_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5080 (Function.update z (7 : Fin 8) t))
      (n6229 z) (z 7) :=
  (drv147_7 z hz).add (drv5079_7 z hz)

theorem drv5081_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5081 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5081, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((18651871953715691 / 5000000000000000) : ℚ) : ℝ)

theorem drv5081_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5081 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5081, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((18651871953715691 / 5000000000000000) : ℚ) : ℝ)

theorem drv5081_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5081 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5081, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((18651871953715691 / 5000000000000000) : ℚ) : ℝ)

theorem drv5081_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5081 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5081, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((18651871953715691 / 5000000000000000) : ℚ) : ℝ)

theorem drv5081_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5081 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5081, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((18651871953715691 / 5000000000000000) : ℚ) : ℝ)

theorem drv5081_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5081 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5081, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((18651871953715691 / 5000000000000000) : ℚ) : ℝ)

theorem drv5081_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5081 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5081, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((18651871953715691 / 5000000000000000) : ℚ) : ℝ)

theorem drv5081_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5081 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5081, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((18651871953715691 / 5000000000000000) : ℚ) : ℝ)

theorem drv5082_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5082 (Function.update z (0 : Fin 8) t))
      (n6153 z) (z 0) :=
  update_mul_at z 0 n5081 n95 (n147 z) (n304 z)
    (drv5081_0 z hz) (drv95_0 z hz)

theorem drv5082_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5082 (Function.update z (1 : Fin 8) t))
      (n6179 z) (z 1) :=
  update_mul_at z 1 n5081 n95 (n147 z) (n511 z)
    (drv5081_1 z hz) (drv95_1 z hz)

theorem drv5082_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5082 (Function.update z (2 : Fin 8) t))
      (n6205 z) (z 2) :=
  update_mul_at z 2 n5081 n95 (n147 z) (n647 z)
    (drv5081_2 z hz) (drv95_2 z hz)

theorem drv5082_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5082 (Function.update z (3 : Fin 8) t))
      (n6231 z) (z 3) :=
  update_mul_at z 3 n5081 n95 (n147 z) (n753 z)
    (drv5081_3 z hz) (drv95_3 z hz)

theorem drv5082_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5082 (Function.update z (4 : Fin 8) t))
      (n6254 z) (z 4) :=
  update_mul_at z 4 n5081 n95 (n147 z) (n839 z)
    (drv5081_4 z hz) (drv95_4 z hz)

theorem drv5082_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5082 (Function.update z (5 : Fin 8) t))
      (n6179 z) (z 5) :=
  update_mul_at z 5 n5081 n95 (n147 z) (n511 z)
    (drv5081_5 z hz) (drv95_5 z hz)

theorem drv5082_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5082 (Function.update z (6 : Fin 8) t))
      (n6179 z) (z 6) :=
  update_mul_at z 6 n5081 n95 (n147 z) (n511 z)
    (drv5081_6 z hz) (drv95_6 z hz)

theorem drv5082_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5082 (Function.update z (7 : Fin 8) t))
      (n6179 z) (z 7) :=
  update_mul_at z 7 n5081 n95 (n147 z) (n511 z)
    (drv5081_7 z hz) (drv95_7 z hz)

theorem drv5083_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5083 (Function.update z (0 : Fin 8) t))
      (n6154 z) (z 0) :=
  (drv5080_0 z hz).add (drv5082_0 z hz)

theorem drv5083_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5083 (Function.update z (1 : Fin 8) t))
      (n6180 z) (z 1) :=
  (drv5080_1 z hz).add (drv5082_1 z hz)

theorem drv5083_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5083 (Function.update z (2 : Fin 8) t))
      (n6206 z) (z 2) :=
  (drv5080_2 z hz).add (drv5082_2 z hz)

theorem drv5083_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5083 (Function.update z (3 : Fin 8) t))
      (n6232 z) (z 3) :=
  (drv5080_3 z hz).add (drv5082_3 z hz)

theorem drv5083_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5083 (Function.update z (4 : Fin 8) t))
      (n6255 z) (z 4) :=
  (drv5080_4 z hz).add (drv5082_4 z hz)

theorem drv5083_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5083 (Function.update z (5 : Fin 8) t))
      (n6276 z) (z 5) :=
  (drv5080_5 z hz).add (drv5082_5 z hz)

theorem drv5083_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5083 (Function.update z (6 : Fin 8) t))
      (n6276 z) (z 6) :=
  (drv5080_6 z hz).add (drv5082_6 z hz)

theorem drv5083_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5083 (Function.update z (7 : Fin 8) t))
      (n6276 z) (z 7) :=
  (drv5080_7 z hz).add (drv5082_7 z hz)

theorem drv5084_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5084 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5084, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((-18126271606869843 / 10000000000000000) : ℚ) : ℝ)

theorem drv5084_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5084 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5084, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((-18126271606869843 / 10000000000000000) : ℚ) : ℝ)

theorem drv5084_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5084 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5084, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((-18126271606869843 / 10000000000000000) : ℚ) : ℝ)

theorem drv5084_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5084 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5084, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((-18126271606869843 / 10000000000000000) : ℚ) : ℝ)

theorem drv5084_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5084 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5084, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((-18126271606869843 / 10000000000000000) : ℚ) : ℝ)

theorem drv5084_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5084 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5084, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((-18126271606869843 / 10000000000000000) : ℚ) : ℝ)

theorem drv5084_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5084 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5084, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((-18126271606869843 / 10000000000000000) : ℚ) : ℝ)

theorem drv5084_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5084 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5084, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((-18126271606869843 / 10000000000000000) : ℚ) : ℝ)

theorem drv5085_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5085 (Function.update z (0 : Fin 8) t))
      (n6156 z) (z 0) :=
  update_mul_at z 0 n5084 n146 (n147 z) (n418 z)
    (drv5084_0 z hz) (drv146_0 z hz)

theorem drv5085_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5085 (Function.update z (1 : Fin 8) t))
      (n6182 z) (z 1) :=
  update_mul_at z 1 n5084 n146 (n147 z) (n572 z)
    (drv5084_1 z hz) (drv146_1 z hz)

theorem drv5085_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5085 (Function.update z (2 : Fin 8) t))
      (n6208 z) (z 2) :=
  update_mul_at z 2 n5084 n146 (n147 z) (n708 z)
    (drv5084_2 z hz) (drv146_2 z hz)

theorem drv5085_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5085 (Function.update z (3 : Fin 8) t))
      (n6234 z) (z 3) :=
  update_mul_at z 3 n5084 n146 (n147 z) (n826 z)
    (drv5084_3 z hz) (drv146_3 z hz)

theorem drv5085_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5085 (Function.update z (4 : Fin 8) t))
      (n6257 z) (z 4) :=
  update_mul_at z 4 n5084 n146 (n147 z) (n900 z)
    (drv5084_4 z hz) (drv146_4 z hz)

theorem drv5085_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5085 (Function.update z (5 : Fin 8) t))
      (n6278 z) (z 5) :=
  update_mul_at z 5 n5084 n146 (n147 z) (n917 z)
    (drv5084_5 z hz) (drv146_5 z hz)

theorem drv5085_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5085 (Function.update z (6 : Fin 8) t))
      (n6278 z) (z 6) :=
  update_mul_at z 6 n5084 n146 (n147 z) (n917 z)
    (drv5084_6 z hz) (drv146_6 z hz)

theorem drv5085_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5085 (Function.update z (7 : Fin 8) t))
      (n6278 z) (z 7) :=
  update_mul_at z 7 n5084 n146 (n147 z) (n917 z)
    (drv5084_7 z hz) (drv146_7 z hz)

theorem drv5086_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5086 (Function.update z (0 : Fin 8) t))
      (n6157 z) (z 0) :=
  (drv5083_0 z hz).add (drv5085_0 z hz)

theorem drv5086_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5086 (Function.update z (1 : Fin 8) t))
      (n6183 z) (z 1) :=
  (drv5083_1 z hz).add (drv5085_1 z hz)

theorem drv5086_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5086 (Function.update z (2 : Fin 8) t))
      (n6209 z) (z 2) :=
  (drv5083_2 z hz).add (drv5085_2 z hz)

theorem drv5086_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5086 (Function.update z (3 : Fin 8) t))
      (n6235 z) (z 3) :=
  (drv5083_3 z hz).add (drv5085_3 z hz)

theorem drv5086_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5086 (Function.update z (4 : Fin 8) t))
      (n6258 z) (z 4) :=
  (drv5083_4 z hz).add (drv5085_4 z hz)

theorem drv5086_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5086 (Function.update z (5 : Fin 8) t))
      (n6279 z) (z 5) :=
  (drv5083_5 z hz).add (drv5085_5 z hz)

theorem drv5086_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5086 (Function.update z (6 : Fin 8) t))
      (n6279 z) (z 6) :=
  (drv5083_6 z hz).add (drv5085_6 z hz)

theorem drv5086_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5086 (Function.update z (7 : Fin 8) t))
      (n6279 z) (z 7) :=
  (drv5083_7 z hz).add (drv5085_7 z hz)

theorem drv5087_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5087 (Function.update z (0 : Fin 8) t))
      (n6159 z) (z 0) :=
  update_mul_at z 0 n4950 n421 (n147 z) (n1369 z)
    (drv4950_0 z hz) (drv421_0 z hz)

theorem drv5087_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5087 (Function.update z (1 : Fin 8) t))
      (n6185 z) (z 1) :=
  update_mul_at z 1 n4950 n421 (n147 z) (n1650 z)
    (drv4950_1 z hz) (drv421_1 z hz)

theorem drv5087_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5087 (Function.update z (2 : Fin 8) t))
      (n6211 z) (z 2) :=
  update_mul_at z 2 n4950 n421 (n147 z) (n1907 z)
    (drv4950_2 z hz) (drv421_2 z hz)

theorem drv5087_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5087 (Function.update z (3 : Fin 8) t))
      (n6237 z) (z 3) :=
  update_mul_at z 3 n4950 n421 (n147 z) (n2134 z)
    (drv4950_3 z hz) (drv421_3 z hz)

theorem drv5087_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5087 (Function.update z (4 : Fin 8) t))
      (n6260 z) (z 4) :=
  update_mul_at z 4 n4950 n421 (n147 z) (n2275 z)
    (drv4950_4 z hz) (drv421_4 z hz)

theorem drv5087_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5087 (Function.update z (5 : Fin 8) t))
      (n6281 z) (z 5) :=
  update_mul_at z 5 n4950 n421 (n147 z) (n2312 z)
    (drv4950_5 z hz) (drv421_5 z hz)

theorem drv5087_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5087 (Function.update z (6 : Fin 8) t))
      (n6298 z) (z 6) :=
  update_mul_at z 6 n4950 n421 (n147 z) (n2317 z)
    (drv4950_6 z hz) (drv421_6 z hz)

theorem drv5087_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5087 (Function.update z (7 : Fin 8) t))
      (n6315 z) (z 7) :=
  update_mul_at z 7 n4950 n421 (n147 z) (n2322 z)
    (drv4950_7 z hz) (drv421_7 z hz)

theorem drv5088_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5088 (Function.update z (0 : Fin 8) t))
      (n6160 z) (z 0) :=
  (drv5086_0 z hz).add (drv5087_0 z hz)

theorem drv5088_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5088 (Function.update z (1 : Fin 8) t))
      (n6186 z) (z 1) :=
  (drv5086_1 z hz).add (drv5087_1 z hz)

theorem drv5088_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5088 (Function.update z (2 : Fin 8) t))
      (n6212 z) (z 2) :=
  (drv5086_2 z hz).add (drv5087_2 z hz)

theorem drv5088_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5088 (Function.update z (3 : Fin 8) t))
      (n6238 z) (z 3) :=
  (drv5086_3 z hz).add (drv5087_3 z hz)

theorem drv5088_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5088 (Function.update z (4 : Fin 8) t))
      (n6261 z) (z 4) :=
  (drv5086_4 z hz).add (drv5087_4 z hz)

theorem drv5088_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5088 (Function.update z (5 : Fin 8) t))
      (n6282 z) (z 5) :=
  (drv5086_5 z hz).add (drv5087_5 z hz)

theorem drv5088_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5088 (Function.update z (6 : Fin 8) t))
      (n6299 z) (z 6) :=
  (drv5086_6 z hz).add (drv5087_6 z hz)

theorem drv5088_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5088 (Function.update z (7 : Fin 8) t))
      (n6316 z) (z 7) :=
  (drv5086_7 z hz).add (drv5087_7 z hz)

theorem drv5089_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5089 (Function.update z (0 : Fin 8) t))
      (n6162 z) (z 0) :=
  update_mul_at z 0 n4975 n575 (n147 z) (n2535 z)
    (drv4975_0 z hz) (drv575_0 z hz)

theorem drv5089_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5089 (Function.update z (1 : Fin 8) t))
      (n6188 z) (z 1) :=
  update_mul_at z 1 n4975 n575 (n147 z) (n2756 z)
    (drv4975_1 z hz) (drv575_1 z hz)

theorem drv5089_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5089 (Function.update z (2 : Fin 8) t))
      (n6214 z) (z 2) :=
  update_mul_at z 2 n4975 n575 (n147 z) (n2921 z)
    (drv4975_2 z hz) (drv575_2 z hz)

theorem drv5089_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5089 (Function.update z (3 : Fin 8) t))
      (n6240 z) (z 3) :=
  update_mul_at z 3 n4975 n575 (n147 z) (n3022 z)
    (drv4975_3 z hz) (drv575_3 z hz)

theorem drv5089_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5089 (Function.update z (4 : Fin 8) t))
      (n6263 z) (z 4) :=
  update_mul_at z 4 n4975 n575 (n147 z) (n3081 z)
    (drv4975_4 z hz) (drv575_4 z hz)

theorem drv5089_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5089 (Function.update z (5 : Fin 8) t))
      (n6284 z) (z 5) :=
  update_mul_at z 5 n4975 n575 (n147 z) (n3111 z)
    (drv4975_5 z hz) (drv575_5 z hz)

theorem drv5089_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5089 (Function.update z (6 : Fin 8) t))
      (n6301 z) (z 6) :=
  update_mul_at z 6 n4975 n575 (n147 z) (n3116 z)
    (drv4975_6 z hz) (drv575_6 z hz)

theorem drv5089_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5089 (Function.update z (7 : Fin 8) t))
      (n6318 z) (z 7) :=
  update_mul_at z 7 n4975 n575 (n147 z) (n3121 z)
    (drv4975_7 z hz) (drv575_7 z hz)

theorem drv5090_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5090 (Function.update z (0 : Fin 8) t))
      (n6163 z) (z 0) :=
  (drv5088_0 z hz).add (drv5089_0 z hz)

theorem drv5090_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5090 (Function.update z (1 : Fin 8) t))
      (n6189 z) (z 1) :=
  (drv5088_1 z hz).add (drv5089_1 z hz)

theorem drv5090_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5090 (Function.update z (2 : Fin 8) t))
      (n6215 z) (z 2) :=
  (drv5088_2 z hz).add (drv5089_2 z hz)

theorem drv5090_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5090 (Function.update z (3 : Fin 8) t))
      (n6241 z) (z 3) :=
  (drv5088_3 z hz).add (drv5089_3 z hz)

theorem drv5090_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5090 (Function.update z (4 : Fin 8) t))
      (n6264 z) (z 4) :=
  (drv5088_4 z hz).add (drv5089_4 z hz)

theorem drv5090_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5090 (Function.update z (5 : Fin 8) t))
      (n6285 z) (z 5) :=
  (drv5088_5 z hz).add (drv5089_5 z hz)

theorem drv5090_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5090 (Function.update z (6 : Fin 8) t))
      (n6302 z) (z 6) :=
  (drv5088_6 z hz).add (drv5089_6 z hz)

theorem drv5090_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5090 (Function.update z (7 : Fin 8) t))
      (n6319 z) (z 7) :=
  (drv5088_7 z hz).add (drv5089_7 z hz)

theorem drv5091_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5091 (Function.update z (0 : Fin 8) t))
      (n6165 z) (z 0) :=
  update_mul_at z 0 n4998 n711 (n147 z) (n3314 z)
    (drv4998_0 z hz) (drv711_0 z hz)

theorem drv5091_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5091 (Function.update z (1 : Fin 8) t))
      (n6191 z) (z 1) :=
  update_mul_at z 1 n4998 n711 (n147 z) (n3465 z)
    (drv4998_1 z hz) (drv711_1 z hz)

theorem drv5091_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5091 (Function.update z (2 : Fin 8) t))
      (n6217 z) (z 2) :=
  update_mul_at z 2 n4998 n711 (n147 z) (n3668 z)
    (drv4998_2 z hz) (drv711_2 z hz)

theorem drv5091_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5091 (Function.update z (3 : Fin 8) t))
      (n6243 z) (z 3) :=
  update_mul_at z 3 n4998 n711 (n147 z) (n3774 z)
    (drv4998_3 z hz) (drv711_3 z hz)

theorem drv5091_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5091 (Function.update z (4 : Fin 8) t))
      (n6266 z) (z 4) :=
  update_mul_at z 4 n4998 n711 (n147 z) (n3833 z)
    (drv4998_4 z hz) (drv711_4 z hz)

theorem drv5091_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5091 (Function.update z (5 : Fin 8) t))
      (n6287 z) (z 5) :=
  update_mul_at z 5 n4998 n711 (n147 z) (n3863 z)
    (drv4998_5 z hz) (drv711_5 z hz)

theorem drv5091_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5091 (Function.update z (6 : Fin 8) t))
      (n6304 z) (z 6) :=
  update_mul_at z 6 n4998 n711 (n147 z) (n3868 z)
    (drv4998_6 z hz) (drv711_6 z hz)

theorem drv5091_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5091 (Function.update z (7 : Fin 8) t))
      (n6321 z) (z 7) :=
  update_mul_at z 7 n4998 n711 (n147 z) (n3873 z)
    (drv4998_7 z hz) (drv711_7 z hz)

theorem drv5092_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5092 (Function.update z (0 : Fin 8) t))
      (n6166 z) (z 0) :=
  (drv5090_0 z hz).add (drv5091_0 z hz)

theorem drv5092_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5092 (Function.update z (1 : Fin 8) t))
      (n6192 z) (z 1) :=
  (drv5090_1 z hz).add (drv5091_1 z hz)

theorem drv5092_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5092 (Function.update z (2 : Fin 8) t))
      (n6218 z) (z 2) :=
  (drv5090_2 z hz).add (drv5091_2 z hz)

theorem drv5092_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5092 (Function.update z (3 : Fin 8) t))
      (n6244 z) (z 3) :=
  (drv5090_3 z hz).add (drv5091_3 z hz)

theorem drv5092_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5092 (Function.update z (4 : Fin 8) t))
      (n6267 z) (z 4) :=
  (drv5090_4 z hz).add (drv5091_4 z hz)

theorem drv5092_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5092 (Function.update z (5 : Fin 8) t))
      (n6288 z) (z 5) :=
  (drv5090_5 z hz).add (drv5091_5 z hz)

theorem drv5092_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5092 (Function.update z (6 : Fin 8) t))
      (n6305 z) (z 6) :=
  (drv5090_6 z hz).add (drv5091_6 z hz)

theorem drv5092_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5092 (Function.update z (7 : Fin 8) t))
      (n6322 z) (z 7) :=
  (drv5090_7 z hz).add (drv5091_7 z hz)

theorem drv5093_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5093 (Function.update z (0 : Fin 8) t))
      (n6168 z) (z 0) :=
  update_mul_at z 0 n5020 n829 (n147 z) (n4040 z)
    (drv5020_0 z hz) (drv829_0 z hz)

theorem drv5093_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5093 (Function.update z (1 : Fin 8) t))
      (n6194 z) (z 1) :=
  update_mul_at z 1 n5020 n829 (n147 z) (n4130 z)
    (drv5020_1 z hz) (drv829_1 z hz)

theorem drv5093_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5093 (Function.update z (2 : Fin 8) t))
      (n6220 z) (z 2) :=
  update_mul_at z 2 n5020 n829 (n147 z) (n4222 z)
    (drv5020_2 z hz) (drv829_2 z hz)

theorem drv5093_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5093 (Function.update z (3 : Fin 8) t))
      (n6246 z) (z 3) :=
  update_mul_at z 3 n5020 n829 (n147 z) (n4396 z)
    (drv5020_3 z hz) (drv829_3 z hz)

theorem drv5093_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5093 (Function.update z (4 : Fin 8) t))
      (n6269 z) (z 4) :=
  update_mul_at z 4 n5020 n829 (n147 z) (n4485 z)
    (drv5020_4 z hz) (drv829_4 z hz)

theorem drv5093_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5093 (Function.update z (5 : Fin 8) t))
      (n6290 z) (z 5) :=
  update_mul_at z 5 n5020 n829 (n147 z) (n4518 z)
    (drv5020_5 z hz) (drv829_5 z hz)

theorem drv5093_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5093 (Function.update z (6 : Fin 8) t))
      (n6307 z) (z 6) :=
  update_mul_at z 6 n5020 n829 (n147 z) (n4523 z)
    (drv5020_6 z hz) (drv829_6 z hz)

theorem drv5093_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5093 (Function.update z (7 : Fin 8) t))
      (n6324 z) (z 7) :=
  update_mul_at z 7 n5020 n829 (n147 z) (n4528 z)
    (drv5020_7 z hz) (drv829_7 z hz)

theorem drv5094_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5094 (Function.update z (0 : Fin 8) t))
      (n6169 z) (z 0) :=
  (drv5092_0 z hz).add (drv5093_0 z hz)

theorem drv5094_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5094 (Function.update z (1 : Fin 8) t))
      (n6195 z) (z 1) :=
  (drv5092_1 z hz).add (drv5093_1 z hz)

theorem drv5094_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5094 (Function.update z (2 : Fin 8) t))
      (n6221 z) (z 2) :=
  (drv5092_2 z hz).add (drv5093_2 z hz)

theorem drv5094_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5094 (Function.update z (3 : Fin 8) t))
      (n6247 z) (z 3) :=
  (drv5092_3 z hz).add (drv5093_3 z hz)

theorem drv5094_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5094 (Function.update z (4 : Fin 8) t))
      (n6270 z) (z 4) :=
  (drv5092_4 z hz).add (drv5093_4 z hz)

theorem drv5094_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5094 (Function.update z (5 : Fin 8) t))
      (n6291 z) (z 5) :=
  (drv5092_5 z hz).add (drv5093_5 z hz)

theorem drv5094_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5094 (Function.update z (6 : Fin 8) t))
      (n6308 z) (z 6) :=
  (drv5092_6 z hz).add (drv5093_6 z hz)

theorem drv5094_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5094 (Function.update z (7 : Fin 8) t))
      (n6325 z) (z 7) :=
  (drv5092_7 z hz).add (drv5093_7 z hz)

theorem drv5095_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5095 (Function.update z (0 : Fin 8) t))
      (n6171 z) (z 0) :=
  update_mul_at z 0 n5041 n903 (n147 z) (n4631 z)
    (drv5041_0 z hz) (drv903_0 z hz)

theorem drv5095_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5095 (Function.update z (1 : Fin 8) t))
      (n6197 z) (z 1) :=
  update_mul_at z 1 n5041 n903 (n147 z) (n4680 z)
    (drv5041_1 z hz) (drv903_1 z hz)

theorem drv5095_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5095 (Function.update z (2 : Fin 8) t))
      (n6223 z) (z 2) :=
  update_mul_at z 2 n5041 n903 (n147 z) (n4729 z)
    (drv5041_2 z hz) (drv903_2 z hz)

theorem drv5095_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5095 (Function.update z (3 : Fin 8) t))
      (n6249 z) (z 3) :=
  update_mul_at z 3 n5041 n903 (n147 z) (n4801 z)
    (drv5041_3 z hz) (drv903_3 z hz)

theorem drv5095_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5095 (Function.update z (4 : Fin 8) t))
      (n6272 z) (z 4) :=
  update_mul_at z 4 n5041 n903 (n147 z) (n4906 z)
    (drv5041_4 z hz) (drv903_4 z hz)

theorem drv5095_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5095 (Function.update z (5 : Fin 8) t))
      (n6293 z) (z 5) :=
  update_mul_at z 5 n5041 n903 (n147 z) (n4936 z)
    (drv5041_5 z hz) (drv903_5 z hz)

theorem drv5095_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5095 (Function.update z (6 : Fin 8) t))
      (n6310 z) (z 6) :=
  update_mul_at z 6 n5041 n903 (n147 z) (n4941 z)
    (drv5041_6 z hz) (drv903_6 z hz)

theorem drv5095_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5095 (Function.update z (7 : Fin 8) t))
      (n6327 z) (z 7) :=
  update_mul_at z 7 n5041 n903 (n147 z) (n4946 z)
    (drv5041_7 z hz) (drv903_7 z hz)

theorem drv5096_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5096 (Function.update z (0 : Fin 8) t))
      (n6172 z) (z 0) :=
  (drv5094_0 z hz).add (drv5095_0 z hz)

theorem drv5096_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5096 (Function.update z (1 : Fin 8) t))
      (n6198 z) (z 1) :=
  (drv5094_1 z hz).add (drv5095_1 z hz)

theorem drv5096_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5096 (Function.update z (2 : Fin 8) t))
      (n6224 z) (z 2) :=
  (drv5094_2 z hz).add (drv5095_2 z hz)

theorem drv5096_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5096 (Function.update z (3 : Fin 8) t))
      (n6250 z) (z 3) :=
  (drv5094_3 z hz).add (drv5095_3 z hz)

theorem drv5096_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5096 (Function.update z (4 : Fin 8) t))
      (n6273 z) (z 4) :=
  (drv5094_4 z hz).add (drv5095_4 z hz)

theorem drv5096_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5096 (Function.update z (5 : Fin 8) t))
      (n6294 z) (z 5) :=
  (drv5094_5 z hz).add (drv5095_5 z hz)

theorem drv5096_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5096 (Function.update z (6 : Fin 8) t))
      (n6311 z) (z 6) :=
  (drv5094_6 z hz).add (drv5095_6 z hz)

theorem drv5096_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5096 (Function.update z (7 : Fin 8) t))
      (n6328 z) (z 7) :=
  (drv5094_7 z hz).add (drv5095_7 z hz)

theorem drv5097_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5097 (Function.update z (0 : Fin 8) t))
      (n6173 z) (z 0) :=
  (drv5096_0 z hz).neg

theorem drv5097_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5097 (Function.update z (1 : Fin 8) t))
      (n6199 z) (z 1) :=
  (drv5096_1 z hz).neg

theorem drv5097_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5097 (Function.update z (2 : Fin 8) t))
      (n6225 z) (z 2) :=
  (drv5096_2 z hz).neg

theorem drv5097_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5097 (Function.update z (3 : Fin 8) t))
      (n6251 z) (z 3) :=
  (drv5096_3 z hz).neg

theorem drv5097_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5097 (Function.update z (4 : Fin 8) t))
      (n6274 z) (z 4) :=
  (drv5096_4 z hz).neg

theorem drv5097_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5097 (Function.update z (5 : Fin 8) t))
      (n6295 z) (z 5) :=
  (drv5096_5 z hz).neg

theorem drv5097_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5097 (Function.update z (6 : Fin 8) t))
      (n6312 z) (z 6) :=
  (drv5096_6 z hz).neg

theorem drv5097_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5097 (Function.update z (7 : Fin 8) t))
      (n6329 z) (z 7) :=
  (drv5096_7 z hz).neg

theorem drv5098_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5098 (Function.update z (0 : Fin 8) t))
      (n6174 z) (z 0) :=
  (drv6_0 z hz).add (drv5097_0 z hz)

theorem drv5098_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5098 (Function.update z (1 : Fin 8) t))
      (n6200 z) (z 1) :=
  (drv6_1 z hz).add (drv5097_1 z hz)

theorem drv5098_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5098 (Function.update z (2 : Fin 8) t))
      (n6226 z) (z 2) :=
  (drv6_2 z hz).add (drv5097_2 z hz)

theorem drv5098_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5098 (Function.update z (3 : Fin 8) t))
      (n6252 z) (z 3) :=
  (drv6_3 z hz).add (drv5097_3 z hz)

theorem drv5098_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5098 (Function.update z (4 : Fin 8) t))
      (n6275 z) (z 4) :=
  (drv6_4 z hz).add (drv5097_4 z hz)

theorem drv5098_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5098 (Function.update z (5 : Fin 8) t))
      (n6296 z) (z 5) :=
  (drv6_5 z hz).add (drv5097_5 z hz)

theorem drv5098_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5098 (Function.update z (6 : Fin 8) t))
      (n6313 z) (z 6) :=
  (drv6_6 z hz).add (drv5097_6 z hz)

theorem drv5098_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5098 (Function.update z (7 : Fin 8) t))
      (n6330 z) (z 7) :=
  (drv6_7 z hz).add (drv5097_7 z hz)

end DiskCovering.N27.Root.CircuitDerivatives.Circuit
end

section
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Root.CircuitDerivatives.Circuit
open DiskCovering.N27.Root.Circuit (n1369 n146 n147 n1650 n1907 n2134 n2275 n2312 n2317 n2322 n244 n2535 n2756 n2921 n3022 n304 n3081 n3111 n3116 n3121 n3314 n3465 n3668 n3774 n3833 n3863 n3868 n3873 n4040 n4130 n418 n421 n4222 n4396 n4485 n4518 n4523 n4528 n4631 n4680 n4729 n4801 n489 n4906 n4936 n4941 n4946 n4953 n4978 n5001 n5023 n5044 n5064 n5084 n5099 n5100 n5101 n5102 n5103 n5104 n5105 n5106 n5107 n5108 n5109 n511 n5110 n5111 n5112 n5113 n5114 n5115 n5116 n5117 n572 n575 n618 n6332 n6333 n6335 n6336 n6338 n6339 n6341 n6342 n6344 n6345 n6347 n6348 n6350 n6351 n6353 n6354 n6355 n6356 n6358 n6359 n6361 n6362 n6364 n6365 n6367 n6368 n6370 n6371 n6373 n6374 n6376 n6377 n6379 n6380 n6381 n6382 n6384 n6385 n6387 n6388 n6390 n6391 n6393 n6394 n6396 n6397 n6399 n6400 n6402 n6403 n6405 n6406 n6407 n6408 n6410 n6411 n6413 n6414 n6416 n6417 n6419 n6420 n6422 n6423 n6425 n6426 n6428 n6429 n6431 n6432 n6433 n6434 n6436 n6437 n6439 n6440 n6442 n6443 n6445 n6446 n6448 n6449 n6451 n6452 n6454 n6455 n6456 n6457 n6458 n6460 n6461 n6463 n6464 n6466 n6467 n6469 n647 n6470 n6472 n6473 n6475 n6476 n6477 n6478 n6480 n6481 n6483 n6484 n6486 n6487 n6489 n6490 n6492 n6493 n6494 n6495 n6497 n6498 n6500 n6501 n6503 n6504 n6506 n6507 n6509 n6510 n6511 n6512 n708 n711 n716 n753 n77 n826 n829 n839 n900 n903 n917 n95)

theorem drv5099_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (0 : Fin 8) t))
      (n6332 z) (z 0) :=
  update_mul_at z 0 n5064 n77 (n147 z) (n244 z)
    (drv5064_0 z hz) (drv77_0 z hz)

theorem drv5099_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (1 : Fin 8) t))
      (n6358 z) (z 1) :=
  update_mul_at z 1 n5064 n77 (n147 z) (n489 z)
    (drv5064_1 z hz) (drv77_1 z hz)

theorem drv5099_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (2 : Fin 8) t))
      (n6384 z) (z 2) :=
  update_mul_at z 2 n5064 n77 (n147 z) (n618 z)
    (drv5064_2 z hz) (drv77_2 z hz)

theorem drv5099_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (3 : Fin 8) t))
      (n6410 z) (z 3) :=
  update_mul_at z 3 n5064 n77 (n147 z) (n716 z)
    (drv5064_3 z hz) (drv77_3 z hz)

theorem drv5099_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (4 : Fin 8) t))
      (n6410 z) (z 4) :=
  update_mul_at z 4 n5064 n77 (n147 z) (n716 z)
    (drv5064_4 z hz) (drv77_4 z hz)

theorem drv5099_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (5 : Fin 8) t))
      (n6410 z) (z 5) :=
  update_mul_at z 5 n5064 n77 (n147 z) (n716 z)
    (drv5064_5 z hz) (drv77_5 z hz)

theorem drv5099_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (6 : Fin 8) t))
      (n6410 z) (z 6) :=
  update_mul_at z 6 n5064 n77 (n147 z) (n716 z)
    (drv5064_6 z hz) (drv77_6 z hz)

theorem drv5099_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5099 (Function.update z (7 : Fin 8) t))
      (n6410 z) (z 7) :=
  update_mul_at z 7 n5064 n77 (n147 z) (n716 z)
    (drv5064_7 z hz) (drv77_7 z hz)

theorem drv5100_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (0 : Fin 8) t))
      (n6333 z) (z 0) :=
  (drv147_0 z hz).add (drv5099_0 z hz)

theorem drv5100_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (1 : Fin 8) t))
      (n6359 z) (z 1) :=
  (drv147_1 z hz).add (drv5099_1 z hz)

theorem drv5100_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (2 : Fin 8) t))
      (n6385 z) (z 2) :=
  (drv147_2 z hz).add (drv5099_2 z hz)

theorem drv5100_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (3 : Fin 8) t))
      (n6411 z) (z 3) :=
  (drv147_3 z hz).add (drv5099_3 z hz)

theorem drv5100_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (4 : Fin 8) t))
      (n6411 z) (z 4) :=
  (drv147_4 z hz).add (drv5099_4 z hz)

theorem drv5100_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (5 : Fin 8) t))
      (n6411 z) (z 5) :=
  (drv147_5 z hz).add (drv5099_5 z hz)

theorem drv5100_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (6 : Fin 8) t))
      (n6411 z) (z 6) :=
  (drv147_6 z hz).add (drv5099_6 z hz)

theorem drv5100_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5100 (Function.update z (7 : Fin 8) t))
      (n6411 z) (z 7) :=
  (drv147_7 z hz).add (drv5099_7 z hz)

theorem drv5101_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (0 : Fin 8) t))
      (n6335 z) (z 0) :=
  update_mul_at z 0 n5084 n95 (n147 z) (n304 z)
    (drv5084_0 z hz) (drv95_0 z hz)

theorem drv5101_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (1 : Fin 8) t))
      (n6361 z) (z 1) :=
  update_mul_at z 1 n5084 n95 (n147 z) (n511 z)
    (drv5084_1 z hz) (drv95_1 z hz)

theorem drv5101_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (2 : Fin 8) t))
      (n6387 z) (z 2) :=
  update_mul_at z 2 n5084 n95 (n147 z) (n647 z)
    (drv5084_2 z hz) (drv95_2 z hz)

theorem drv5101_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (3 : Fin 8) t))
      (n6413 z) (z 3) :=
  update_mul_at z 3 n5084 n95 (n147 z) (n753 z)
    (drv5084_3 z hz) (drv95_3 z hz)

theorem drv5101_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (4 : Fin 8) t))
      (n6436 z) (z 4) :=
  update_mul_at z 4 n5084 n95 (n147 z) (n839 z)
    (drv5084_4 z hz) (drv95_4 z hz)

theorem drv5101_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (5 : Fin 8) t))
      (n6361 z) (z 5) :=
  update_mul_at z 5 n5084 n95 (n147 z) (n511 z)
    (drv5084_5 z hz) (drv95_5 z hz)

theorem drv5101_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (6 : Fin 8) t))
      (n6361 z) (z 6) :=
  update_mul_at z 6 n5084 n95 (n147 z) (n511 z)
    (drv5084_6 z hz) (drv95_6 z hz)

theorem drv5101_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5101 (Function.update z (7 : Fin 8) t))
      (n6361 z) (z 7) :=
  update_mul_at z 7 n5084 n95 (n147 z) (n511 z)
    (drv5084_7 z hz) (drv95_7 z hz)

theorem drv5102_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (0 : Fin 8) t))
      (n6336 z) (z 0) :=
  (drv5100_0 z hz).add (drv5101_0 z hz)

theorem drv5102_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (1 : Fin 8) t))
      (n6362 z) (z 1) :=
  (drv5100_1 z hz).add (drv5101_1 z hz)

theorem drv5102_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (2 : Fin 8) t))
      (n6388 z) (z 2) :=
  (drv5100_2 z hz).add (drv5101_2 z hz)

theorem drv5102_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (3 : Fin 8) t))
      (n6414 z) (z 3) :=
  (drv5100_3 z hz).add (drv5101_3 z hz)

theorem drv5102_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (4 : Fin 8) t))
      (n6437 z) (z 4) :=
  (drv5100_4 z hz).add (drv5101_4 z hz)

theorem drv5102_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (5 : Fin 8) t))
      (n6458 z) (z 5) :=
  (drv5100_5 z hz).add (drv5101_5 z hz)

theorem drv5102_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (6 : Fin 8) t))
      (n6458 z) (z 6) :=
  (drv5100_6 z hz).add (drv5101_6 z hz)

theorem drv5102_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5102 (Function.update z (7 : Fin 8) t))
      (n6458 z) (z 7) :=
  (drv5100_7 z hz).add (drv5101_7 z hz)

theorem drv5103_0 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (0 : Fin 8) t))
      (n147 z) (z 0) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 0) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_1 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (1 : Fin 8) t))
      (n147 z) (z 1) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 1) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_2 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (2 : Fin 8) t))
      (n147 z) (z 2) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 2) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_3 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (3 : Fin 8) t))
      (n147 z) (z 3) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 3) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_4 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (4 : Fin 8) t))
      (n147 z) (z 4) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 4) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_5 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (5 : Fin 8) t))
      (n147 z) (z 5) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 5) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_6 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (6 : Fin 8) t))
      (n147 z) (z 6) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 6) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5103_7 (z : Vector) (_hz : InBox z) :
    HasDerivAt (fun t => n5103 (Function.update z (7 : Fin 8) t))
      (n147 z) (z 7) := by
  simpa only [n5103, n147, Rat.cast_zero] using
    hasDerivAt_const (z 7) (((8485944039669851 / 2500000000000000) : ℚ) : ℝ)

theorem drv5104_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (0 : Fin 8) t))
      (n6338 z) (z 0) :=
  update_mul_at z 0 n5103 n146 (n147 z) (n418 z)
    (drv5103_0 z hz) (drv146_0 z hz)

theorem drv5104_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (1 : Fin 8) t))
      (n6364 z) (z 1) :=
  update_mul_at z 1 n5103 n146 (n147 z) (n572 z)
    (drv5103_1 z hz) (drv146_1 z hz)

theorem drv5104_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (2 : Fin 8) t))
      (n6390 z) (z 2) :=
  update_mul_at z 2 n5103 n146 (n147 z) (n708 z)
    (drv5103_2 z hz) (drv146_2 z hz)

theorem drv5104_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (3 : Fin 8) t))
      (n6416 z) (z 3) :=
  update_mul_at z 3 n5103 n146 (n147 z) (n826 z)
    (drv5103_3 z hz) (drv146_3 z hz)

theorem drv5104_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (4 : Fin 8) t))
      (n6439 z) (z 4) :=
  update_mul_at z 4 n5103 n146 (n147 z) (n900 z)
    (drv5103_4 z hz) (drv146_4 z hz)

theorem drv5104_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (5 : Fin 8) t))
      (n6460 z) (z 5) :=
  update_mul_at z 5 n5103 n146 (n147 z) (n917 z)
    (drv5103_5 z hz) (drv146_5 z hz)

theorem drv5104_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (6 : Fin 8) t))
      (n6460 z) (z 6) :=
  update_mul_at z 6 n5103 n146 (n147 z) (n917 z)
    (drv5103_6 z hz) (drv146_6 z hz)

theorem drv5104_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5104 (Function.update z (7 : Fin 8) t))
      (n6460 z) (z 7) :=
  update_mul_at z 7 n5103 n146 (n147 z) (n917 z)
    (drv5103_7 z hz) (drv146_7 z hz)

theorem drv5105_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (0 : Fin 8) t))
      (n6339 z) (z 0) :=
  (drv5102_0 z hz).add (drv5104_0 z hz)

theorem drv5105_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (1 : Fin 8) t))
      (n6365 z) (z 1) :=
  (drv5102_1 z hz).add (drv5104_1 z hz)

theorem drv5105_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (2 : Fin 8) t))
      (n6391 z) (z 2) :=
  (drv5102_2 z hz).add (drv5104_2 z hz)

theorem drv5105_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (3 : Fin 8) t))
      (n6417 z) (z 3) :=
  (drv5102_3 z hz).add (drv5104_3 z hz)

theorem drv5105_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (4 : Fin 8) t))
      (n6440 z) (z 4) :=
  (drv5102_4 z hz).add (drv5104_4 z hz)

theorem drv5105_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (5 : Fin 8) t))
      (n6461 z) (z 5) :=
  (drv5102_5 z hz).add (drv5104_5 z hz)

theorem drv5105_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (6 : Fin 8) t))
      (n6461 z) (z 6) :=
  (drv5102_6 z hz).add (drv5104_6 z hz)

theorem drv5105_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5105 (Function.update z (7 : Fin 8) t))
      (n6461 z) (z 7) :=
  (drv5102_7 z hz).add (drv5104_7 z hz)

theorem drv5106_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (0 : Fin 8) t))
      (n6341 z) (z 0) :=
  update_mul_at z 0 n4953 n421 (n147 z) (n1369 z)
    (drv4953_0 z hz) (drv421_0 z hz)

theorem drv5106_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (1 : Fin 8) t))
      (n6367 z) (z 1) :=
  update_mul_at z 1 n4953 n421 (n147 z) (n1650 z)
    (drv4953_1 z hz) (drv421_1 z hz)

theorem drv5106_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (2 : Fin 8) t))
      (n6393 z) (z 2) :=
  update_mul_at z 2 n4953 n421 (n147 z) (n1907 z)
    (drv4953_2 z hz) (drv421_2 z hz)

theorem drv5106_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (3 : Fin 8) t))
      (n6419 z) (z 3) :=
  update_mul_at z 3 n4953 n421 (n147 z) (n2134 z)
    (drv4953_3 z hz) (drv421_3 z hz)

theorem drv5106_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (4 : Fin 8) t))
      (n6442 z) (z 4) :=
  update_mul_at z 4 n4953 n421 (n147 z) (n2275 z)
    (drv4953_4 z hz) (drv421_4 z hz)

theorem drv5106_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (5 : Fin 8) t))
      (n6463 z) (z 5) :=
  update_mul_at z 5 n4953 n421 (n147 z) (n2312 z)
    (drv4953_5 z hz) (drv421_5 z hz)

theorem drv5106_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (6 : Fin 8) t))
      (n6480 z) (z 6) :=
  update_mul_at z 6 n4953 n421 (n147 z) (n2317 z)
    (drv4953_6 z hz) (drv421_6 z hz)

theorem drv5106_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5106 (Function.update z (7 : Fin 8) t))
      (n6497 z) (z 7) :=
  update_mul_at z 7 n4953 n421 (n147 z) (n2322 z)
    (drv4953_7 z hz) (drv421_7 z hz)

theorem drv5107_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (0 : Fin 8) t))
      (n6342 z) (z 0) :=
  (drv5105_0 z hz).add (drv5106_0 z hz)

theorem drv5107_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (1 : Fin 8) t))
      (n6368 z) (z 1) :=
  (drv5105_1 z hz).add (drv5106_1 z hz)

theorem drv5107_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (2 : Fin 8) t))
      (n6394 z) (z 2) :=
  (drv5105_2 z hz).add (drv5106_2 z hz)

theorem drv5107_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (3 : Fin 8) t))
      (n6420 z) (z 3) :=
  (drv5105_3 z hz).add (drv5106_3 z hz)

theorem drv5107_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (4 : Fin 8) t))
      (n6443 z) (z 4) :=
  (drv5105_4 z hz).add (drv5106_4 z hz)

theorem drv5107_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (5 : Fin 8) t))
      (n6464 z) (z 5) :=
  (drv5105_5 z hz).add (drv5106_5 z hz)

theorem drv5107_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (6 : Fin 8) t))
      (n6481 z) (z 6) :=
  (drv5105_6 z hz).add (drv5106_6 z hz)

theorem drv5107_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5107 (Function.update z (7 : Fin 8) t))
      (n6498 z) (z 7) :=
  (drv5105_7 z hz).add (drv5106_7 z hz)

theorem drv5108_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (0 : Fin 8) t))
      (n6344 z) (z 0) :=
  update_mul_at z 0 n4978 n575 (n147 z) (n2535 z)
    (drv4978_0 z hz) (drv575_0 z hz)

theorem drv5108_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (1 : Fin 8) t))
      (n6370 z) (z 1) :=
  update_mul_at z 1 n4978 n575 (n147 z) (n2756 z)
    (drv4978_1 z hz) (drv575_1 z hz)

theorem drv5108_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (2 : Fin 8) t))
      (n6396 z) (z 2) :=
  update_mul_at z 2 n4978 n575 (n147 z) (n2921 z)
    (drv4978_2 z hz) (drv575_2 z hz)

theorem drv5108_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (3 : Fin 8) t))
      (n6422 z) (z 3) :=
  update_mul_at z 3 n4978 n575 (n147 z) (n3022 z)
    (drv4978_3 z hz) (drv575_3 z hz)

theorem drv5108_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (4 : Fin 8) t))
      (n6445 z) (z 4) :=
  update_mul_at z 4 n4978 n575 (n147 z) (n3081 z)
    (drv4978_4 z hz) (drv575_4 z hz)

theorem drv5108_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (5 : Fin 8) t))
      (n6466 z) (z 5) :=
  update_mul_at z 5 n4978 n575 (n147 z) (n3111 z)
    (drv4978_5 z hz) (drv575_5 z hz)

theorem drv5108_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (6 : Fin 8) t))
      (n6483 z) (z 6) :=
  update_mul_at z 6 n4978 n575 (n147 z) (n3116 z)
    (drv4978_6 z hz) (drv575_6 z hz)

theorem drv5108_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5108 (Function.update z (7 : Fin 8) t))
      (n6500 z) (z 7) :=
  update_mul_at z 7 n4978 n575 (n147 z) (n3121 z)
    (drv4978_7 z hz) (drv575_7 z hz)

theorem drv5109_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (0 : Fin 8) t))
      (n6345 z) (z 0) :=
  (drv5107_0 z hz).add (drv5108_0 z hz)

theorem drv5109_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (1 : Fin 8) t))
      (n6371 z) (z 1) :=
  (drv5107_1 z hz).add (drv5108_1 z hz)

theorem drv5109_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (2 : Fin 8) t))
      (n6397 z) (z 2) :=
  (drv5107_2 z hz).add (drv5108_2 z hz)

theorem drv5109_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (3 : Fin 8) t))
      (n6423 z) (z 3) :=
  (drv5107_3 z hz).add (drv5108_3 z hz)

theorem drv5109_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (4 : Fin 8) t))
      (n6446 z) (z 4) :=
  (drv5107_4 z hz).add (drv5108_4 z hz)

theorem drv5109_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (5 : Fin 8) t))
      (n6467 z) (z 5) :=
  (drv5107_5 z hz).add (drv5108_5 z hz)

theorem drv5109_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (6 : Fin 8) t))
      (n6484 z) (z 6) :=
  (drv5107_6 z hz).add (drv5108_6 z hz)

theorem drv5109_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5109 (Function.update z (7 : Fin 8) t))
      (n6501 z) (z 7) :=
  (drv5107_7 z hz).add (drv5108_7 z hz)

theorem drv5110_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (0 : Fin 8) t))
      (n6347 z) (z 0) :=
  update_mul_at z 0 n5001 n711 (n147 z) (n3314 z)
    (drv5001_0 z hz) (drv711_0 z hz)

theorem drv5110_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (1 : Fin 8) t))
      (n6373 z) (z 1) :=
  update_mul_at z 1 n5001 n711 (n147 z) (n3465 z)
    (drv5001_1 z hz) (drv711_1 z hz)

theorem drv5110_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (2 : Fin 8) t))
      (n6399 z) (z 2) :=
  update_mul_at z 2 n5001 n711 (n147 z) (n3668 z)
    (drv5001_2 z hz) (drv711_2 z hz)

theorem drv5110_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (3 : Fin 8) t))
      (n6425 z) (z 3) :=
  update_mul_at z 3 n5001 n711 (n147 z) (n3774 z)
    (drv5001_3 z hz) (drv711_3 z hz)

theorem drv5110_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (4 : Fin 8) t))
      (n6448 z) (z 4) :=
  update_mul_at z 4 n5001 n711 (n147 z) (n3833 z)
    (drv5001_4 z hz) (drv711_4 z hz)

theorem drv5110_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (5 : Fin 8) t))
      (n6469 z) (z 5) :=
  update_mul_at z 5 n5001 n711 (n147 z) (n3863 z)
    (drv5001_5 z hz) (drv711_5 z hz)

theorem drv5110_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (6 : Fin 8) t))
      (n6486 z) (z 6) :=
  update_mul_at z 6 n5001 n711 (n147 z) (n3868 z)
    (drv5001_6 z hz) (drv711_6 z hz)

theorem drv5110_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5110 (Function.update z (7 : Fin 8) t))
      (n6503 z) (z 7) :=
  update_mul_at z 7 n5001 n711 (n147 z) (n3873 z)
    (drv5001_7 z hz) (drv711_7 z hz)

theorem drv5111_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (0 : Fin 8) t))
      (n6348 z) (z 0) :=
  (drv5109_0 z hz).add (drv5110_0 z hz)

theorem drv5111_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (1 : Fin 8) t))
      (n6374 z) (z 1) :=
  (drv5109_1 z hz).add (drv5110_1 z hz)

theorem drv5111_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (2 : Fin 8) t))
      (n6400 z) (z 2) :=
  (drv5109_2 z hz).add (drv5110_2 z hz)

theorem drv5111_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (3 : Fin 8) t))
      (n6426 z) (z 3) :=
  (drv5109_3 z hz).add (drv5110_3 z hz)

theorem drv5111_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (4 : Fin 8) t))
      (n6449 z) (z 4) :=
  (drv5109_4 z hz).add (drv5110_4 z hz)

theorem drv5111_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (5 : Fin 8) t))
      (n6470 z) (z 5) :=
  (drv5109_5 z hz).add (drv5110_5 z hz)

theorem drv5111_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (6 : Fin 8) t))
      (n6487 z) (z 6) :=
  (drv5109_6 z hz).add (drv5110_6 z hz)

theorem drv5111_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5111 (Function.update z (7 : Fin 8) t))
      (n6504 z) (z 7) :=
  (drv5109_7 z hz).add (drv5110_7 z hz)

theorem drv5112_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (0 : Fin 8) t))
      (n6350 z) (z 0) :=
  update_mul_at z 0 n5023 n829 (n147 z) (n4040 z)
    (drv5023_0 z hz) (drv829_0 z hz)

theorem drv5112_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (1 : Fin 8) t))
      (n6376 z) (z 1) :=
  update_mul_at z 1 n5023 n829 (n147 z) (n4130 z)
    (drv5023_1 z hz) (drv829_1 z hz)

theorem drv5112_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (2 : Fin 8) t))
      (n6402 z) (z 2) :=
  update_mul_at z 2 n5023 n829 (n147 z) (n4222 z)
    (drv5023_2 z hz) (drv829_2 z hz)

theorem drv5112_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (3 : Fin 8) t))
      (n6428 z) (z 3) :=
  update_mul_at z 3 n5023 n829 (n147 z) (n4396 z)
    (drv5023_3 z hz) (drv829_3 z hz)

theorem drv5112_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (4 : Fin 8) t))
      (n6451 z) (z 4) :=
  update_mul_at z 4 n5023 n829 (n147 z) (n4485 z)
    (drv5023_4 z hz) (drv829_4 z hz)

theorem drv5112_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (5 : Fin 8) t))
      (n6472 z) (z 5) :=
  update_mul_at z 5 n5023 n829 (n147 z) (n4518 z)
    (drv5023_5 z hz) (drv829_5 z hz)

theorem drv5112_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (6 : Fin 8) t))
      (n6489 z) (z 6) :=
  update_mul_at z 6 n5023 n829 (n147 z) (n4523 z)
    (drv5023_6 z hz) (drv829_6 z hz)

theorem drv5112_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5112 (Function.update z (7 : Fin 8) t))
      (n6506 z) (z 7) :=
  update_mul_at z 7 n5023 n829 (n147 z) (n4528 z)
    (drv5023_7 z hz) (drv829_7 z hz)

theorem drv5113_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (0 : Fin 8) t))
      (n6351 z) (z 0) :=
  (drv5111_0 z hz).add (drv5112_0 z hz)

theorem drv5113_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (1 : Fin 8) t))
      (n6377 z) (z 1) :=
  (drv5111_1 z hz).add (drv5112_1 z hz)

theorem drv5113_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (2 : Fin 8) t))
      (n6403 z) (z 2) :=
  (drv5111_2 z hz).add (drv5112_2 z hz)

theorem drv5113_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (3 : Fin 8) t))
      (n6429 z) (z 3) :=
  (drv5111_3 z hz).add (drv5112_3 z hz)

theorem drv5113_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (4 : Fin 8) t))
      (n6452 z) (z 4) :=
  (drv5111_4 z hz).add (drv5112_4 z hz)

theorem drv5113_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (5 : Fin 8) t))
      (n6473 z) (z 5) :=
  (drv5111_5 z hz).add (drv5112_5 z hz)

theorem drv5113_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (6 : Fin 8) t))
      (n6490 z) (z 6) :=
  (drv5111_6 z hz).add (drv5112_6 z hz)

theorem drv5113_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5113 (Function.update z (7 : Fin 8) t))
      (n6507 z) (z 7) :=
  (drv5111_7 z hz).add (drv5112_7 z hz)

theorem drv5114_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (0 : Fin 8) t))
      (n6353 z) (z 0) :=
  update_mul_at z 0 n5044 n903 (n147 z) (n4631 z)
    (drv5044_0 z hz) (drv903_0 z hz)

theorem drv5114_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (1 : Fin 8) t))
      (n6379 z) (z 1) :=
  update_mul_at z 1 n5044 n903 (n147 z) (n4680 z)
    (drv5044_1 z hz) (drv903_1 z hz)

theorem drv5114_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (2 : Fin 8) t))
      (n6405 z) (z 2) :=
  update_mul_at z 2 n5044 n903 (n147 z) (n4729 z)
    (drv5044_2 z hz) (drv903_2 z hz)

theorem drv5114_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (3 : Fin 8) t))
      (n6431 z) (z 3) :=
  update_mul_at z 3 n5044 n903 (n147 z) (n4801 z)
    (drv5044_3 z hz) (drv903_3 z hz)

theorem drv5114_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (4 : Fin 8) t))
      (n6454 z) (z 4) :=
  update_mul_at z 4 n5044 n903 (n147 z) (n4906 z)
    (drv5044_4 z hz) (drv903_4 z hz)

theorem drv5114_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (5 : Fin 8) t))
      (n6475 z) (z 5) :=
  update_mul_at z 5 n5044 n903 (n147 z) (n4936 z)
    (drv5044_5 z hz) (drv903_5 z hz)

theorem drv5114_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (6 : Fin 8) t))
      (n6492 z) (z 6) :=
  update_mul_at z 6 n5044 n903 (n147 z) (n4941 z)
    (drv5044_6 z hz) (drv903_6 z hz)

theorem drv5114_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5114 (Function.update z (7 : Fin 8) t))
      (n6509 z) (z 7) :=
  update_mul_at z 7 n5044 n903 (n147 z) (n4946 z)
    (drv5044_7 z hz) (drv903_7 z hz)

theorem drv5115_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (0 : Fin 8) t))
      (n6354 z) (z 0) :=
  (drv5113_0 z hz).add (drv5114_0 z hz)

theorem drv5115_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (1 : Fin 8) t))
      (n6380 z) (z 1) :=
  (drv5113_1 z hz).add (drv5114_1 z hz)

theorem drv5115_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (2 : Fin 8) t))
      (n6406 z) (z 2) :=
  (drv5113_2 z hz).add (drv5114_2 z hz)

theorem drv5115_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (3 : Fin 8) t))
      (n6432 z) (z 3) :=
  (drv5113_3 z hz).add (drv5114_3 z hz)

theorem drv5115_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (4 : Fin 8) t))
      (n6455 z) (z 4) :=
  (drv5113_4 z hz).add (drv5114_4 z hz)

theorem drv5115_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (5 : Fin 8) t))
      (n6476 z) (z 5) :=
  (drv5113_5 z hz).add (drv5114_5 z hz)

theorem drv5115_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (6 : Fin 8) t))
      (n6493 z) (z 6) :=
  (drv5113_6 z hz).add (drv5114_6 z hz)

theorem drv5115_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5115 (Function.update z (7 : Fin 8) t))
      (n6510 z) (z 7) :=
  (drv5113_7 z hz).add (drv5114_7 z hz)

theorem drv5116_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (0 : Fin 8) t))
      (n6355 z) (z 0) :=
  (drv5115_0 z hz).neg

theorem drv5116_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (1 : Fin 8) t))
      (n6381 z) (z 1) :=
  (drv5115_1 z hz).neg

theorem drv5116_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (2 : Fin 8) t))
      (n6407 z) (z 2) :=
  (drv5115_2 z hz).neg

theorem drv5116_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (3 : Fin 8) t))
      (n6433 z) (z 3) :=
  (drv5115_3 z hz).neg

theorem drv5116_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (4 : Fin 8) t))
      (n6456 z) (z 4) :=
  (drv5115_4 z hz).neg

theorem drv5116_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (5 : Fin 8) t))
      (n6477 z) (z 5) :=
  (drv5115_5 z hz).neg

theorem drv5116_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (6 : Fin 8) t))
      (n6494 z) (z 6) :=
  (drv5115_6 z hz).neg

theorem drv5116_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5116 (Function.update z (7 : Fin 8) t))
      (n6511 z) (z 7) :=
  (drv5115_7 z hz).neg

theorem drv5117_0 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (0 : Fin 8) t))
      (n6356 z) (z 0) :=
  (drv7_0 z hz).add (drv5116_0 z hz)

theorem drv5117_1 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (1 : Fin 8) t))
      (n6382 z) (z 1) :=
  (drv7_1 z hz).add (drv5116_1 z hz)

theorem drv5117_2 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (2 : Fin 8) t))
      (n6408 z) (z 2) :=
  (drv7_2 z hz).add (drv5116_2 z hz)

theorem drv5117_3 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (3 : Fin 8) t))
      (n6434 z) (z 3) :=
  (drv7_3 z hz).add (drv5116_3 z hz)

theorem drv5117_4 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (4 : Fin 8) t))
      (n6457 z) (z 4) :=
  (drv7_4 z hz).add (drv5116_4 z hz)

theorem drv5117_5 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (5 : Fin 8) t))
      (n6478 z) (z 5) :=
  (drv7_5 z hz).add (drv5116_5 z hz)

theorem drv5117_6 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (6 : Fin 8) t))
      (n6495 z) (z 6) :=
  (drv7_6 z hz).add (drv5116_6 z hz)

theorem drv5117_7 (z : Vector) (hz : InBox z) :
    HasDerivAt (fun t => n5117 (Function.update z (7 : Fin 8) t))
      (n6512 z) (z 7) :=
  (drv7_7 z hz).add (drv5116_7 z hz)

end DiskCovering.N27.Root.CircuitDerivatives.Circuit
end
