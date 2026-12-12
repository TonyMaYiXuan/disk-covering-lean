module

public import DiskCovering.N29.Lower.B15.K11.ResponseBlocks.Block000
public import DiskCovering.N29.Lower.B15.K11.ResponseBlocks.Block001
public import DiskCovering.N29.Lower.B15.K11.ResponseBlocks.Block002
public import DiskCovering.N29.Lower.B15.K11.ResponseBlocks.Block003
public import DiskCovering.N29.Lower.B15.K11.ResponseBlocks.Block004

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
def payloadArr : Array DiskCovering.Exact.Certificate.CompactStream.Payload :=
  #[ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block000.payload_00,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block000.payload_01,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block000.payload_02,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block000.payload_03,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block001.payload_04,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block001.payload_05,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block001.payload_06,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block001.payload_07,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block002.payload_08,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block002.payload_09,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block002.payload_10,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block002.payload_11,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block003.payload_12,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block003.payload_13,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block003.payload_14,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block003.payload_15,
    ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block004.payload_16]
def payload (b : Page) : DiskCovering.Exact.Certificate.CompactStream.Payload := payloadArr[b.val]'b.isLt
theorem certified (b : Page) : blockPage (payload b) b = true := by
  fin_cases b
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block000.checked_00
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block000.checked_01
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block000.checked_02
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block000.checked_03
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block001.checked_04
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block001.checked_05
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block001.checked_06
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block001.checked_07
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block002.checked_08
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block002.checked_09
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block002.checked_10
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block002.checked_11
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block003.checked_12
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block003.checked_13
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block003.checked_14
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block003.checked_15
  · exact ResponseBlocks.Classification.OwnerAnnulus.Fifteen.Eleven.Responses.Block004.checked_16
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.Responses
