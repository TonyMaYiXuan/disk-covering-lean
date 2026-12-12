module

public import DiskCovering.N11.Lower.Residual.CertificateData.Block000
meta import DiskCovering.N11.Lower.Residual.CertificateData.Block000
public import DiskCovering.N11.Lower.Residual.CertificateData.Block001
meta import DiskCovering.N11.Lower.Residual.CertificateData.Block001
public import DiskCovering.N11.Lower.Residual.CertificateData.Block002
meta import DiskCovering.N11.Lower.Residual.CertificateData.Block002
public import DiskCovering.N11.Lower.Residual.CompactCertificate
meta import DiskCovering.N11.Lower.Residual.CompactCertificate

@[expose] public section

namespace DiskCovering.N11.Lower.Residual.ResidualCert
open CertificateData.ResidualCert (actual00 actual01 actual02 actual03 actual04 actual05 actual06 actual07 actual08 actual09 actual10 actual11 actual12 actual13 actual14 actual15 actual16 actual17 actual18 actual19 actual20 actual21 actual22 actual23 actual24 actual25 actual26 actual27 actual28 actual29 actual30 actual31 actual32 actual33 actual34 actual35 actual36 actual37 actual38 actual39 actual40 actual41 actual42 actual43 actual44 actual45 actual46 actual47 actual48 actual49 actual50 actual51 payload00 payload01 payload02 payload03 payload04 payload05 payload06 payload07 payload08 payload09 payload10 payload11 payload12 payload13 payload14 payload15 payload16 payload17 payload18 payload19 payload20 payload21 payload22 payload23 payload24 payload25 payload26 payload27 payload28 payload29 payload30 payload31 payload32 payload33 payload34 payload35 payload36 payload37 payload38 payload39 payload40 payload41 payload42 payload43 payload44 payload45 payload46 payload47 payload48 payload49 payload50 payload51 payload52Part0 payload52Part1)
open DiskCovering.Exact.Certificate.CompactStream

/-! The complete old residual data, encoded without dropping any
stress, tree node or refined leaf. This remains a separate input
from the current 51-slot compressed mathematical route. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def payload52 : Payload := ⟨210853, payload52Part0 ++ payload52Part1⟩
def actual52 : OrdinaryCertificate11 :=
  ordinaryCertificateFromCompact11 payload52

def actualResidualCertificate11 : ResidualCertificate11 :=
  ⟨#[actual00,actual01,actual02,actual03,actual04,actual05,actual06,actual07,actual08,actual09,actual10,actual11,actual12,actual13,actual14,actual15,actual16,actual17,actual18,actual19,actual20,actual21,actual22,actual23,actual24,actual25,actual26,actual27,actual28,actual29,actual30,actual31,actual32,actual33,actual34,actual35,actual36,actual37,actual38,actual39,actual40,actual41,actual42,actual43,actual44,actual45,actual46,actual47,actual48,actual49,actual50,actual51,actual52]⟩

theorem actualResidualData11_decoded :
    (#[payload00,payload01,payload02,payload03,payload04,payload05,payload06,payload07,payload08,payload09,payload10,payload11,payload12,payload13,payload14,payload15,payload16,payload17,payload18,payload19,payload20,payload21,payload22,payload23,payload24,payload25,payload26,payload27,payload28,payload29,payload30,payload31,payload32,payload33,payload34,payload35,payload36,payload37,payload38,payload39,payload40,payload41,payload42,payload43,payload44,payload45,payload46,payload47,payload48,payload49,payload50,payload51,payload52]).all
      (fun p => (parse p readOrdinaryCertificate11).isSome) = true := by
  native_decide

end DiskCovering.N11.Lower.Residual.ResidualCert
