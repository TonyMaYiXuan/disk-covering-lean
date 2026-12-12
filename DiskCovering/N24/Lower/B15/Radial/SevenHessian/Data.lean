module

public import DiskCovering.N24.Lower.B15.Radial.SevenResponseData
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.N24.Lower.B15.Radial.SevenResponseData
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Radial.SevenHessian

def physicalCoefficients : Exact.Certificate.CompactStream.Payload := ⟨218, "0^8S*00IHpB?nnFXDBBo0AnLnAwqCu0M&*K*v#O6h0])w=:?K)lG:+#J2oYMcscmJ?ReKbUr]3Yerk.onxk2F&X5Zi0E1sJ8c@Yj/c#CHlfrg1AWIX^XdM8fNG#S-d~l3m3Tjknkn]a2[50je@[9jj0FPq.d:a@9)I5p78gT$XgGl$vW=#7zI6wtl2:!n*@Y*2b,w8G%;fyd(IIA7xjCoHeB3%R905u~iRgE#LBB/zF!k@CL9s]gYx&#eY4tL5*Yyb!_iixR$HU*;wFTTktUvx2D1hwOqL(Gkf7OKU@y5#Id2qb-CAX=)(ZKd=m$S61ToNAbB0u5Pa=+kLk2pBYp*.3@1[o];A:k__ii;xS.#-gF-C?(v(tK4_]@rgtw-P~Cd@xk*#aR5NmNgK).X&3-5)b/?%#w&m$B5+:*geo%+r(5J.qzB?eMu*1-D94xGXL.)fH0P-i)04h,zX!@[0zhEZ.xP).8c+kXRqo&fFl%M7xOid?2L4N4Grf5Qf4PJa[je6?V&yi];&6D89J2eFEhqc0l?X)mu9x3rS3rTNtpvGAO=ILgv)Oboz(J=37:TKGE&~RKprh!I!KecBz%XP0Jy#p%eEHeyrJp@l+]?+7?WAsKz/5a&g^(!y!vO_nxNb1x)Bs1Hy#zo&D,YkGaa8PF5#IntWS13H.^qOUX7G5x0mH"⟩
attribute [irreducible] physicalCoefficients
def sourceWords := physicalCoefficients.decode.getD #[]
theorem source_shape : sourceWords.size=218 := by native_decide

end DiskCovering.N24.Lower.B15.Radial.SevenHessian
