module

public import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.PathRows.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block006

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2977, r"00C1&0RR[F1q1?EMMen*LI5R0qJRKp]roy/7MZ_rHnn@!m#Ug-Q^1A6,0Wfkwfi/&(ec$u(lP.3uepc-)rlkk]6HGvZy*qY2phr#9.wH]#KQbQAP/Z,a*b_s-1Zy9FkY=.H-e;WfHhMPUaoPdU.&/RCU_CZtQhqW*Iuq&7+-78T7(5=uido_B_uFmkc5n2h)Bi@U$a-?-]i*_&izOr$ONl30#SxL:j5gLAl,-J0Q#@51!NNB[9TA#666DCs0ms~xj-&RoCKi+9bl0ugTw==8io4?&pqn^n!JRb[eEe/:m/I2@.&6fVF4G7WUWL2bU,6rA?/y%3v.K~h$aG2Ko2F:0J&Xg3zgP]nLtWFm-^Z^HE58z*R32Eo9Gg:w=f8!y/a;VQNSap1f;dn7Z*Fqt+s1qA&is.0$6_bAQI3wfh,]b2_BrF%?*t.Mg+4AfJ,1zOhA?J=(Ei?0]tTktRxH35GJGq0Vshk#9)-8Rl?AZo_s9p5e(=G-PR[70P.aM!R1#30FJupZAq;(lmnh%eRME3K$bwT3c9:j9)KS4-%!U;/wDOy3IK![k$lzTKo5A^4fH@Db:of!Ul0gctLFl:)qLPqTCbc6D?:G:Fs-0:0S3EYNCuj@fvpe-X^aHmw=I)B/sxCv0B2blNCg19MFA)YIS-D/M.MlLAR+SX0v^5K.UXuI1U@AeL*:^n,Cc_8hy.hnU5wD(*u((cN.a.O$@;2,A-hs*WH:i#Q2/rm5COGz02?0ja4l9*jw%YuKshzp1Cw2tK,dXng]*)_gVF=BqCh1O18rTHTBHP^a6n2k5CY^P/LI!q0UtH&@;pYq-zl6@231^0!I=daN85WjTn(iF0!r,#Q]K/ZGO;Iu5Nq]/hzAR@cnNFnHg~iXE~sJ[975@cAWuP$:K&xIQ$U!M7X6*1GJt$w?R$8ola2um5C/JSM*/NssNhAdwHyewP/IjDLbXSGtC)cN1#28uFuszcEalqH/zvN.W!lXw&8$Eg[G94fltSqR*0bpVOs60k1q]1c/@m.EoV!?;mbHij:Q:W@:PxLTB;].KsR%6q*3gfhz)LyvS?!GIt):.NU9]u++e8EUxIjOpgaJNXKojNL6X.^S5rx~07+ttPlmw&!UAUnbTf@kvyMf3bxCjF@fPgb/NC4iuK-I^]IMFMC0RNY9HE01TQ6M&m0L[xAQDLqkyPZnL;l%&(KqQO/iNwH[)L8eMaX63;DFF=FgdC]:-$a^hA?[KQfF(rk3338thg;h~96E,:f,d#b0v7kU5Wk]g]mej0x!_jnmqZ1t8b24f3ez$ZnjkG0AQqs.0b5.j6_8,ir=hEPXCp8V7IY,q3%LRt:yUsq;]YX+w15cvUCgWj+]6N5N.bzR%@bOtKnjK20H^He04"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Codec.decodeTickets payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.PathTicket.Ticket => xs.all (PathTicket.Ticket.test DiskCovering.N25.Lower.B15.NonWheel.PathRows.bank))) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.PathMaps.Block006
