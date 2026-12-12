module

public import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
meta import DiskCovering.N30.Lower.B17.FullStars.Faces.FullFaceBankReader
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank5
def payload : Exact.Certificate.CompactStream.Payload:=⟨577, r"0RdA(2:/Aa9_*D[Rb(L[0surtpdT@&yVI:7CNBK^kF+7bKIQ%.0^/s1b5,(OyEomD6Jq9$K=y+=uj?JIbo90-=VByJS,5~f5P*oXlyCqc?!GLnC3?OIDgZ$h,T!D0pK)p^CW+g+t-7NdgaktH*6[E?*9Q5J%VxP9G?hat3dS8c(r5!j2ml[)A^%HUFoVJZp08nl+lH@:0D&5UEA$:zwBI!W:mIhEhy)hU$UJ%bi4z3T1];4o]X1wHX;r6!l:i^979Ii!g^)82&(D*u1Of~+07L*#iSQtZP[K?I*atSU03h++[vC_*NeT]?ese#.0t-:M4KDq_5~08X(P#)o5!_:axg77h5C_Fx0iXe7y:!9g,3;&0Z,~cFDgZ$,=Qff2FX&aByKQ:/Sp)(AcmPBI;n&a]&~%0%5Xt_5gUWyqOt%kDhNM4Ffy%HQ02V.2-2r/GJi;T?zP1tS1Q3?VKp@&KDB8CY/zj[7e.C#BJabeoU#p1VFB_K%2YQ3VA.$L=U+31ElK@Ik9%t0(uqZp!G*A^X78404B1E7Be3*O$aMMGG,K88f9FPPVLF7meYXXD4b7deXL18fWLL?E6?w-e[.@-#sc3K&=rmJH9gU6q~eJdjz9qJDdK^=#+g,KhyOacoD,k^eEv/xCtIXS)C03fiK,k^a&?c8@Y9C5MI03fiKXxb3mfdGMkAP5i!kO)MHfDT[HpJ[R02r,Bi7E3n(2qGXF&iIUo3?Ds$F)=[~O%*T*ta$*0d]*iGaq_VTC-.hW&jJXM]%@e+)]90Q1Q0U61:swO1Q8Gobp$bP1[*B2A5J5WCW=E=Bjvz;G5M_(QUKWelmLUgw_FI6DyDKctR;$l0tx2f(1^g;-9(H_POP_F0c%bmf]Q:0MA1@KrsL/srjofT2Jui;B:*6yslb5_LVnn-bWL[O0D~H9(ZC%5=+G6hfkED&vECFlu$ZZV5+wj2@~RfU9dHK64%GdkRKOt19qJDv&qG)ghZWj.Py!1HHUbeMp~Aj*b@P%Z1QLa57y$YJBmn^_H30~b$b%FjJ*]BO0S5Lb5FinT5Q!2%;Ni&3J*@y)p8GMF=7w;&8~[BF2#7H%:VRhgwlbnz+(J2nj]pJ.h(NFaex5)O0g*!Cw-W.SB:*6.xIjS;7oa;JbgW=WfI.B/2qHwOL1X;%4!^dQJ6r4VM2SEMaf3)0!O)M5O^_.bfB+z!gb2V1etH53=CK++yENmnPy!A~rUnrrUt[!@zE%]U2qsm,gh,VzsZ*JOxI0MOI*iekB2WSeR0s$W?6J4s=~-+s00/Hq0x$xE(!jzY)Xs)]eKOX80R+HG1PGBR$p&a0YlNIA7r2.IBubbB6U4y+D&:X?nAAe-C-.iE,2=1cf$hKp+]-w5xBLkrfTfkP1G#($-9(I3Oa~bCF/i0.f~XVd0ppVZUIY*#N5(;%=Ib7^KoDo#fOrcqhGhc;+;,Ael_jrypac@;+z/u_ggY;Ucdgo^AV$A"⟩
attribute [irreducible] payload
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checked : FullStars.Faces.FullFaceBankReader.accepts payload=true:=by
  unfold payload
  native_decide
def rows:=FullStars.Faces.FullFaceBankReader.certified payload checked
end DiskCovering.N30.Lower.B17.Curvature.Faces.CurvatureFaceBank5
