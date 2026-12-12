module

public import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
public import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.Headers.Catalog
meta import DiskCovering.N25.Lower.B15.NonWheel.Maps.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block010

open _root_.DiskCovering
open DiskCovering.N25.Lower.B15.NonWheel.PriceModel

private def payload : Exact.Certificate.CompactStream.Payload := ⟨5412, r"2;0^:h6O65m.7BA(gy4X1OfmD2;z!SMMG5!Wl:-Nb7&g;:C=eB7jnlEE[[*)1+kHHjFk.SgC%1HXvtvF95Pxs7mSw/hMbp,A0vC3JV24,rNWRA6f#?FvReXU=oC9mCDz]N1eTP67X[$#2oXIEAdbLG;TK%Skz--1v11&^7-s(7m=y0p&I/[iylBBfTjJ;#5:H0r#DIn91ZEr,+iDR7g3[Hf10%*=5M4nT95[s.Mw:V.7Rx2$FYUfA:H~x=0Qf;/FA=RK[),]$-sNaqR3=Gm0i@l&Xnrj-U=&-pObo$(Ttq6+h$x5*(PX;_jSt1r%m,Q8#Xx,[0Qo?gfO&4*.)C/Hb=aF]f[&j3frx]E2)f)lAc_1Q9j~b96hKDfk#Q[8fm9+0MT[L$iXqm+eKavH8V;]HXhL1+-;9c)E*6Ug2qIScS?)S#k@bvL6j,zHqVY%y0+tso8_AG95QIR6-&FnAaKJtgB8kwzY7GGp0@eP23cbPwv4L#_8Ud4~Au)$:rQt9XEmNd#gd;y(EQuP3!$k[=hyqImJ[-RcLCPQ/hG1h@0uX=@QIGkvsC+zr1s)d#P#1-Aln&rt5iCLU31O5JU[[Mz)U,,=#0pLZQb9y/fk]Om1mc%arJ?E=6gbUVauJXh*)1]x!FHQc#v![#hzg)szMU5Z(B/tOg5rV1:CCoZxQD#7u0YnZ0?*:EN3B%TgfCiOFpvm]jUXR!(Y~A:69LDV1LiIi7vz(0LgsV=P%$.YVtUt&3@?ZDfr.#oLEOd&#t4LvfdEF4KEkzV6owFBARHkbw~eyXQUf_18i4_;uppo]xTl9=*t;cM=Lda]hJsO2grI@1q!P#^X@(1i9/q0wge%Gc#lny#G10GEK:+wcA^xUX4+IDd*0:LZzc4v@$R.EQ/m*FP.O7KIF,9Iza=%cCLB#^JEM)^U+ikp3j(G66$Q7;45DtU~-64*nU@48.iVz%Ea!@gkg9YO/h^~teuxY@;VcHvQhY:mq3~9j-Y@!lCh3anGfRuB[k5sb()nLM6/Iyjg3.kYDKtFA.7(4[DC0HTXlobITjk;hU%H$BpA=U^Bk-Ay*LK-2RBjol1A^:n/WT*=VjDIfcd.ayjP3[3)@:gWqgcb,W5L[%cCJ,Np0p.&k2#65kVFNSFT$t7ZjDzGxL[2w8w9rLJoHx5]5pxI&z]$bmkPC:NxKSBVoHx68FtD**=NgRmZx-$8phv6tf!Kp!=X-W?L(utKQyj(.:4+_Y)R9Rkw7^4r(6bO)9DxB@8%CcK0TknY5QGzA2@c.[mmuEK(B.=9=L2.h1c:o6jmU&421YZmw3nIcG(H/DMIHy32nm8SV3H6LzuGM=K@p[h5tIj:aS(eL[.uWcB0#!yt^*F72Vx-8my[x3To)49?~?Nb]ab7T5b+dX0@(1&&bEe^h@J*.u(/3CZgsLI;1P?83YC/sR8^h/JTMmsj=b@/kSB~k,2,fCBMb,H-pS1/0y/:tVhHFeM?SA9%&=-8V,qB2juN2)dWOgc-.Y4*@AG~y6f8:#2qlI0p%zfQsBBg6.b4LM-6RKgHpZB[&vtNBL.9l:t91:=(((jm-JKEJl2RCFm[NDq!7)XW1kivuh(ckp-#^ub4-&W~5CZ[jOL7F[iVVoTlL;R^+$EJQkV08Pr,q1)i*+rr$Tt:b0o+[d5K1G2Q&CaKXNp@C#5TqPjF2Fqjv@vy1[nEwiSTd4u;gV[;[YToo/4-!PBg:=XsF]mf&kT]ObYBX2OvZ^gKf/8M1h6uLMPCth.2F43P3[VNI4&B/;%2HCevvkL:9pqZKcQ#j/+Lgz%nk95K].Z(ow^lK3Hn;!&k1r1a$%OKscDyfcXJ]#cB*dBk?:kA0dON#*6q67AlC~SBOT&O-9WtfoMzXY(@!kJi/0]s3Y,2E-zfbg+N3IF@v5x?.b_zAJWqh8W,tsF*t_Z?tca=8UyPK9_G&/YJ.X.#cB*iI2M#qHNGL&yd#!kvVwqs)ogJ:hCO9a$z0Ja5SmdKg#[=,)zCnRqiVJ^rl.q!5a7SXFNz*Xu;UBVsDh/;3*-68XfGNhkPG5CT16GsFVUtk9QPq$lt4fr8m)r-kw%g*0/TM$6BJt?.B.rEu*fT[fdK%7/;o?guO+L11Ct[kfZ[zHfQ?Bx1rU^Jd^_EWwSXPKkQNwTU@T)/(PAL,K*Gs*0P4yh/!x:VOx3Ia3.CVr(=V)13i7y5m@!r^TqnqS3H60a?A0tO0AQeO[r$uLv7?9T%%H04IV!k-5_JD&nZdE+p#g,00m.eDL@C9-2,xmxL4aXK5fhY#IS9iG0sgy0R2m!UkX48Tvhe]IC@zLZ?fYk.Xz48t[-6uaWGrck4jbxeEOf;*jExod!Ei1mJr:0UAm^YlgQ80X]80okA?A2NO^^2L4w$$R,PaY_LrYBn6d+jvz!RJ_9][xgwdJ+9ZO2rQVMRzsD1gxeIci^I1.Xfoc@=pC]F2uA0Yrphk4~J4CC?&oDm,t*5O7o&Tx]ZEjSk^DA-3Uz3d?ioVKl&-4!_ViYS]xJL4IWpSV/;-ia^&b7#+nP9Z,mAj7;He3J]QnR1pyr#DNsyE):BPODz%p%sWPOD1u#5t%eB#[7h_U4K%ih3B(e=n2DAM?y!#u3XzT=3n3D@5CXw-l-?,Tduj.m4PgTpVMGi@qW,[!61j2W#Gr8:=3~;YA&F)U.Mx^8f:/TH31JBktPWc0SAWOi0MUSCr5HkxTs#]AqZ&#)9tbTwULzI^AfSkofv6y0lu*,V-?D^NM;iK3$$wjpc:$~G!]sp,Yj9%#AaFxW8la(OtH&ddhK[5?K:(5p!E#dr!JtD9IUb8lh!wjwki.HLO46bM7-*,#psaDr5Gq!,lw)7zu=w_%TBhR~R]u7DC*uePL4,!c0x.&.L@mx_Hc[OizYx2BD8fAOQ&cukEats(0ea*V&Y+?PzG]Yw/?$~SAsovU8*vai18Qx6u:n!&qFus+(FKwR1[wg6VnZ;!59=FP1JV7[.f7oSh.l!caO4Ofvs$25$)O*Gkc%)c2vZRT=kR[y)]0jJP#r-Rz-r~?AUeZ=),ZfqbrJ#+C:&xmwE@b?K:1Fc,5]O3IpqEuY5^IZ2Ibb+&V(*v2on%UK9ayl2h?G%=dSg^&JsicKQ@n*9x_xBEn*BLWE=0/fk_a+1tG+86Q6y[R/&3QV(P%DS51Urfq4KiX#snQa^zep50e800G"⟩

@[no_expose] def rows : List (Ticket 335) := DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Codec.decodeTickets 335 payload

theorem actual_check : ((fun xs : List (Ticket 335) => xs.all (PriceModel.Ticket.checked Headers.OldHeaders.bank))) (rows) = true := by
  change rows.all (PriceModel.Ticket.checked Headers.OldHeaders.bank) = true
  rw [← Headers.OldHeaders.checkTickets_eq]
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.Maps.OldMaps.Block010
