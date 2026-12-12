module

public import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
public import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit
meta import DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block003

open _root_.DiskCovering

private def payload : Exact.Certificate.CompactStream.Payload := ⟨7390, r"00C1&0RTDP1q1?EHDm^^F#uSE=BaXG#]Jxd*Pi*[ne&O[ab^IR[*UV.[u5M55FA5%hyo[0=o~)KfO!slmN=~C,?FkYmjH2Z4v:f/bdUjrkO8625Gg[.BY3/NMJd1cL/e/d?6BQ7Di3cgs1O+#/mRQXcAyzzyNiw;GZ15EK,;hIH_2[gujSpH5I1,X0?lH$$sicjItDa/p1whzrvpr3[K03UR$P@h:LJ4jzIn!*NeUBfYQPGd5REPZfmFgu-VDVn8sLYq&=)B~z^9~s*)U61pbV&iasZ:ML1A15ToiRR]H5agszE,34Qjw0urBJTTP#Av-8;GQzhKj.&OlU?Rq^%QMurds#aZL:g#7B=fPwkrCO]?]5&,Kz0w_Wq*~AYN2ss1*AuvH0Igd2L@.#[t2o$jiRdFB]2wf5YA/uy*.brV)rLSPl1(JvlaS/yEC-^cQ6%q=eR6t4~04_z[BD=7q]2JVd=f&2lkg5+oDgXrz2l.PEPedq308Ic0&Um:)ED9xtSxZ=XQxSoIGjzfmAdY8u0SDqB972%+2;is;tm?aQ#n?z,A,3_Y,.,ot99m2@qHP91JIa7Kc:/=92tp9T$ArRhpAp+579k8E3WO%FOkWW(Y^Tg?sf3t82Qq*Rq[(.ckul~GB;zGKgJpb05DLF80dkNThMPcTAfKLG1YSrbL@[QC8J_-HIR/104uFk]JR:SGF#s4t$v1NikphVr4Xd*bQh/JG5dVZMKn4&u&R)S(C.3b8AUq.73eZ7x3qb_]5C-)t0OFYe6);XdAaGO%4irI9ZO+^LLiiw8p!1yPb3z3$6?Mfd(h#]2fPtJLAqJ3v%m=rC,2;!aX%HMJO@:03Dgfe$lZ#NY3jl,K6DvJ&07JUqIK~2;3m8Te.Q*:(oQO[96],^8]lqFnLJF2#:]mt(BDOK?D?3e)8qm](x(mhwLqtYR2?r;@2zU^53HgviRuBST/)iHJAPy-y01lR#5Mlt(5b7aDb!cv/2a]C-pFm6i06+i)3n[G,V0NrQBqpM_5CAs1KtxmmqawAEfcT.k-~I^bfB,ycQ3F5-Nq#]NLzGdO4CzhKTab2=99pzW1Z/!S00GUS#+u+qdQ:hoKs8q34,*#nP(n;o)m/Tv2dcCK?+*fSOWEB3,v*&=#OM[8Op$gB94v+e:w;lC0npf,s2KveZbKRo[l]+GkQ6/wItxeSz(AmYFDo&Cglwb-91tW+g%D5(Rd+,K27t[y3~~e[BnVDl.^!(OA[eUOFA4#~=)EMBQdU-7-6bH,C.(JE6paEYfxl2nN4@9BKq~mtP:z+(#Z)3R05TO&Vg#tN.F2-xQVg?dXH.zhia9I5kX;jLr7%xjVGu+UClPC_9uYQ[Xy9lN4&%f;kOvWH0OFYq.#6?Q1kbn#RZyHn?;lI+f&*d]2waE*Awv,y=x(5^4(;7IoXo@Aga^+:58(vB00keS3]1c#+Y71I8o&Z_,l7ZO#7oYB3y6TL:~A3?K;nQ#3=peWa5_v!K(cb$hj=Y1EMW1dvb.nRJVh4!/4YoxmjXu+wY(@xAbfliiu6Mq=C85sQ43&!XLUfDN~j(SKEBXPK$hwu&-TaeJV7[D-JApUfe5t^fr[=TU-yuEhk1wyK,rG3.yH~pQVI+TKrk^?PUS(og!aZk5Qhjgw?Rs)olWRgm@.ASAXF&wisR[JzM!ut$^3=[NrdPtD~cHaK:-Wz%peBD@lx92D:bqf4a#8.0T2KkbSX5-5F;g?3rK:gZZE(kT2:9!api?3F&sYzKrM3RAtVtBssOHTb:MMTKq?cH3X?/^6-LXKtUwMhbOaj#,UFc+3KvKq)xb*t:cIpp3g7=)@fZCLYj/481jRBC05FKz7s4ZAp?(#%Vg$i1xythKdPT!5AW9HDgb+bU0wTBZydb)SCE#Wq!48xdPDwAGR[&J?1phFRBO,8-&.cWofB*$%kpgFczQ2OATni*vX+nOGguwU$Ho*We1w-/]Mg7qN6f^)gaF9b0D,3Z0K_h*V-Zq[%1B-0O0OHcfIxwRy00X"⟩

@[no_expose] def rows : List DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit.RowEntry := DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Codec.decodeRows payload

theorem actual_check : ((fun xs : List DiskCovering.N25.Lower.B15.NonWheel.FaceCircuit.RowEntry => xs.all FaceCircuit.RowEntry.checked)) (rows) = true := by
  native_decide

attribute [irreducible] payload rows

end DiskCovering.N25.Lower.B15.NonWheel.FaceCuts.Block003
