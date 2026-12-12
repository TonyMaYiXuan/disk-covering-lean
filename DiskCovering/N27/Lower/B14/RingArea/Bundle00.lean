module

public import DiskCovering.N27.Lower.B14.Area.Geometry
public import DiskCovering.N27.Lower.B14.Area
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open DiskCovering.N27.Root (upperRadius)
open Geometry.Basic (length)

open Area.B14Part DiskCovering.N27.Lower.B14.Area

structure Pullback where
  reverse : Bool
  image : Array Nat
  deriving DecidableEq, Repr

def Pullback.label (f : Pullback) (i : Nat) : Nat := f.image[i]?.getD 0

def Pullback.edge (f : Pullback) (e : Nat × Nat) : Nat × Nat :=
  (f.label e.1, f.label e.2)

def Pullback.oriented (f : Pullback) (e : Nat × Nat) : Nat × Nat :=
  if f.reverse then (f.edge e).swap else f.edge e

/-- All rods are checked in their printed physical order. Each
polygon also carries its full directed edge multiset. -/
def Pullback.Binds (f : Pullback) (strip : Bool) (source target : List Nat) : Prop :=
  (∀ i ∈ List.range 14, f.label i < 14) ∧
  (∀ e ∈ rods strip source, e.1 < f.image.size ∧ e.2 < f.image.size ∧
    f.edge e ∈ rods false target) ∧
  ((cycleEdges 14 0).map f.oriented).Perm (cycleEdges 14 0) ∧
  (strip = true ∨ (source.length = target.length ∧
    ((cycleEdges source.length 28).map f.oriented).Perm (cycleEdges target.length 28)))

instance (f : Pullback) (strip : Bool) (s t : List Nat) : Decidable (f.Binds strip s t) := by
  unfold Pullback.Binds
  infer_instance

structure AreaMap where
  key : Fin 1463
  strip : Bool
  source : List Nat
  target : List Nat
  frame : Pullback
  deriving DecidableEq, Repr

end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
end

section
namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open Geometry.Basic (length sqNorm)

open Area.B14Part DiskCovering.N27.Lower.B14.Area

def fan (w : List Nat) (i : Nat) : List (List Nat) :=
  let o := (w.take i).sum
  let a := 28+i%w.length
  let b := 28+(i+1)%w.length
  [a,b,14+o%14] :: (List.range (w.getD i 0)).map fun j =>
    [b,14+(o+j)%14,14+(o+j+1)%14]

theorem faces_full (w : List Nat) :
    faces false w = (List.range w.length).flatMap (fan w) := by
  unfold faces fan
  simp

def anchors (i : Nat) : List (Nat × Nat) := [(i,14+i),(i,14+(i+1)%14)]

/-- The physical center and anchor slots precede the individual face
witness slots. -/
theorem in_range_of_face {w : List Nat} {f : List Nat} (hf : f ∈ faces false w)
    {v : Nat} (hv : v ∈ f) : v < 28+w.length := by
  rw [faces_full] at hf
  obtain ⟨i,hi,hf⟩ := List.mem_flatMap.mp hf
  have hi' := List.mem_range.mp hi
  have hw : 0 < w.length := by omega
  have ha := Nat.mod_lt i hw
  have hb := Nat.mod_lt (i+1) hw
  rcases List.mem_cons.mp hf with rfl | h
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    have ho := Nat.mod_lt (w.take i).sum (by decide : 0 < 14)
    omega
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    have h₁ := Nat.mod_lt ((w.take i).sum+j) (by decide : 0 < 14)
    have h₂ := Nat.mod_lt ((w.take i).sum+j+1) (by decide : 0 < 14)
    omega

def Ring (w : List Nat) (s : ℝ) (z : Nat → Point) : Prop :=
  (∀ i, i < 14 → sqNorm (z i) = 1) ∧
  (∀ i, i < 14 → ∀ e ∈ anchors i, sqDist (z e.1) (z e.2) ≤ s^2) ∧
  (∀ f ∈ faces false w, ∃ p : Point, ∀ v ∈ f, sqDist p (z v) ≤ s^2) ∧
  (polygon w.length 28 z ≤ ((24-w.length : Nat) : ℝ)*(triangleQ : ℝ)*s^2) ∧
  ((lowerQ : ℝ) ≤ polygon 14 0 z)

namespace Ring

variable {w : List Nat} {s : ℝ} {z : Nat → Point}

theorem unit (h : Ring w s z) : ∀ i, i < 14 → sqNorm (z i) = 1 :=
  h.1

theorem arms (h : Ring w s z) : ∀ i, i < 14 → ∀ e ∈ anchors i, sqDist (z e.1) (z e.2) ≤ s^2 :=
  h.2.1

theorem face (h : Ring w s z) : ∀ f ∈ faces false w, ∃ p : Point, ∀ v ∈ f, sqDist p (z v) ≤ s^2 :=
  h.2.2.1

theorem shell (h : Ring w s z) : polygon w.length 28 z ≤ ((24-w.length : Nat) : ℝ)*(triangleQ : ℝ)*s^2 :=
  h.2.2.2.1

theorem lower (h : Ring w s z) : (lowerQ : ℝ) ≤ polygon 14 0 z :=
  h.2.2.2.2

end Ring

end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
end

section
namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open Geometry.Basic (cross sqNorm)

open Area.B14Part DiskCovering.N27.Lower.B14.Area

def mapGood (m : AreaMap) : Bool :=
  decide ((m.key.val,m.strip,m.source) ∈ certified.val) &&
    decide (m.frame.Binds m.strip m.source m.target)

noncomputable section

def mirror (reverse : Bool) (p : Point) : Point :=
  if reverse then (p.1,-p.2) else p

def Pullback.place (f : Pullback) (z : Nat → Point) (i : Nat) : Point :=
  mirror f.reverse (z (f.label i))

theorem Pullback.unit (f : Pullback) (z : Nat → Point) (i : Nat) :
    sqNorm (f.place z i) = sqNorm (z (f.label i)) := by
  rcases f with ⟨r,image⟩
  cases r <;> simp [Pullback.place,mirror,sqNorm]

theorem Pullback.distance (f : Pullback) (z : Nat → Point) (e : Nat × Nat) :
    sqDist (f.place z e.1) (f.place z e.2) =
      sqDist (z (f.edge e).1) (z (f.edge e).2) := by
  rcases f with ⟨r,image⟩
  cases r <;> dsimp [Pullback.place,Pullback.edge,mirror,sqDist] ; ring

theorem Pullback.cross (f : Pullback) (z : Nat → Point) (e : Nat × Nat) :
    Geometry.Basic.cross (f.place z e.1) (f.place z e.2) =
      Geometry.Basic.cross (z (f.oriented e).1) (z (f.oriented e).2) := by
  rcases f with ⟨r,image⟩
  cases r <;> dsimp [Pullback.place,Pullback.edge,Pullback.oriented,mirror,Geometry.Basic.cross] ; ring

theorem Pullback.area (f : Pullback) (z : Nat → Point) {n s m t : Nat}
    (h : ((cycleEdges n s).map f.oriented).Perm (cycleEdges m t)) :
    polygon n s (f.place z) = polygon m t z := by
  unfold polygon
  apply congrArg (fun a : ℝ => a / 2)
  have hfun : (fun e : Nat × Nat => Geometry.Basic.cross (f.place z e.1) (f.place z e.2)) =
      (fun e : Nat × Nat => Geometry.Basic.cross (z e.1) (z e.2)) ∘ f.oriented :=
    funext (f.cross z)
  rw [hfun, ← List.map_map]
  exact (h.map (fun e : Nat × Nat => Geometry.Basic.cross (z e.1) (z e.2))).sum_eq

theorem transported (m : AreaMap) (hg : mapGood m = true) : Excluded false m.target := by
  obtain ⟨hk,hf⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hunit,hrods,harea,hshell⟩ := (of_decide_eq_true hf :
    m.frame.Binds m.strip m.source m.target)
  intro z s hs hu hq hr hS hl
  apply excludes m.key m.strip m.source (of_decide_eq_true hk) (m.frame.place z) s hs hu
  · intro i hi
    rw [Pullback.unit]
    exact hq _ (hunit i (List.mem_range.mpr hi))
  · intro e he
    rw [Pullback.distance]
    exact hr _ (hrods e he).2.2
  · intro hstrip
    rcases hshell with rem | ⟨hlen,hperm⟩
    · simp [hstrip] at rem
    · rw [m.frame.area z hperm,hlen]
      exact hS rfl
  · rw [m.frame.area z harea]
    exact hl

abbrev WordBlock := {words : List (List Nat) // ∀ w ∈ words, Excluded false w}

def wordBlock (rows : List AreaMap) (h : rows.all mapGood = true) : WordBlock :=
  ⟨rows.map AreaMap.target, by
    intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact transported r (List.all_eq_true.mp h r hr)⟩

def joinWordBlocks (blocks : List WordBlock) : WordBlock :=
  ⟨blocks.flatMap Subtype.val, by
    intro w hw
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp hw
    exact b.property w h⟩

end
end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
end

section
namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14.WordData

open DiskCovering.Exact.Certificate

abbrev Reader (α : Type) := CompactStream.Reader α

def readBool : Reader Bool := fun c => do
  let (x, c') ← CompactStream.readNat c
  if x ≤ 1 then some (x == 1, c') else none

def readAreaMap : Reader AreaMap := fun c => do
  let (key, c) ← CompactStream.readNat c
  if h : key < 1463 then
    let (strip, c) ← readBool c
    let (src, c) ← CompactStream.readList CompactStream.readNat c
    let (tgt, c) ← CompactStream.readList CompactStream.readNat c
    let (rev, c) ← readBool c
    let (img, c) ← CompactStream.readArray CompactStream.readNat c
    some (⟨⟨key, h⟩, strip, src, tgt, ⟨rev, img⟩⟩, c)
  else none

def decodeBlock (p : CompactStream.Payload) : List AreaMap :=
  (CompactStream.parse p (CompactStream.readList readAreaMap)).getD []

def payload0 : CompactStream.Payload := ⟨61478, r"00C1&00ZEr1@c5ERtg9Q0Cjd]e*jb/zjdFco~y#WxPUM#=2&dAUYpf/yw]%e;fWI/W$nEBi_QZ3x7z#PubuS1,wWe:zjwO#=-=v5+wngeKg.0-[#,z.oBBVi+z(kl/_.O0A1&$uHURXX0Q8@A?@U+wGWOqFd#^8Bx6mKA%/rQH[gs4Z83FE4c:(Z1YGMbb0fC.&eh2=4.9-XM$LoHle&@9e=qY*J9.zTZ/=33(y6yA.*jy[qeTBidw,^e!4]aY]Dn1Kv4y?$,KEOR90qH:Ui7,BHKssm*-t@LOxUJVhkiGZNa!1Hq2$~v/fo@2]/,30&)DLo?/^OZ[g]kfVuCPr:1_0nU1B?aIpCAGd[[]m(GL$dGd=(#YARw-,y=0^d]1XrrO^=QNSD+7N0qIfs/^DbiFg^Vpx=ZTv9;2IFJtAK~Ft$FxK5zl):Ib.n:WYD_T8FbR6YK,iLd@8b6A/fdVFTA9fITV~k?^+vnO$JHp#$mALK71J0AvJ5dRF/3(3kt6E8~3&wq_f]:5,8LhyogcM0Ex5$X-BDC&a.nsPx_hkXjjq3Ls!D&*#rT0;hCYukHN5k=JC.,.kPes$Ze[3gU4K5TTY/?X/9?S8&kD?Y6H5[Uyn=2#6Jdf*/TFVzSs3@N)/2Y(e2b7z9X3:H@%qkpLC_3a3CGhTtBNARdwr9+3.8ur5zP4=ia6L^#vzJ9&V5h;gO3g[+?:9+Ly$lLO_9aUOwGNPrQciO(?PeSmsYmZ8v@WDkJ;UZ9$rU:/aK%$RwfoC=m&C;N81*v]m=f+)ce%x7^VKoo#@:8LM+s3*loC&dBv&gEZN$N(#3pal;6yZ#y6fDyr5E13YGmpFgGCfWjl#i@t8@gE!lfxv6)0HXu&)?&cfEd%g[/kI=X)JKfIf?dKUj_ZV9j5S_t*I9r]=JJ3%=(1C4MU-Mo#7Y5PX%emT,)R!_3x.(MC14(+bOGrR0qGF3/=7bb6^L$4aU=HK/6HvwRubt7DU+eP!7:fBkW@6;qHubNRMa)%#K8C.E7zzePl.u(j&W]~6Y&Yq0YV4k:e2JWsKgB6GY~U_R(v2m&.b+K2wC$U8TRWila:kdgc@XbANK,lV2*PMDa1e!1qU&(!U4!4,/HD]J7$%JW,A~,VK4zGx!3$96t3I;@yuzy0#T%?o+5M*Z?)WSW]vUiA_9@782o=n=c=L7?:3eS#tEkb7$%$#8,y_Q)DA%P!UHzUAC;EIYci9@AfpTe=bC]%$Ooi/Ut~o2j6kiZ0q#g2Ujn?*HUi][1Kfxn;1&vXh;%+pJ~]yO@W.-W2c*K,q/w1Bkgv!GJ.mWMNfT;Z1FJ9(g:fozJcjf&1A[#3,rydS$w:k7:A.eAfKY+,BcdEhkN_zjo,!fC0Wm)ipRMc&:jVIppjrU;7DrhF0AvD$8BQM!AOjd?;dB!n29Qh-h:,))!UM)Yf)XSL0EQ2ZT;8aZjk;e.4,Y@u!U!J,/m,H2Lb(Cyh4q2_2Bt(L-Di7~kzfiCx-Oj~K:#CyfLAgBI*v@Gw2+nvO;4]+U.NP,uh8uhU9_DbfKWgMumCtLc;Spt9LU[QCIBX34,Ei4mP[,/2re524J;QtghKHA$/[So#12L:fKY+(zu-wz0,P1pxsVD7g3o*cKqx;%,&h=@i)s;8WCDZ]wf@MsKm@2f70iH871zJu3J[S^[~ta.q5[[Yf&hU80Ip-L-I7U8fKWgbzu*.jdejx#C=Zan0/X~:0/swo0YVC6^A1FA1j7^5bs@-nWCyLqS5jfpy#Wx/2!b#~oW8&!kQ^6d3J4u7]0Q,oB7(cOY6]]27ixeMN&yf6y^FGKBn%qF2gC!$;FG#wNDv4I5ZsHJ5RfAbpX/,b5&@9q0Hv[2f55C60yrzbb08ED5We?YfKb6rGr+n=vjm^6ey~mre-9BeC;Iqo=Eis_oE6Z&kO~MUPy7P83B;6-u4Dp+T?s)ZpnwU%z$/*mKvzir72*H[u22GsT[T@pAc9bVgbLyS0Ipa9!Cf/^0HA-g^G+DmoIqDj/0GTb/O6G2E@&_Z8sY%q&$/hkIuTE@r~_~*=gm^85X)/.a1V&r4~hZ%iGllof%)M6^L=ND@E7$O@&?-Y#CM4Sfyv+*@JQz)U:?^!3~R362tLj#v5:G[Es#Ej1n8*z@/r2T1K9ik]lEvss5b.@.!u1%T;=EHDK,%UW$/cAx/5V_ZUON;2iZ_2puH]Z-P;ReSSLing,:MHAP5+Kiqb#;K0yF.7GTYh.WRx9q]I]z3b(iz&:#Y0?r?k8Kq~bC;f?b206r)O[z8nOV0S%$[([7t.5.=a)Z6d@56bltbVNSN=e/uh2eJ48[+yIMP-Lo.fO279?w39Q0QlCS1VIS/PeZ6T@#t,exCg~Tc@tp[C!)H+0b&RAuEg]v!~n.$8*5&ZDN&l52gg%1A^MEAg9g^b?4t@MWWe^!?gl/@w/=fZP]dmxAD(~~6M%AX^DU+5SkJ5dHtQe:3MVX!1N0Kg$PrR3ECfIhB*lfe!Sz=q:ez$Q=G![b1LOt;J^X_uA]DN]AC3S%PJlinz&-[v*MMFgU:?^+@/vxs.aYD[%aJZZ-R^,506r!Mv;d4cLhe06Dv.yqsTdxEHv9ni1x.snHpm_:UcG=jKL9/.3&_9^.vkVFfLKB7E5W4+=dROl[JmE,h/3?okP~2F[(RMYuu#ean=TBuNgx2NN[Mwo0RRALkPB*[&-?75KmY,5&b;#6bT,fwCN8c)y@&%@We5Q3m3$=v3P)/.gZRI?*hy8t0)T)3lF.MZSO=;BfKtqbvdq@6qaae8(6*1zc!@u[NNwJ,=*!Ml5fa9M3s+zt*B~Dez#kC]xPfBcdj~#5kgjL892H;S+d[&0=ck2vu$*N?ZYn3I!Ub)E0)^Wv9^FC5/:,g!8XF470.DM_4WJ7M0Du4+U/qX$S)y&$.Qnr1AjyaQ5Cj+[.ZcTg)Cnm-W)fAeXadF$AOHeO0c~?O0I+_x001r8TVD7G0=d4)006gWH[QPuRYCwu4p~k@Xzi4DBCPO7kH[da5D8HbJPG#C8Iw7;pguz2O^v*d0rIej1o8+5!wlMA1LO!u=gO_t5kqtVENmF*k@ZD3uU@DNydoGNA@uL&2X27,4#0gPz&-[-J^Yj!F;T)y//1?cnEX2g75V[9gX]z1ARiGE@:f&6h.,W%@VfVwG9WyeQ)b]3A#Rj/J_3tU-y#VQZ~?fWA9*l8G6^9B?2G4~EKSFmFg;INKFHS+1;g]K2fzo#!8#=v#5ZEPf&l:w6/X-N1ke#(nN~!AiXeprZ*V~gAcVycC0IXLb&xv:fGk03SOF5Y5dl-JwR-GF05OR3rooXCBpX5l4/mI4d[K^JND$lrb/;4bd-ok+1L8q^MU3mvLYpI8L=iFe58eQLT7&LP.[u*r1luGBdS(aB)C1x]LhyioFQ6Y_AAlbb1n8Jteo~DqqCf-Nfr#u-f)PVjDAD&q=d4;~K=G73$PbTjtPnyKW_]4BKm.T+0J4Zs00NCvTV(hMEFc7c01I_2#MA,+J&B33QUxZkfEd6We;.(*;XYt*0:S@)00GTt$T[3#CTW)wFaa^OE$RXBL[#SkLglbi/gEWs5eL(7q0f-71R$RuXdL+wAbt:V;g$~aV0-SoAEXdMY,mf3-6M,]RRFRQ2mk:tfLm(#fGi*i000YigP$G(KrBF:KUf~b7T6_6&-?JjKmY/20?4[M0bu^X003LGw&Cy)ScA-q02b]43XlW.xPoHc?=5~AVM1xkVE]mc0GhM[:F?K$KotPC7VQ97umk[A6F3EjcKu*[73*M]VO]^kAOKBUTX??gEJ4@C01I_2![K1.Bp%0ZT89al!W8BwNKKdretLj:TtNUJEkyJoU~*y;fZzk,*kgi$fCyr8x7f!7ONaoEN4OZIOb:z_:,2$&gSg3Y#22Sn1i5GeqF?Neh*!2;$;C8s0b&E;4M]yD3;a__B8ZR!g$Ow[XvkL(*3YkC1ky+kAcPPc]RyOyAzaL~34OrD1_QK-CYR6B4#Wo_rqBh1080P~Ale8i=74s,IyMQXt3Vbo0Wbgw(K0(*kRR3rgGkgS1e*lV00L?LnFs((W9tHFAOdh^f$%?OyFinO=J0xT02PDk0QiM*0LvQp2Sx^h70f.De9RBB9_un_f%=No[+yILU@Qx#/u]2QQOzz70t6pr@/q2bK;wT*??.~Rxsjkj8v/Af0DMFql40(CmTRmR2rq,AAOZ*kMRG7fvLFUfz.kW/a10T)3K:Czd/PnVq!cn:3aB8z3v(d2WfYaN1yHB~GvE*ay2t[pE2Zg8EC$-GB*lfupdVNywqW#w3?F7,A#9O+AOcW6dgKG*/mX+G1L7fi-voF!]ae%nwuo0S=Porp03Q.r[-!Crp%^W?W(a?0RBVqya(jS$eUYvr5U*aqTpxfRD+K76gW1vi%o6~x!vt4;W(nd5=d3+0K=G733WNJ@g#MsGLF8((5TO7FS*QVJ=DKn6Bm&wSv-koN5C8yM6QzLgBqqWI)XKp2^Bw(.JUW.^Ad4U*nH=^^Kmf!K/GcM&LFuqR!3hEQaRu9efr1hcE0^#)*SHv=NrCVyi2jf.2F8TaEJ1o/08KW4K^lgnCW!]n1yDY)COhD,KD@[wkgj4Z1LlCMS0KAF[+yIKa4!jgx/-:J$S)cU0QlA/16@9fqwCC:(F*215O]0_x%dI[uwF=r[3.(NAb:zZLF*C#0W.@xW-WR%f[^_4Tig&r2q7?.1yNttb&x!XfGk03NC1Mi(1A.:uqKIyuE-7r8sZTkergE8-$VIdV1D2O]MZY?K9Q~.d@/y$L3Dlq7lc6glNnb;lK[,n1iyid3_lc(K/:v0I79%9!3z2b$Sd^5lLO#[8T_xkVO,5&QbYhNVxR;,z(4:EkPB$.&-?75KmY,5&~Br?Kn%.jGq?5.ROY_xC-;$FL-Xr~LfZ)]+5oWz2mk.*Qp^,^FxOdtAR=WiSh*oD4,8A@UI2VdfP6$Pd@*r;A5DFLK(TLdgWe)sd;Xq=q$+_7DbWBc5da~V]hxx71[$IboKhoV)^MB--R3dyfkP$,3gjToU)Bm4*wE+@K.#Wm/q&(P[~(01K:)Ut;EqLo1ONaQO(N(#2!J4g52J8h],8_t;7?~=Z2(xo1ONaw0JfO;09Zf-000*4wwn9^w%NBJ,GB/NfPer3oEFocpbHSEfB*vB7SrE/3kU+B00P~h)E^I/MAqaMZjc3:z(4:20#sC?=@n.!z.kSfJ^Y0d=EyH;g~)A;5rr4?h%+2D6#y)u0ssIbfLl@2fGi,O000Yik#rsc0ER%Ojf5H?NDsmVH_wK)0EP]fvuFaw-2-12xCOOGS?-fc02b(gPpAX]uCxHA-G7*@]4d1&&Hr$~ukL:LU(OWjp3nt^z(4:3Pz!3$&-?76KmY,53u?Dc%7IIA0Jl&A#b6)+.N+&+OrJj4#269?FTRO1mGLIe(M:s=F[xoD5E00Lhek;2tqJB@34$rKf$.6F9_x(0h!&q.(l[M4[T+Qm=B[u%Ja[4+b?,Ab0r3(3i3!2*A7[)+Bo9Z_g;@+3d$j/giUZk*39~_l43Y!!PUT%/0SrBk[!cwYiWy7TkGc:bUe04HdJa5XP2eSL!9yWj4_uRZ?n!*/Gg/jgAa*k@v?Ib&egXgh1b^yvc7QA(0ssIDrjc^WA?=g92ra:M38=O/e7D.HB!DbHT7RlKRoh[D&-?75KmY[mmSifx/$gy^V,mNBHA&(Cv4QhMKpzqa9_x:z5eO$Bq#s_(?#J&Y65.7lb;hGT!1y9)0Z3H=uz~[_qLC5+hB5;KYAF#Q2%^7Q)_hvsCI]gc34MV:3K/jy/oa77Y]1~q!Cgfq2SG:z$KW6U3J3+Yw[c-w-2-113TRRx/tKcV#LXLmtP=fdFl;?B!3rP(8#KTyegXgh0)Sgyc7QA(0ssIDkXv7V7Cf;B00p^hus-C+Ax_6h1,n2NzX1RM13)dXyFeBY0RR96$Stuy3pk0b00P_0sYif,XNUx,qB2DL5lsO3djNby+acgPZ^e(;IBFvdp=@CdBNYHFegXgh2!LB-c7QA(0ssIDrjc^WA?=g91&xFnYDf:lmRI!xL0+~Em.606KmY;~3vAE81%v;*00C~$Z12E8V9Rm~w=;Dg-2-11/LNQhXadABAOHZj1,6&q0:S]u006gWwx]4A5jD95TciLd=DKn1gaX=Jv-kod5C8yMg4.*84g%d/fVM~hWrM4KL0Cj2K6!vyFPs!w?ccaIXGVerDS];Q[Tt)jzn%ZzIj~bUS?%+,2mk.6L2bGCS%e9002b+h32X!aSs?QgN@aXy-3~h?nZ5V]=K:$E3WazCz(D]6atm$[0Zt%G006g0w,;^b!YYUb0JmrYC*U9ey150nkOCY9WB&ncoC=?AaK54,3fyIM7oP$0IRN-G0QiX-fCyZ+),/f/5LMjY5Csr/6;-GyTLAz7U/p(u(ev%ryq[d*o83*q1-7D,0I3f_*b%=B@ryRH0yC$mBsRq6BcuAku;J%b0cHqQ00AVX+pF*pVE@~Y09&*Hv+xiAqTGVp)c~:;2mk-r!EN360I:iO001r8ZQ/L[uz)fF04:=8.=g8y2%14]Ez$tAcnAOhfJ%y#T+z08Q!qYkz#kC/WIP96]b6z&twdqz#0Z8DihveS0RR9IgTx72*KV/?[aAZI9r.?%N2~XJ$MkG~j*(*=A?=g9EA4~]NJtODN4NC;t%,ILY)i001OO6CExtbi3u?7aw;qQa-2-11xdpe?0c9?$003L4+w.=cVk/XE09&*H[^uC^03,t2TeJaTa1a0hZb5AT09nLM000*0V&%jH+dRM^fl-gH$~VzI5E9RimP7%Kngsd)349v^U:0yt000j.7SKll3kU(A00P~hXfuF,HEVJUw=d/e-2-11?McwCv-ks35C8yM0c]F!-1.DN00p[g(8mD-MAqaMZjc3:z(4:2s0Fk+Xad44AOHZjrRYsy1pxp+.DNp1I%6d)Ml/9N00KP@5&8gxN8^!I5NV~R+_RM,rZ7b_V_SVqfDed.d[Lo1L;Imjygh(;AiF-R)$RfD0DMSJZo#,cfcqjx-Su]j#7p)C3&Y;C@zl7E4~YrM*cXSeJ^quEFgiW_//1?ch&;+5)cOSI&.DiDY_?y0Tua14H#d!8n3)0d:MszXLT$uBgaAeda0;Q+fB,h,3uu#o1%v:Q00C~$#3R5!cGMKi&qF;qkh+X^Ln]Q,7BE3o)*uo.*hx[GVE[3&0VT8nvak:UwFOi@;jRFgCFC)qI6+C[62bxVS709zARiG69_x=Jv.v3I&tT[xm:&rC-He3uu;4_]aN!XEhBO3MXATh]HQP[/1#N;FhD-B@0/-@z1q@%UHWXRuTM#xhKo$=;001=]7SV;R3kWD600P~hILCm11Q-oyZVRChNLLU,MxL,uVD=0y8#aI_jsgGx0YELIyFeBY0RR96.QCEA1&e_~00C~ew1L1t!T?T@kOiDAKmY,51+.C40:Uha006gW+DPCah;;AjEz$t9cnAOhfJ%y#Qct#cKx_!dn[AU5lRaTl0q~)+Hf-b^90ULWpnzLSc7QA(0ssID1d%l!9=(_)eh=5hs1s5?*fvt9Lal]*N&rc)OCRty)!Tquhy^b)KmY,53S@&0/BjHzg*sgN0b&3]005[7Z7??Uu!Rx.04:=8nK%dlmbW0bbpR_.0ssID61Z(v8f~6H$Pr!Uf=M5*fPBvd2gE[g#6)G,jd8#Suh0j;4_c#KiQ~X850DRtfP73_d@+#%dL4RzsS*1SqP.oofGj^O72#!Mc!Ds&e9*G8v_;A2,5q+1S*%Nt5I$&Gp@2!Lx^%&-2!QBlWfYKr1YM]BHgFICfD!;1E!qIEcnAOhf^/bsdlM62D[kaXNCLzN9][*&CBzW[hqwr$CD2JzF2NqQC8Pmia1a0if&pzh+5oVE2mk-rUIqks8pHyELcYO!c/!W/05b-40;rVj00Fa1+I,+3VE@~Y09&*HKyVNMHEuy^:i_5a1ONaQa9dEEfGk3u000YiEvSwH77znK00p~1)Mo(zMAqaMZjc3:z(4:20#sC?(tWeUAbQZsn[AU5q&-C$Tc)A11(+d300U-AwJE;r!U@ll0JmrYQQ#l^gbHaB2ew23AA_1V:IBq~whfgroFPG817;?7Ilw:wUAP6cfLZ_.000)~TT~nbQpa161,gJ1CjkHe$D9@[,JlB)fPer35DRLf&-?76KmY,51+[hgClNKd09&L0Sa1*kh(ZBvE!qIE*a!dsSWLF2Nq^??R,a3C8na,grnCWLa1a0hZb5BafLVok000*0gb8c_bx9serdOX!JQeG30,-@3a1cNNZb5Be0FA?6^A4kkL-~8xv-koi5C8yMy(.],)QGMEnJ*kMk-sSyGz1By1%wZT00L?zwVA*[!T@iR0JmrYVc-MDVDLB(8R^08u@*wI9.i2.:^ohiS-7.[05)lWTATy[AOe6_3wD4kjsgGxEyyjcPzxb)fB*vB3u^+L1&9ES00C~$wZXtZ!Yqgd0JmrY.lrCxn%sigm-oDzqyGVH!~#=QVvUWnNSK6cg,UIRhRW#mL/Q(/paqm6KmY;~1,040a9as:02b(%UK^7.APRt63wD4kP67Y[t-j8_Knp1LfB*vB3v1(m1&DhN00C~$wfVq6!T;AG0JmrY0N=_1n%sihm-oDz3I73XAqWMww[c-w-2-11+XCAN1&D6W00C~$wi&/c!T=Lm0JmrY5a1vHdfbBB(*Uyz2mk-r-I@p$g_6@oEz$t9I0yg$uK:2j3h)bHf&c:D3v6;M1%yIS00C~$wn4x?5Ck?[fGps)000Ygb,K0!&#eF]1Ok&sm76jKYtkUVgUz[O*UY+zW/Z~k#2#e^kOiO.KmY/o1,4PZ0;s![006g8+brN9VE[lo09&*Hm~apPGp&Jbv-krj5C8yM0d1Oa0I+~6001r8kh0hab&v#_Dun3$fS,;FGdSP~Cxp9&6x2(&&H=Mku0SobyFeBZ0RR96+!opgg4jS1Ez$t9cnAOhVP0iiY=R@=8Mzylom+!%W;&GZNg3h*C6JU402%~3%^&MED1aOUke;6%gYy9:%n]BSMTCP$0D$G8vWp1.02YQq]iFcFkOsiI48UJKXumrW0B^O-G5Khm3FQOx?F#vBz$E^!&34cf2P(6DO^mp+X&*p2AcSD$7JyGy01jFp+Gha(2v+14Zm.Q8z(4:21o%LfpddtmI8!wbKo%gJ000VW7TTu)3kU)r00P~hZDW9dj1,Iu0dCL*xxhdGrMU&RKmaxyE&c,8fI-ZpA4JlL:u]!QUI9E608;9G**FLQKoJ187VQ97JOls$Kp[qfyNHMYnr$Am7y:ImpcX(zEC30rwqT^Knx!Obpl$:TAh-I%iH/c,ZJ#jpRoh[C&-?75KmY[i;68)/D9nHyCQnDm=.=?_Hg@[+pp=rpA@3vAxO~9zVqHVUv-um&0C::/,8cvUAh#g4ECB^HCBML1F,txW.K@qv0L~Q6Qa~q!]sl205DRVd&-?7jKmY,51,AjfwjlU6bigdY0ssIDI4!tNKo%gb000HM7TiYx3kX)A00P~hidcYvXcz.w1_udWk^KaemcS1J5Kpj_6A/&(9!=jnRzQMk3Uz/@Lx6;/0FVoAZqNmUz(4:2wgtB,m/;lb0dANDF~C3o7U%[Hw=d/iU;2bhIGMH$kSLh^fW;oe[apmP2xxaPg+AS805$_p0ERF]iL(It3y/;qU/N7^2r(Ed4.H]Ahs&TZfP6x=j//jp06ruK6BD(*2ZmrDbYee*CgeCE!0]y#9#Bq.!.@XJBm.zDgr7nH4Pw9rLBK!&07wP5w[c-wfFJ+:kO3;[m4WPSARwiFM2R2?bPz?+MG&rKO6fgdc!1/B)c~?u2mk.*0JiEl09Zjm000*49E/DA#4DI7I;q=hAObK/fGpsQ000wIExQf?77zhI00p~1,KPNn2m+iIKo)RY000HL7Tw1I3kU(A00P~hZu5YEi~!0DKno_:fB*vB3vUB_1%v;*00C~$w~4;&!Ctlnm.60IKmY,51,FsF0:S[=006gW+sxn~VE^KtNCM6aAOHZjI5(l,AQm71hpacE0T3ph7I9Jt012v~,lqWo5CI$(0?OhsV_O7Fe=Y8)LAYCl=D^E^1p^tc5DNuzbJhxx4nz_A3m]Dp00h,/Z,an.gcJ_90dCL*djLQH+aXU@$;F5y0EP*t1)vdv00L=^x6!~r!T/_*0JmrY;BE~(4:N+:TeJaUa1a0h8Ubzi+5oVC2mk-rptk)uf]-R@E!qIEI0yg$48XSjvjW(F04:u1^2PN$tG58Q5DP#pfB*vBwm;6C*hD1Y(g3r92mk-r3uFiQ1%v;*00C~$AYZ?h3WH!.TeJaV=DKn192UqQpbHQJfB*vBwn0CDn1ZB$+5oVE2mk-r3uG7g1%v/l00C~$Am6_1Km:4G3wD4k]sI61T7uaJ%nM-J0Jl&AkKiBx;Z7RN0;,R-006f]ke_cnffG0@1,gJ1e*pjh5&:+5+5oVC2mk-r3uG@&Y(Y;L:3~?*1ONaQ1+p3ZM92w)Zm.QAz(4:2KwBZdL2Nba7V3am[~(01$OW.-Xad3jAOHZjEs+1.S1;Wx1Tzb8egfHm"⟩
def payload1 : CompactStream.Payload := ⟨61940, r"00C1&00ZOn1q1:CRSF3P0EK9E]]U1WeEqLX@iw?]*nn8aKiBoYe?2fH]olj+IzLzJ?Y!-1^EK,GyZ#?Y]-&3bC-7k8]2$[~.Nsg%AC:u?^KFYY=&8_:U+Mneec$2!U?*=#77#l_G6mN@A3wl3]y*3q,~9jA]4c/&B?+.W(ERU+Z[A!S]jb:l-QjC1Z]+;j]-%l%yMmeQje%@uI4y(^0?KkRD_aCi0H7Ap,JlByfPer36c*7tE!~J!ZlDF2z(4:2&.kj#paq-QKmY,53uvvt;#L:LR07HtAOHZj1+,e/0;ZcZ006gCv^ivK!~jPH0JmrYV&EVE6+-EIV+FTp09&j9/&%p~J$U=hGsFS^H.fSp4.GCL]=;5pGBTs%Abx[uBs=Yr1bx6i03VbDACv;KlLQAK1Ovi7$Ty+!$].1o2m~lUerq5/u0~8CM)m/b573O[]D:ep,*Nl?:=StS*g)s6uwINmdI$FppOqj4kq4H*eIKA7IRN~i2K.-Hqo5u(p;wIy/wDI$7a-%deug9).pT9WMghPFkGLP=1M,6alMA!t@uXKhhzw0%APFddIX*xHk=vtsaA-[Xg&.-#OhQ3EDEtACLI==y%A8BR67OIi.OA_g1M+_;=;e1E2b0@n@JTwfJ&f=W41YjB0PkTk.U].SksqKZeIKA7IRN~i2K.-H2SyY2%^wVO56=~JL/ex/2s-CQLKn]k0De;3=;rLTggdMk7$AX4=KAzaKn#G47,es)!x8:?C,_e6Wtj5)2k2CUf*/TLgA&]r@TUtP1i.@t#&1X^bZQr6!H^wYE3E)9?MH0@$QQt@4MVaGAF/;ZrAsH*];eu04ipsLlr07CKoH0grNAu&SS19,gX01Hh:/1#1^je.04=Xc4*)+RKtCcDKO[UyA]ef~U!MR!kqif*!k:U2?#J?c9zyVOroq$?CI^rw2o69$J%Ya[03$-Bo_)OC0Q]*O!=n]8AOZz#!9Ov[KOsN8F#A719o7r?LG.ZDtVw[iae@0?YZ9:p6o7uzxG=AkDFsL/1p)/QMz2?Y0Y?r$Fv6Zd0M.1CM(zR,AOw(K3,,V-76K3eKvqKpItBd41pJu58UK0ffPxS;ul8UVeh]KgZ^=;a5zFNMfB=V_02G3dKme9e4As~O@t_73=Jo(QLMP*WV(MOnVkW;!+Fq,DzuI22AO=GnGjJcGcmeql0r;QP[4GT#7NhO~cBDs$/6*,GRuicSD:K2!-XjOY]8VtyqJ(:iSll.@1i/6xC,/B1QVD@h-*Q:s-s)lX0^Ef300!f1H3xtpxc!&~76OCDhM:4)]s5Z+5:jTRu!sT,p!YZh@38w$A5JBRve*U-z(N27QVZz)*aiduLI44N3+V-GfMdAyAOIKbhbrs=ix5BwkvUUX9-4v(A?-:EKqL@sDP&;?[s1uXo?U_]dBFr/Gbe$9V19++nC5eb1NC7T1!NFS!x,9Y1M~/J[5,.%5lD6cEp8c!k@aOZpWgs~zakibA@vX=2adr1uK.4]06!upKOzthF;~Kj]PqF)nE*Tl6Z,)C)9;fGKp&A4]E%Lsh/4l)arFTFpO7BS=w0vj5V_l0ACv//=gK(kIRN~K5B!)Q83f$*e/%5q%M,!qj!%FO5Arj@L4Zfx+42GTuusW@]VovhAb;0hWpk1M0W.@:XjeHPVv,;7N8k]G2thGPE^MG8eULm3z%W5=Z~+%q5dmNV#g+(w05ORxw&9qPBpc!b4]a1!en:HhND&,:d^iNke1LvU1M)$JMWp,Gf~X=rL=p1#5FUVj+XMbg1]1?^MDZjDfMy5n*aPxGLi~V$AE+PXpP(O+1pJs;fLfTV5.mnnfsXJ~j1fq7DT&WQ0Ri#OLJV-P$PdqetPp^^qL[#t01*MX0_LVI019JJ?p4-m0su([0KaSlPrxAn]FtCHpz:/20gM6#?ip7$;j4CGz.:+50Crmd4$ul9(Kzz5048B9eSkkEi17l]UN-J[sW5?FApUS2J5nHo1Qav)L$x9y5CRTO0SGa~55Yga?nwsfH710XAP5jQfMH3XAOM-wzLQ)8U@cch02l3mwJZc6FhHb_SRdp,aGy!.7$B5K015kGr56DR5CKRp1?ZwaHvtF$]6H@I[(PL#0SEvEo]wU@uaKS~eJZ@RK!kyUwgG@v5P$%mg8El*0f7KifB-]%7$4vef&NVB3G_k]5&/KA]f,mlfQA4BAQ#fxunZ7,ga88l$H4ypcZmo2$/LD2f%t[1ACeRX2p_H7$WIVKh2vpI]FogWpkcWHpEntxK@CJc665$YAc*k*L:Tx3G6]kB(3f72:@Oy&0fGzzKmusCFjO!T6XYky[z85U5&*#gD?]ex0frGN8j,w6h(m,OxHW@)1O#:W7a/-5BnUwSJU=bUG6+vI55hly?ns8_MJH6g1P/rU3D(#KDu7M?[5=p3(+k!F!0g-7C+&b:90c$H6XeMypG.F9-thjfpcHNsJOBy$=;.~(+6$_+AV37.kpu965$2&U@27;=-s7iM=B#S/:-a!W04Ht@5#j+MKWGQ_KtM+jKyU&1asl~32l+5S%zs@%*az^x1M(C5lMBQ21P4GL9?ikIBzUMCYbJVJ@JRCg4E+H7o3,RYndm^Nf@@4IencLdVfKE2d#o4oFhnPM0tf@%bU8sFAO/uIe$fDO3@*?,K^zUf5PNV66oO!WG$vQ1qaeEz6!dZnXs7](01$u%$O4)*woA,=20H:X#ih@KmslkPFnmeaF%l;8z97B?0Vp4lcmeqk0r;QH[5?#u5dd_p]P+R+h+sVep8Np(4nE*Nf+NUYA#~U_2jsy3.iP:RUq[T45+DR.Ba@r-KcF9#t+-pQIRpSe@qZqK/m+E]e.mMiC@_oz3.y4*dNqkKAdWCb+KpmXhysug1vdsDw*;=n1t6e6)+wFq1R:~X!wPtS16b4mG[I*rfD%D]FWUgXSO[D:0a*+X/oj,H6Y?sK6pMkZU:Gohx78N]0yvf;$SFGzODO-m:-w/1z%7PqUl4ojn,CG5X$+N+CS;Qm4*)+RfIlJ?KOz@o59hxCLLdjg?)bXi0vBz/g/$C-]P2Pmh/5:#P:.nH!YK~S3Vduqam)^YV]q;_69fQ(pWfi4NG1p1ifwv9h#Q)n0Ko?rKmpj:O,0_c20vy2fhG0%TL?$53J,IDo8F*H!Sv!,OD%w4Tm&Eh1t7kh;SNoF1RwwxK)#&Z1%5$~0]wstU4VoD2n4X=enAig#860k00fF6A/CjB9@s,TtV3j:AG5$j56?wDgb+[F3h0m?ib[@o#1H_([#U5[kRKX:fI9&Ew+[rt5QGR8]qhI,b@e+h2l)?@dmw&xU^j%yU4VW@0DeRu4;w:=06!ua&/2RoKPE;~fd8Jr]Fr?8k$?e;6Z,)C[Sb(w5dnGy]P+R+g!KFe?WX:M2gC3We_Es79e]p9fPO;kjx2zBs&m-7K:YjAkLU-F1M*-i=;e1EA%4@j.!A:+0R5s_56FT6]P!QgPcHQwe~2IgH3a-K0Q[tO.iqU!T6b74Bq4&D2:/j40yDFGz:ol%s2]X9T!Ro_0+3K*AA_y./:-H^$AD;oLg:UU0KkFZzy.,?L.N8e8Q~%T80rYm7MDP=U0];Gf&BJj0hoi_v^xmY5CI;[uy@Iaasl_e0r;:S[4Iqi0]r*?]D=#Zh~vBfKJ=@n2#+CnkON=qACm+ClLQAK2ll~V0s(~a[%#/pkYE]sG5Y_gg#E+6Ps$J3KO#SHF#A71UDgZvFeB,#/+,2@1Q5X/(8B~[?NnJ2Mj(C:!H6ON5#n&IdvFRtf;$3Sr+1@j94Dh#3V478SkwT+xClT45.z[D+W?3T2tWWYSwj9-L-%czU:pMeHG+Oj2/di_&j~-bOB37b2r^*!1hUu$uE0V7%mUbEe~j:+YzgtiF~U^N1Je/uhoB#mKp&9]ACU^P2lL-65G@aGaQ#S+ABhZ)/;c[C/5^32#6SpTKxgQugM;BD/oI+acg2PX06;*=a8e0?LU]-N[t?d4H#IvH5Ijc?I~!ma@W/k1Q%EnT[(PLl0SEvED/1&f[49vULIH3K3)BhuKAbny]jdxefP;=Bq!,j1unY(Qga88l7t^^&+4M2!Pz(g]ga88l7t_j^3/pm$00RB6)JuSb2m+)R0]yTITY!WB(dZY]kOm+_LI44NODpogR~/#j3Hmeg2*zN3eZW5/W03fq8uf+#I5rXWFu]-B03,DPQSJf^Af_LC3,,V-mI4p_AXZSnACUk.0Rq.Ifj/Y&hWe3u0fPWTfB=gN[jc/FzV1AN?guBn0uTTT09$DIj.5IH.9+Z=]b7D5-0A!DD):K(F,Qu.S!=FY-2]73sRi]eYy$!SApiis1=$uEhC-,80AHv9tFRD&vH+$:Rg:$En1dQYC*RRA?FAjnIx9yz1~foO-sQYs@-zQ,pbS/Ja!e78ln//C0Q[tV.UqLmj]V37pV$ZF&!8WWiVM&$Gr$kXkPpa?en;MG0RKJ![5/5h.R^z6Ymcx8dyZlFPTH4z.pT7;fRDfjtY@jt(b5Dvk?muzp&y2$j1h.@YB^qB%Z:=oz)w,(Aeh922tBw33PCVGew5qN2!Z6$h7^CC1?TD~op2C.03;F;U$y~(un:R%0.wkt]D/aXh#=!ySSREs0sA2xLlOYNu_]9K0e2n5%U~D~0SEvR3t?hOr3[y80gOzZsKXVA5u*e44!_PofIlJ?KOzv05lue-UF,q*QX^9*.onz^NrCu85JHfx0f7V,&xJlDK=emJe%MpuA[ymQFl~drkW3H)ei8eEq!fZ+so1I)dO3l~1@FBu01n2G:W#oc1QgN:0e-v9-/n/xMheMO0]%n+6U5P+SF98A0yuA~FyRm&02_ncRPF*0AOetI3,,V-E&:n$N1$I,z!*(A2ml58FRHfz7$ICh00sMCs=DMs5Ccdr1?Zwa@W/k1qtGv?APhi]ga88lmRIF~t~$g5AGJvs$bvDTCm(PRf0*PxeOSF/$j%Lf1]g9C00e%Z:dnAH1OXBY0e-v9?1wm:WD3d[L,HUB03cf2P$%SpaNkz10w5FnH^c.4+yo#15g=*-;SNoF1RwwxK)$YAFvdQQ01Nd1S8f6jLpp$83,,V-t?yDM43J+_@P]V80uTTTpkG(+0)Zb#00sI$tQP;Y5fex+1?ZwaHvtF$,Ow+rfDq&@2mlN8Sp1Fx7DPn[?@T[2h~TKvAkIv^I*Sl7tPwO*3-y]=(D;=B+$z:9fMCdMAOI=uzOmc]-ueoU3,rJ+jsg$:kv,xTYMmeK8ec3WvRnZ0C,(tXLVSXVA%FrG1=)HTs1USz0AHj4&2SKa76gL&U$y~(a1ek1,2(d00S,d@fB;TpvbkU&h$w/6Y8)^KeuB]%A@fQGNiKjteZW5/atG5~*vWI-g9st[FIeK@a8aLHU@cZ;0B7xhtsDd(*;;0GU8C!dq9m;;LEiRF(UC.S5&#Q-WIz.yJjbyJR!Ca]wWjrg-tvNB0_c=g00LJ[?]U@=0stum0KaSluHYd6w0Z?gssV*K5P$$*0]Yo,0fGP^fB-]%[rB^2fdFKJ0AIEN,Ea@q5%mK4U!(zvun:R%fKtl*F$~98F@.5:a1Y3Wavu_#,mt&S@QF25G6Et+exL:zz(N27B/ri:]m1Np];s+2pY20d-j$7QLe?g(0Zf4*+lW:~kRSwEh3W*X5$+]xk8p=b03~)fTy6pw,N%q$hz2AVLI44N3+t7=3_I-W0KZTJ&fp-cSx5!,zia~p-2]72Nd=)NYy$!SApiis1=+e8h!OO90AHj57Z4DDvjCy2U90Pk9Neyf35Vz9A??sa;R=_DiJOPY7/Tg.01ujAuJ,]55Ccdr1?Zwa7Xb(WqtGv_Fbp[]ga88l7uTDB3/$h400RB6*Q.bpd/umsU!guha1g)%Jp%go0K?FTKmae&eSEkGz:A@m0597BBiIN)KoTvBup~iDxl63(5E2fVkwg*Az#)JD0FXq2JvO0v34j5vf%:7PGO@;xVGM6U0r~[3ACVC?kqZZa#,AV[I]?HU0Q[t!et~][1M)$9gzWp??VkREC5Z4F)9erOU:_nwfPO,MpFqDppC6##d-t8A@.jL;.OA^R[6Pfx2K=E[.ihOyH:cPKzJNa:en;*r0KYweKO^=mA,z6-I%)y/8S(oNnk86!m::uqAUOd1?&9+]5Df#^P0kod#0ib@Zf=V=.Ukyvdym)$xcZ$aBRog!Iz7QZ[T@YBU&)8rGNSIVfJj3HCXxUk.OFANNu?:4jX;dRgAhajC@za34]gCnkW3H4HTLv?-umAIQ?Wu$4xk1Yz(N2mk@+qg*aiduLI44N$uxq%znJC.h[%2^SSREs1QPr~#uEU+v46g?0e2n5%U~D~0SEvR3t?hOPZ)bJ(998=nlP+]Gaw(dcmeql0r;QP[4GT#K*4SS@YTy=f%uQeLXe$F5M7/QC,D#r-fN9Z!haD2+-ao/Sll.[1i/6xC,/B1QVD@h-/o:z-s)lX0^Ez#00!f1@6Fb~0t#sb0KaSl=n9hUg9T)#0e:O=3E~KDE7l45KAbn$]jdxefP;=Bq!,vbunY(Qga88l7uZXH(xNfwU#.awa1ek1L.0K=5EtP90KZ5B8sH%SE=/h!zia~n-2]72dIk0#0f,UwfB-]l%KWep$5;.-o]dBm4T+E&SXbsbVBcadz%YRP5C9wYUt(;oFd(Lo01NiOpOyj-#~/bw7P$_n[5,@D*sIhDg#O$&QMg1S05^FY#oPoCyN=8g5DZ8!ga88l7TLZ4/1lg06?v!^1@%KV00Oeu:_^k81S!%B0e-v9b,+RZi1Z8WPy,BoApiisOp8_wqa9/cK#cR06Dw1W1NNImKOzw%A^vkrZq7hI]/h#ZeE^G~P+oz4eE=z$1M)%o@yzg!56J[Jcx&%qYI__h-$M1^ACR6%0s/oELa_X05I:!qVeudgjxa[gn0!@sanKLi;@sZx!2lzM;YJof34!/Q$KH=qLF^fRdN@a_)BwW=2tWduL4A.80Kk9_Kmae:5PVn&?Bn.MV*uzE]Hzo5U@uFwR8L8O-#kPvNFWN1D1Zt.1RwxQ0JfQ?:L-hO39x^~YJ/%nB4#i=aPR~2/mYX01M(q&h!(rtxOSvR0suq,La;1lf)pkWg#ID]5M&6;*iYg;LNs80pRjMlNGJ#ZKM4K7(h5N?)ZAGsAb5=/ZZ?O$;g9[1rjTD[@P]V80uTTTN6LQ^?Von[CJf]kV4skl!+n&!2!MbY,/+bGa1ek16oUIJwgG@v5P$$*0]bm+!eN3v058=6m$(Q(3gQ8MFWUgYxClT18bN)S+W?3T2tWWYfqj]]Vg!9202k:1zbphG)*uwJswbs!Y)nA-!oM,d2KzO7h!K1n[hXa40SEvMNH4Q=U:Fcn2ml59C]N1)5C#w]Ep8wA=.4zPvzMq73H[Wlz%c.35C9wWUuSLt7v0B=euxGnz(N24?b73u0_NZ_006&G@I_@Y1T&_w0KaSlg5V(l0Eq;mzia~n-2]72dIk1^04NdkfB-]l[$cdNfe^!.0AIENjBpTu0;4b-?%DTWt)sr13~tTB0.PEwCBQ,eX!Hy1Oal%rApiis,XUn.Z[4Tp3bvN^6hS^=5V]lO*8vOwqtGw3fDyoj5C9kHzSG.UU[2r,02l3mmn-Mz0B_#WLxro6Tg4M6H6#P@eZW5/atG5~*tK)q!U!RFFHpkd=KIlCU@kIe09WmR)Z7FhKouaq7wv#xECe6[7n6~H9:c4aA%F/etJVqmJRCRL7/VZf01f(JwRZss5CKRp1?ZwamjMU:qtGw4Pz)*Gga88l7uwr?3/jbz00RB6+UtOX2)U#e0]yTI[+$T1(dZZ2zzE.+2mlN8Sznd]nClP.2?Qt6#_Jh.h3g9ZA8Z=#V2BVt4f/o:HvtF$1xPQp[(PLl0SEvED/1IPhyG)blmrKSvb]i[0zJch1^#4i0N.hsXK)Ze091neU$y~(a1ek1Jp%h@0K*pgKmae)eYLm.=Rrg6qydNv5P$$*g8OZ70f7J]fB-]%[)@a%2:Lw&ewYCqz(D]3(hKdy*aiedLI44N3+:IoA.j7N1?ZwaR]-nB14u8o[(PLl0SEvE&=Z/l3?:1^00R9m+slB25&j;,0]yTI+kk[s6XX_$p*_%-5WoOmg8O_N0f7,jfB-]%[+sl]5QrQC0]yTI3xI;Gxuh4^]jdxOfP;=7xb(y2?BhN1+dr&b!Uo5GI3bAR&EGSe$SDvKg(5)Yls9n501yb!H8ZUefCK@G*gM/CsO*Du?gtCL0uTTlEu40aqwDPeT8IkcA7@8TCIkRR[ydQJ@$TLgjSKD4fF1:Z;ZUn.3=si5KI#Bs+yo#12@U_V;SNoF1Rwwx$V1Tlv:]7A.iIe%aWA+bfxB;8qmWbx09VogS~v(GkOdzQc.BFqybE6:2OtQ5FbXsSTkZ$hBj7&Vp*_%S5WoQYg8Pkd0f8UnfB-]%[-TxCf)*qK0AIENk#G/z7KDQPU$y~(un:R%mmbtybzq3)RGJbT7$1^,0r;;V$c&,%VDF$0:-v*31M)(wk[vS91Gc~)PZ8EJ)gN/%fdD_E@gLEG@]w=.2!Ig)Ku?b_!XXaOy)bM+0:XlGrN[LZK=s9O3H^U26oO!WQG!3DQiLdj1@&V(AI+a2e+)woHZcr1sMiEgFTpCnt2h9FAG83bh*g_^9)0Ye:9hdQngBQ#06+[$Zm3s@[2~2OJWO~I1Rx#)1bB!/qRvhAiUcx.95vmD6k3/DRlq@3$n*:DSOW/,ApiisR[N*Th?Y($V6f5kxKtg_L.F.L1hOKuEQyQITy/-AI%.;LVnBi*CUfv2CL$1[dsi(&Esmg+0Ehq=BGMpBTHG]J#DM=HC,:kZM~H?7%H[is977nz7-z(a04[c!xt9S5qNC6+]Xh&c0E7SnL2mVPA-dr!u5)jwFhNFu02S82bFKmqAPA6O3,,V-jsg$:05PZ#=1v(:1aPZ!kWqFZRnh:XxCkHs9)W$(01e1#fB;Tx0Sh1;J0xwSTcdp)AfMa;#^iQZLI47-3+^P[1@S]T00Dm3T^&S=0m1.)4ihv)xwcG&q:K-A@W/Bef(StfOwsN*T=8Kg)QBI5fdu&!35f.!rvLL%OCPiV0So^TdyZh1r+bX3BnSZ+5Dx(!-vj_%x@8tO5Q,?g3.v.b02Xbq,AjOk4pHbAey9c&z(N24An?[S$U/-OFhCDS]XfxHZ8B$.1hdl;vLduZ-Y,j2l=KH(;o81T#yT1iLJ]CZiHL$AA7/w#xc!&_+6%XT6#,1bXP=7^JYA3e;8JRSC,536M~Q*_hGIX!)Dhw!v2wb%*LNI80KiXhKml?meb%=LjTIh&KnP+z1ONs4Wz#ePh:Dnj:)&8QKn($01!RJlAOKfVeb~4Nz/b+N0597BLx:1KgqO@#1UQHY70%7^OhTk;NCJ*QDgXgpTu8(~/W6/@1S)6:0bOhZZr~vRAZZ2nzia~nARzz%0V6as5kvvTAPxa4=%4]kTOtBs:H/XAxb&W,QyfN&A+YdEJp=50h.7irc0xX3Kp23R2mlz0$L5RyLYE:t1#[Q8z/yIt09RW8,na,rfD%D]FWUgXhzLLc4DA3z*bw4CI9EIODZ3JosQ?*P1wa5RFVKplkASXti1,TNLjVH03,1lUFe6,Y01NiOc&,8v76X7?U$y~)a1ek1bb^ZGwgG@@5P$$*TL(w5%q&0%1ibwrRL1_^1cRz3ibBRf0So]HBvBfJa0p,k03/d17r+RBULYhAV4rKy3-iN3^0d6eLI-Hxj8I4c(zFlN0!j]-7,Ik%z.z.~KO@go.J?A07z5nB[7i,73H^T~3,Td~=*sTRAb9K#dhiGG=B]K91M(pNkr&hCeji^8I]?HU0Q[]v1M(C5k@+;jUY]TzIsp8b0Q]0e.WCIumG]@Z9,o1q[UCus2jvOy::u-kACw!jn13H2etQ7;[3e34.Y)K?6Z7B)k]9#zBqv_WKL8(+56Kz/-3wy:zal4RBv20kpPs,!ke-8Q9/HJf[U3orH];R,Bp*lE%zr;CgbTnw/fDrhSh3hQ[QRty*caqUKPDfCAbvi8]PqF)MD+axXV3=aKtCc60B"⟩
def payload2 : CompactStream.Payload := ⟨65793, r"00C1&00e=81q1:CRSF3P07qzr!vIww$IsgITJiiRCx[.(.A;&:c:UJ-[oE+8!~4IpztjA[Uccl0]_2CvpZve$]/fA9kNf_I]/f78^Nej9KMU^b@CFi(d,p$UKa2Q3[ahfbUBLaTGUJFFx2?O9K/$$mKhPRn]QuwoEAu_)Kl_1O]y*#g%l$vwKfC,tj@eQHKtCoBvIGQvg[Mkv@!d[P[2qvKACO.r[%r/q1~*s!1]=$n6O-Xz[5$_)832ZjNA,L^0Hy]*z90v2CE!sNNEAT/!2-weKR@E;f[XE-Nk[xi)(Al]4[uluAh?G5PuE_/z5(6H[~R;ffA]~NGsZ%X:3)aE4l91A:Je+fOgI/D57mJ@-t]Uo:.IZ82mu584nRL90KX-(zMyq_e(2ei@xd(u3](*Ru:U_#FfJex8vuSth+mKpBlQFPck~1D!9OM!AQp8BppXF!pkuraP()H41P@[A1R$Wr=PYmJAcPYGI)^101VC;e!w7gl0n_6gnfM4m07(V+zia~nU;Bhi1w=uX^0E~=^K57Q5P-I[?8hr0!VpQ,]aZ9oJN%![xb7W~0Kk9;AOLn,vJTJ+;Cll4f9&lUr(,)*z6oJ)0r;OC[4E735Q1(2VU8gJ5PNPHKT/@Ygco..2kJx+K*S3Fn,Fmd2PFae7~%*4pWgt42qp*M4=3GvK-G(AU@kL40IDs3().J.1vG-DU$y~(un:R%0UpHsSRdqt!hPz00KtTzKmbqM@pSH]0stum0KaSl$KW9V5#Sfz*aieYLI44NFTJn87!eal00sMCZ@5D)Kp+$FFeod0HupeYpNtodeu=DZ9Ka1/Kdc^~-K9E4z.;k=0B@p:z4!.~3TXxRzia~nU;BhiL.NWW]a_BSw+Z*b.Prft1pST?Ux0/H$B.uq1^%2V00Dl8zE8kHej~sy]jdxOfP;=7kY9Y;z%U@b5C9AIx@)*7Kp.cgNGh?;HrEgpA?,36,3l&/0xW@HW#g5Y2!jM-M7R&ox&Zu$0Q[^e1M(C5=*#ro7q]pG4!_PofIlK2=fbvXwjdyk1FMK#cOV~/A@w9qSqel*5X0*B!c.8B9iX7!(4z!W6Oy8Hh#&^e[~nbT2qq~gFQfXw!~jT!FhOyC0ERZe?;m]nfD%D]FWUgX=CZNv.N!.)bzpy(1PAQYnvO?VJ0EBI*oNKQfC=oL5CA(USpv[no9bpcCYGZEg;:Ok*aPxFM~D[;@qbhz2jL5wszK_~1Q1w$57dwbi-yEe!TOR29KiwJkKho4gcAeshu!=k#0NzxFcaWI096!#@.jNqf^=~nFWUgXSO[D:6:lf%5AqYtKK#F^K!6D0(g4H)2tWW&1?4Or0^Edk006&i,;!i)2m+uNKp22u2ml58zWzS_U@cEZ02l3mjras0hy((DQS~((kRXI4uj:c/12AvDFu=Qo02_oH](b=wfFePCFWUgX=CZNvAenm-ALKwVegA)0fKTnhi,h;E08h~b02l_$fFePCFWUgXm.T[sDgk[_hz0O~0AHj50x%GO3q*qYU$y~(Fc5$MWP.twwgG@v5P$$*!i[jL92P.d(e-/H!HD3fVnGbtZf]l~wPHkxK!,!,U.h!l6;VWdt?%L]r$=]xY;BD[RiINn7$VC+01CTcpko0D5C%vu1?Zwa%K,/gL/)[w-R=tI4T#3j1$qPY96&4_@_qna.bntwK.8MBL2ywYfM7uIAOJ[03tb!pkJ*4zfnB5P!dm?VJ1Bkrvz;A303yV!4!_Cej?WmVz%W8k5C9!?UqL1UFdzbu01NiOK_G=)Km:qa3,,V-W&#iZ7LZ:,?*_J?0uTTT0Y66k5Qano+(5GX]$q#$?cZ!6Bd=j%unY(uga8Kp:2-%kAF/;OJl2o*XPUSB7bW%oR?r?dAW3&(:jSLE;j2^_pCFJCx*!Q~0R#XJ$S.Jd5)1C*0KY?79$+B/0H@7=zia~pU;BhiNd=#EYy$!SApiisb5Nxq+P/W8J.8_6ME,tJc.vR5z%WFm5C9dHUqVI#Fdzny01NiOLS@OGMUsGD3,,V-h5[=(Pmo@ig!u*VLjVDOXhNRAurOA+%Q,$EdO1iz1HB%pQXmKrpnj_9YkbL3ArFBJ%5Wc[bOHGg0r;.B[5~WnFdgs#J?+41[+orc:-v**un)*j]D;l?kR^#6U$8I80Q]JK]E*,_h#fTmXX6Lk;8@_8[3d3&5.PkWu.yuE1t?g2iGW~&0yD)k--]sB2e-8oF~krC]eA%m1i.@tLZ;U_K/w7U2zY/5*wg?S7zjWD5.z@n+W?3T2tWWYSn7~i$%+7h!1Ay?L4yP(Js89$JBMNyFdzc%03DXVgR_yOG+@]^bt9Nd@W/BeG0YHA7mdQKYD?%42tS+$4%CPtf(jk_q1urU2muEs0E8Ig2jHLIIzb2~x^2c_7Z(sW(QE;*U;BhmX$AB$Yy$!cApiisB%P?XA@0O08alxLqC158+W?4;2tWW&L46IF0Kk9:Kmae:eGV81!3W^20597B4wwi)h;+rtFWUgX=CZNvKmmIjVBe6Qf@)Di1HgxYpSA&kFc5$MG/lmcwgG@!5P$$*0N5Yk!2dDGg!&*l2:@ql0Cx%UKmebj[XMk7zV1AN?guBn0uTTTfL_yLz%W9n5C9AIUqogCFd/A/01NiO2K)jL.B$N~[$+K0kqMFk1V/z0e@$Vy]eXT#2js&FR)zPdH~9(VdJsQspOBs+uKC;z0KozZXQTuYA@(IIuf2!_409k[B@Du7SRn+(LnuUti_oP)wgG^*5P$.Hg8C&e0f7J]fB-]%4j[_)6aa#..zRo41PDyKmwZSA4#Z4)b^JTSAOet5L-w!TRzcbUC7PD_]D=8n1+Mr26/4zLfDnLg.U3M8sg8oOAVz#0wImT2Km[4Rf+3I~=Q:IKAcPYGNud*+g5u&mnk^4_3.MwmO(4FC;SNoG1RwwxPm]GQ%yKMnicYXUKoH;R0K^eoKmbqDeH9o8z.:%t0597B6@?M:2jT&JFWUgY7zjWB8bN&)+W?3T2tWWY?m[ld]DkoY/(Otw1Uw8AunY(uga8En7twKm3.xQt00RB6!2bY*5AukDPondvkRSs%k#L?;015gaqXPj1;&HWWL.15FApiis1=vNI0^Y9F006&i?kiTm0sx5x0KaSlnBXA*1(8ngqb31=S~EQ(u=BRQ3cP_g00mtj3afyo9&yo/A@A/%+W?4-2tWW-uO/:7hy]cI[-IPS@/04(kk!b6p_vhy=f.+x;SNoF1Rwx6Aij,?fM7vQAOIKbu^F&Xke(m]8/YW(03pJC0f+:FfB:JQ[ZzEUfdCYO0AIENIWQ1@03,tXU$y~)Fc5$MRD$^CwgG@v5P$$*@jWhn]DkoY/.MqT09R_i0_/=V00BQp?mt$)0t#sb0KaSlKfoaXV~]JbdUb*R2/=u_xKEHs1pN;5=qmH/apV[#0f[0ofB-]j[adubf+bV_0AIENKrj%103;F;U$y~(Fc5$MJA(Q@1=MAmU#0.vFc5$MG/lm.wgG@v5P$$*0]TNR0fHyQfB-]%i+r#U3.v;.))x5;j]n-~5FLaKU.hzSASIi/1DlXiIwBN@Rt_KU.jE3.NQM/IAdX.~NGdyy2YnC:zkq_Q03!.X1^SxKGrRqeI8l5L0Sm5$]_-dy,H.1tI46W90(meDKhi1g9f.Ip09E7@5CA]vfHmX.UQ7b6k=.Up1[q@jZ5RR^2i#,!1H?&)e.TQEp2xbvV8QrO)KCb31aOG?/skq,BrEMnMmxaB1F]doFhPNG06!MMNag^%APkUS3,,V-76K3e5CTx,5Aq,wPo#sa5K1Gs1pTlKNq~d?0Hhbv]jdxOfP;=7-1^+S1@VD500Dm374pDBnC1%#C7oce9o:R[7/TC?015g)q]9IS5C%vu1?Zwa]s9O8.j#SCNvBvJ6Z:$V-XXki6ZAnM#sUZc43J+*@P]V80uTTTfL_=G0em0?7wG@E90VW$sx1Tq1VAugN(Z6]02gqpS8M^Yz$yR%Ab;1N+:*I?W03_zqIHC:b9D~1VgVq406OUal#B!*Kp7yu7wv#xECe6[LrSp!)(82H+$YkR1^ZeZ00Mrf/_?Ez1OQSC0e-v9RKP+2KM)J)e%J-GfI.KP6W!Ra74j3rPo,n5kTCNw?nft]0uTTbkY7sXz%U:T5C9AIy94^JALcm%pGyZ/1b~ll1dD^EAOKI%eJq#/z.=GA0597BEf=$u5^ROZFWUgYm.T[s9l;Dqg7[r(FVg@S7zjWB-sJdw+W?502tWWY;;gUWhz0_zbn6IwJWLbmz/6fY08iThFBk^wfC:S90f+@gfB-]l[d/?*K]4Bc0K.a#Kmae(eJ~gZ#Etp?058,4FqjBH0$ss.7/T^000sJBrXv9eAW$eTz%U:R5C9AIUrc5KFdz(&01NiOZ.YcO7gFQNu(!,^-XauTf.PzshysFqK:z_N3+a=/0uzYv0KaSl%wQn?3Wo*s1]=c_00DlO:72kqAh*y90e+^kpuj/?Uu+BM05Kx^5C9AHUri.gd;9Lp/:TE=1Rwwx-J%uS1[I5200Dm3:8!v)ge;#YAPhh+ga88l7t:*Y=PH,UrU8fr5P$$*9*%sl+;ZPz/j:ab-x]=W5G0TX4_6FQh09!PiPg*yV=Yd;?Bxrh62v[(5C$PFb%B?j+;3,@Aj/:gMs_QOo.NQee*k0.AebM7skG;:$R5T]FhPNS08X~Rfmi_y.b#16O~+Uh2X_Cv1^TQG00MrPEKEQ[1CRnnLFSZ=n~VUo0KH#b6v1E!gz?9,yz2wJAxs@V3@wZ*00(@Qz=Gqw3G!s%Pp1Q]kO_:[0N^e:Kmebj[f)H2fI2(?FWUgXI0!%hAW_c3X=D5O01y~pwE#WDfC*/ZI!qF,L!SPl$01ED$m.4NA&MsH3?+)L013TNM&*En6U+coGpq?nqqt9_Pz*sEga8En%xk!S03w35Kmp?;p$)JI0Pi9c2YPfn9pND(,%tY(z##wu5pC:afj&Zc3H0i9kVpvk(ExBy2p^AY0ew3d3/jcc00RB6)470zXA#?Ne%J-GfI.KP06W-PUm?j49Lnm!yj)ZR-~joGOalZ7Ab:fYZwL^qJD%f?=dNgx[7l2O)4^dRkR6b33=~aV01f;M1xtXMpClXt[guCQjv@mRPu2j#unFJ*z)z7Of@*(53Gjx^pQr(dAQS)q[3d3+)7jPp84esL1pTlKqkx0_AfH:k#U/n(53Ib^3KIM7usY0gq1K,cMI1ov:VRRw1Rwx9GCl.O6XrO8pHHV)ARq:Cm-qivP5/UaCy-x9$5.2OCSadWVZwYt04M4Ig17^$fj&Zb3H1JTfS(BW04L~/P22;luL69CAU-VCKO@ft06(5UCLnmfXR#ha!2OWP.iP.P!2!qzufP_NA~H_8v[rEY&=aeG0Q~kNzu$5FU+gcH^6wHG5iJ2Qy+=#bPsmRp$b,]xec#Xz:jnIn5a?~Jf&n88qL=ek4cHN!Er!Ve6p;_ZKLCUjLJ5jW(4Y:m;E&m40^XZr00@_+5EXzW0(@WoNG5]o!~%i.*b(v*!2lru0mujBz!&7fP*e[D#4p-10Q~kN!]]-nFn^R86Y;Sc56F+yn0;:S4(kQ]7!mY+?ge/M5(r;Agnr=l04s.e4&cNQ!9T$Ym:+~51nC7J3Fw6io*)576#y]80uTU&kY7+nz%U:L5C9AIN+cEn0CzA_4gr56!9ON2AuL6jCIN&9gFRS@T04niTL8fZ2tWXqTMX6MPxsk;eeg;-xMnBg*t(W&Sc$MFKV^Y6=*oIcA#m?mfanAA=B]K8KOz]n0=Qtg57db9=gbG:AzG6I,pC/]5CR!@JNhZ]!YKqG3Vduq#fA#:K(VlQQVD@p=K5h:AfyumPQ?kUBZwQ@unY(uga93l7t^;$3.xQt00RB6FXe!Q0tgk9xCQ)(1pJ[=8^oP91[Hog00Vy5:KwpA1OQSC0e-v9AizQZxbzF?7wv#!OaveRaR9!e;SNo~1RwwxAikoEfM7rsAOIKbzM]+o0zQvG3,o^7mI4p_5DHme$U3-^egMb;L-,H#2:XD3[3d3%)M3?anZ;*g0fr2LfB@$.[i(FUfdw:z0AIEN]IC#!xdO6.A?8vlfDkQis1x!)xNoTAh([(i[d_Dv0SEvM$S.h#5)1C*0KY?7kANWneV@%l1qkZ=AnvkX!SlCQKvpROU:G5a2mlJpFR2p&7!U.W00sMCsUrah79,Fv]Xh&dfP;=71u]Kd&n$J21Op%(0d9y1faeQD&/G(f4Oy4v0AvDcArfFe*YE=KKtCb]$rD4qAwQrGU!OofkrWr8]l7pT@yPGK.=?HtU/PUyJ,CJ2YFY6:K!70oJFHvc3#,wjha:.)r3HTs2rxt,IgsZ)j$BZ0Ne23jLU=/k9?3+uAebM7N/)em%J%4^0KkFZKmwgxeM%Szz.;4#0597B]#Xb/9D!Lvgy.LZpOBs);09uxNCN~1Dte/g+-.YifM7rcAOK4(wwb5^ILEU97]tlyhA~)xW,vc$=B]K91M(qo=*xQ5LX@MC-o6ZNgg$TH3DlS$L15%5-y=S:K#cfL]751$%n#cMaNmz]f_nu!=Q:USAfyumO~p$cqnI4sU;-Gr0NiN+rOX5%K_]gO7wv#xECe6[V62q:FXTWJJWLtDI:A37BZm5z4iN$X0l!QGGGHM904W9azia~nU;BhidIj^~0ffVpfB-]t[kOEif)&I90AIENoG/i805pR7U$y~(Fc5$MJp%fj0K?FTKmae&Wqw!).E%g@lT/ZP=dE&a:k9mY::KKMgg_epZ[1(8m.T[sB0+sm+W?3T2tWWYSwenT]P!Gz2o^?x3HcyEH[M]uhy;!J[d_D.0SEvMNH3_rU:Fbt2ml59FRCK_F:j-L0]uV;8GwWU&Y&07]jdxWfP;=7Bp1~ounY)Vga88l7u6^%-78Hu7wLcvj06w:O(4Fh;SNoJ1RwwxBAPQCz%YQa/cP1ccW^pzYy$:2Apika1=%y1hZeMY0AHp7v~UoBKo==ylhY!y]lHbKpCF.MU-u?CeN[9-z/#4t0597BZdeFF0KlJWhYI&1O+cnX2jBt#kqKvf2gbl3cP0oy[l~vHq6:nEYy$!SApinD@(f:o@0:q4AOYYGjQ1VEkLC9o%yBC)s_8VALEz$6VZ%in07~hAt4stSKm]Pa7wv#xj07M6k3hbwKrpB,5C9AHUsdJ-FhB%/01NiORt5qPBIb_?3,,V-mI4p_AXZ7mq%t4^L.kq$guX,&4fSGmh,Tlm3=_6?00#X)#iM^PvH+Xu2ZZY%-E(^D=*G);R!^TfwPbYyqlots97nil3-+@lFRL:F3,05]zeEEPU;BhidIj_p6;QnZ00sJ:t5X3462;F-fH47n5C9AGUslEfFdzhw01NiOP~rj*);gGhKzQ!4Vz)325=x%Fz%c,%5C9dFUsnbKFdzny01NiOS0(_w.~x92]V)tjfP;=7.QLV?K0$mFzyM#N[nxa;fe_Q40AIENr;3!!fFxR&Q:cJ21Op%*5$/Eq0P[.Ij1hnxAd(11WCOIlRA4?..OA^TKO!u*BtZ[V]eFNy,~-kN1M*=D@zC&!ACnu~enNj:K^ekK=*#VFMhx%+m*4~Pz&^D==*(;vM1bf6[RoJo5c@Zku?uFN=1qgNfz[+z:yQu0yh3/FP/^Gr2!Zo;+d^_k4%ARDq)^dCkwplpp:iUojv#(r5Q1Wo!VlNrf)Gp(Yo&N_07MUC3?+sx05#Px)#,qQ2mvG)0]yTI.$#0$C.yi?:cIab3/o$vdRUnT9g6t$fD5;pc3S^z&.Y:[*wV5Nj$tg(1M(r%=*x21fdbqEZWm#WVT2HSci/x#L/c1*4*v)0aEL($0s5N^2muEr0E8Ig2jHLIIzb2~x^Kq^7Z(sWQEUSQU;BhnX$AFwYy$!cApiisHHrCP]DkoU:jdiq3;&W^0)E&A2*5%B08$I.e%J-Cz(N245DV)JKre&/0]tKiA%KJciKG^S]jdxOfP;=73HUeVD3Tx!1P1rf=)N[itW&HXKz/Z94f^jiV*v-NQ%EnY[(PLl0SEvEb^@EF[49]U)-ZP(1peG7xKEHs1pN:LL4bk)apV[)0f[0ofB-]j[pGa5f&fGU0AIEN$_kXs3q*qYU$y~(un:R%0HxFO,XZ^w.Ot5_fEYn4[%0&XkqD9je!oB-@5t_I*aze%en/m0@+NVf#1S4KAU(drID$Zc1!NGcNdRDhf,_,260rnvArjPy5KK^7DJc8[I:87gA]&a!L2+?bZZ?O$h5[=(1dv_=@P]V80uTTT0z$_?=;wAxnGUQE0APU$Pg5bu;%~+83Qoi_*+c+RKq!C#0m]fbIRvv)56PdZAX=KG-Z@kI2jUT;szIzK2r!s,4%CPSi-yEe!P/4tkRSqn[~nbTf;$3TEaRjQTt_%iunZ7fga8vo7uI/z3.xQt00RB6cBO!XMUDyb)(82HoF~;SkVpst3Hm=769EVS0Z1:c[(PLl0SEvEKrgK$U:G3$2ml59FRe2H7!U(U00sMCZ@5D)z.;F#VBe7df@,Wo1HgxYpSA&kFc5$MG/loowgG@!5P$$*D#QG+]z7.w?]jP)0YA41E)(Pu0Y5^%u3#X5+.67]fMP*;AOIKWzP1bmV1,ct02l3mwoC*dKoKCm7wv#x90VW$s45E+q[)vhTSuhsA?LEuSCCP50IQ;]3-,0sETGup3Lpo7DMB7X!nZNRhg#b=2Z9pf*K7j.U;BhjsRi_8Yy$!SApiisJe^2.PY;kvPOv_7j?RGHz%W915C9YQUt7ikFdzbu01NiOTjl_~Km:qa3,,V-mI4p_6W!3S74j3rPp$*3kT3)/?nft]0uTTbkY8LTz%U:R5C9AISbvrR]Kp@y:xk.EkP+;?k#L@N015gat_@7y5Cupt1?ZwaLjec;Qa~=R[(PL%0SEvExG%0#3*i7ezf1!VU;Bhi$OZMxAQ!:@0e+AM.3K@HfCT[xpau*UHvwzL0K20/6cfM&-]uQdCxAl%L;hjx;:qpWf!lNd@yxHdKtPB9&tg1*1hZ3J[5,&F?1s#[!Vd%t7-OwQjh[UY6cP##P)H~~0tE=B=-R%3m)W14@yAx~*8Pv#:eBsBzy$&52_nZXBpK,98,GBK-0WR&61f#e+.+KhlJ*QVBnBmI9UmM304xI?V3aUOiu4Vl.PD,AfE9rp@3#nIuo1+@Y~RTp@W;MV1~hIF0dJz9kR$*+0Ay8t5N,kh-)o&$073u-5R;c:3-YCe07p:[*tiIwdIWJW1a%P8O8^_lBZyBBj,o%%KoI_]z:XqN,Hw#IAUzPPUE^nKo.M%gzn~wG$WIZL[R/eUFo6)HN%CMA9H5NtqLbu70bPLov%M6EGjtFixCJ1[Fh2,AInoM2J&Ix1o*)4j?#Cx!0uTW(kY8N_z%U:L5C9AIQDhbZ0Cyl(o&kR%HBJJ0!GsW^tZI[0#IbaqV1q3k081=?YU~6c;7%IC0Eg*&5D^bKV^b981SlW0cmeqk0r;QP[4GT#5l;slqwE3sq(@Jr46nF-)R,TMK=RB(5X-W;(NBngNFf2/.6-gGFjt?cjf1[]Ob[MEe^v(EAebM5E2!xOK-G(hU@kL40PJmmy37P1K_]gO7wv#xECe6[K&+vEFXTWF.p:49U58L7VES.18_[63rUDQE0+3%@@P]V80uTTTpkH0a0=x780e,*+yud-LR_c&9e%J-Gz(N24atrIgVnKc102k.hyi5cjK94_YOaLzeAb.eBrIq.$D~@/M2khr&.N#:o9bsRXU4wmjV2Bxf4f/o:GXV$yQ%Enb[(PLl0SEvED/1IP^DNNJ0Rq.nfj/Y&hWhk6gm9nRrU8ct5P$&Rg8KC?AinNA3,mxS@yQ0B+5lT-)CE@&Rxe[!7$J&401C=suX6zi5T]5l1?Zway8#FQAPQtEbNQI,r*i~n&E]5QM3fKN[T+ch56J[dKOsM[A]Z^KdwzgF:-v*a1M(sOt^0c.@7lW[U9~1usUScQvWQk90EQP/]uR7Ph(SmSj(QMa-NEh#PZCB5AAmv#Aq2%G=m~j6@8]?=0fGyQfCKTi[uQ*rfdC^e0AIEN]IC#!IRFyGc~~Fj!2$agr@Pc9!;ArHorrDShybJ%Q2+z7P;&fCfz9.fACV5BAVR,jUF,q*!Xv~BBC?~rex!i@5J3gV-QdJgh[9nYY#*s02#+Eo!asmQf)Gp(DuwoR4+IBAqSyumz(N2D(hKYG*aid;LI44Nc^TIXKrle7r&u541aO~UVgVpP04M1Hzl-PRKm]Pa7wv#x%mg3+=c@QR;SNo^1RwwxAils1fM7rkAOIKbp_#By0^Edyb%TCH1@^~81P/lp0)E&A2*5%B0TK)Be%J-Cz(N240E,Xu2l)x&C)gR*NCf[eNVrds00jLI*dc&^2m&M*0]yTIDS(6ksvsBG]jdxWfP;=7M7s!Mm.9^MmUMOy!7Atg3FQ7]ID&A2!S?9PiMs^m5+VrlZ&U*gU;BhkE.BXE$WIUf!OpNJxQ?jI@P]Vf0uTTbfL~z,z%W1r5C9AI(0[T!6T_nUldKQ&129jpF#,M%02B29fouYRM@;1/k8q!1i1,QcP5/Ua-tNi^g!qDL*ZK+2KTJlsAV5bToz=2V7$B#0PXQndjzC6u)Sdz$0Ir~Z+9qm5k#2+!z$pYLf%rk~&X7@G:^]]F=c--cr~!r)5P$+Gg8K^G0f7J]fB-]%i6F2L;l_UofN~4=RtfnrK;J?5%EZ7hEMcdqAj;N@63bv1y8#FQFbiRto-&D!kedt.AGJ7qkqA4W2nS#vKHwjbra6QP;60@P)R,TL-KV5i0fGy/e_ujw2zFux.6-gGAmpG+gB(EsA(r3_Aq2qu=nOeE-s*CpfM9~+AOO5/zQfD_U@nhF02l3mKP&@w=[D1gu:+@NFqAk;3Hx9e69EVS0Z1:g[(PLl0SEvEKrgW)U:G3$2ml59/vT[D0Kk9+onWt#fr5RBfdjyV0H3x23qTYAI]/:~Q,u2z=Dt$x6ZHTpb?:4kAv@RUd*niV96.e[8]~ljr0928fG^LU8R(q?2!c4l0sCP(PJ8Y-eqVZ!q!At=-Rm+:K_aSC5knO?3$X]Xh7^CC0w^~f7BCQi03;F=U$y~(un:R%g0c=Ff0GmdOqO+ENCN~2BN~#.-u~)0ZVq7)K!6a6nB*~1q(BH?fS:4ML;Q$#5&Hp.41!:O8nJVvU^dJ3t*]IbfP;=Mq!,x1unY((ga88l?g#uH@8/As]e%=g=C#Ig4jb%bKtu!]2K@J$(SU:i0Hhb#]jdxOfP;=7/oi=8=Z,_l]V)s+fP;=7AQ#x,unZ8cga88l7ue~53.v;F00RB6*ztgbNROx&0]tKi.$#0$!~&LAlgzF.4]kH[[~ZGTjzi-k[PLWt#n;yK20_R*kJJFe7zjWBnn8V#+W?3V2tWWYSwj9-hymPz7Pk/m[5,@D*$LDM5CNPwU:I.S2mlTGFR~*63,05]zeEEPU;BhidIk1I0fsU3fB-]p[y;.Bf*I5T0AIENB[?;x07QcOU$y~(Fc5$MJp%hC02B!NKmae&eUq37z/)bb0597Blo$v/e(r&N?guBo0uTTTl+BTjiU43o%1/grhVJ23uGj@)z(N25?b72$0_df*006&C0Sh1=z9fm]TPr-pf&fGX0IRkEEHDs&T0H]$(g4H/2tWWYL4B5(0Kkg?Kmae:eU_&rA%5.G3,mxSmI4p_h$q[C!=Ed/qA8Z4004j*"⟩
def payload3 : CompactStream.Payload := ⟨75497, r"00C1&00hnH1q1:CRtpLS05y1oHvm*I$DHr!ck%ou!~#P-Z]MCb[#,Dw%ltpPKimC3fK_[Mf9U@1[v24ZKkxr.[v1=V,_(Q4[2WNIZ]mM1?1qS%ALjmN@J6DWzv2Gx@W!5+]0HwJ0s6,L57a041Rig2y5E:V1G]iH%YZhs^KIWhnf&kh,iPwPzYs1U[v2$uFS!Nfwt-qk1P/rj3h&qk]/hr2]lYY0=BaVu]15-CeqkJirTq[*].rl%bNgS^]txeeMwvgwT)_;enn8V,+W?3V5P$$*+:80_%HOcOH;Q?^$Um3~Kug;=AIrc$dVxPw2MzXPBoYD,2L6x+D_aOm0Z1:i[(PLl0uTTTK)%fGYy%U/LI44O7ulu23/jbz00sT9X14(dAPSIQ7xus~Tm&Eh[hk6$(g4JW5P$$*eiQldzkWBuFBlXR.CDFhhHc]o@#dFyAE.ymJ~uw#VSlV,2:Um?0uPrvpavWwga8QsFSCn)7!XrP01NwIKRyBwmO!kbh.:5~03e5Zpik6+!+o6I-35J&q6rowAb.hC3+(FPL47/OFX(@[xClT19RmA10AY,MKmaf5[#iV?f,U3%0Kc]Y@TV7?0Fn#r]=4ZtfP;=7&=Z#/1^Ub#00RDyv,?OA5fex+3-SRgE&:n$Pe8uVAO;[X5C9AMzR+$05p~AkU)un^a1ek1X$AI$Yy$!SLI44O7up=b4kPI30e;&bCBQ,eE+7_$]jdxY0SEvEkY8xG[33M#00RDmv_/HdN72wP]*VG7fP;=7NH4T^U:Ff_5C9ANzS1rNkiSnr3-G_!ZUPVh7XZG_Yy$*3LI44O7ur;85Etm?0e;sXUBE&BNu(Fr]jdxP0SEvEpkHa1+W?2%5P$$*,])uWCD=2r7*JXe&ELL&$Qcj]gCbt$&,Kqx]&ze7@M3ViApN!q3[i-[01EvO[QrfyWMG.S!~iaVKvyo0cm4^0K/xtw1]=Ov*LU,f6Rq+u^HG/teYET1K!6p%APcz#1ON_cUupLNF$JTb1?qw@7Xb(W1dv~9@P]V81RwwxfqkglF(H1Q02lN;q5K3O5z~.83?,i[+#K~VaIb1tsGc^HqybkTAb.g1zAUt0[R5/C[ESdk6WB=gS?;v)2ilkgeYHF8f_lsh1Mfn7rNBb~Xy@N(Oal%.LI44O7uv1B3.)r#00sT9YS#e:U#Fm7]SX330SEvEfM06&z%WEaAOIKkeXLvr0e+5w7xaKJ+yo#1LP343+W?3n5P$$*1=?UYunYwH2ml5B*NdM47/Sn=3QFI.2FMr;K!XBJ(99!dh.rQ[mvjO8=B]S[KT!yKfr5TOuYez=3)g?u]]Vkc:-d^SE7/3Zp]_usQ^)f[=L@3a;SNoF2tWZ(g8N*!0f7ZH006(XEA!wXb#ZvOKKs/nsR9A/UA-h[2ZM(D0_v4b00Vza+V#Lf2mquP1?uuL@W/k1qo7_FU.=Kp2ml5BUu+iv-T5ZZNCOZTLI44O7uyZM3.v[x00sT9Y*zsYB0ivB7xaKJd-_l:Kq+N=1py)W;[R9g)WLY.0r[c6[iKMCP(f_1cc;G*0%0F)U@kI70FUi_WVi=G1vG-DzqSE?-2]723d$4n:L3ebK()AspQ!/:[(;dA0svEnOal%PLI4AQ7uz+!g8F#mU(o/:a1ek1ItBL60K*vifB-^A@R(+.!T=LmkOm+xga88mFSeV27!U;X01NwI+O7f+A4fpG[alAK0uTTTAimn_fM7roKmaf8[)s%fLj64gFX(@[7zjWBEUx)&;~n!vBZ8wxgE@MX%C.nnbl1P=t+w3c!G#IJ0IS-o,Ea@qS~:-x(*VPW5P$$*.N*s%(fs6zRfzGWZTC4IKn#GZD)zuITm&Ehj)8r+fH49VAOIKieYo5Nz.;q@0AJex.!_&y[g#TS(E!AS5P$$*eX@amuZSpu58A^D)Ih;_l1rcue_EsT@W/DuFoGbd:l^G~)MwkBkc[0Q?*_J91RwxsL4CSh0KkHpfB-^HkNNNr1+xWY*oAcvKnUHZs1x,daNlmX0w5spZ^Q(yxClT16oUJ9wgG@vApiis3+:+Eg*o(e0KcjM-=_^wR_c&B]=4ZxfP;=7NH4dWU:Fbv5C9ANzTU0?fgeXe3-IA9J?~N[AQZB]n69zD9;TEha1Yc$o*,bKdcyxuh7tDn1P/la2:#dx%YcLcQ%Enj[(PLl0uTTTtf7BC)IbzK0Y7mM1pQ19H]0#%0w5#YAdzA^2ml,UzTd6@7t@Ze])h%7fP;=7&=Z;9BiP5$7xX^dTm&Eh(gA(IhzszT0KcRG2H+t80Fn#t]=4ZtfP;=7&=Z;v1^Ub#00RDyxI2J?5fex+3-SRgE&:n$Pe8umAPA7Z5C9AMzTs]H5p~AkU)un^a1ek1IR*C(S0KKg0KcRG9?fE/?mGgErU8c$Apiis3+?J^1@:7s00RElxSN24@$SCOe;okMz(W85/oj2o0FWc,00DnU++Dyz2)ZN_1?uuLmjMU:r/VYP5ClkH2ml5BUvakqf*lKh0Kc]YI?ZDy?mGgEqydNvApiis3+@JP1@Y$i00RElxeI[VU;.Qo059!-k+/vz7Xt$O0^E,600Dn&+;BvW2m&M*1?uuLcL4^hqo7_MKnyUC2ml5BUvifLf+Gun0Kc]YR?TB30g;-u]=4ZtfP;=7&=Z[b1^Ub#00RDyxqE.w5CTXq3-SRgE&:n$Pe8urAQ+Ip5C9AMzUFQM5p~YsU)un^a1ek1i3RsHYy$!SLI44O7u;-z4kPI30e;&b.,kG!DWDhJ]jdxW0SEvEkY97R[33M#00RDmx$A(2N72wP]:BsFfQA4FNH4kjU:FjW5C9ANzUVFjkiSnr3-G_gZUPVh7XZHKATPo;0])N&D_aOm(a.ltkOm+xga88mFS.K[7!s3601NwI/[I2gfS*9V0Kc]Ymf#=(Tuuw@4j1Xf0e;&bHNZju/-#-SOal%VLI44O7u[L-3.v.E00sT9br%5$U#Fm7]SXXD0SEvEfM0bt3.xHt00sT9byoohU!$O3]U8iL0SEvEkY9Coz%U=DAOIKkeb!tAh!ZVAunY(S2ml5BUv-+uFd/S[02lVafz$*bI)GT(3hm#&D_)(RWe]aZy#E[ly6AO)TyPccunY(R2mlKGUv:8ZFdz(&02lVa*jxl49*%*1?*_JC1RwwxF~zlvN+e(u3v%fEwc%^.0DDLTe85XlCl7aHOam4QLI4Bb7u_V:3.#y900sT9[LzKE&Y%[HYS(x3$V095,v7$lKv%mv0H@oxEA)UdTm&EhK0$rj6XX_c7yt^UzU?)Ta:qwN3-JLft?yDM4IsYl;SNoF2tWWY0]gePVnY2r059l(xVQ*FH5:x@;SNoG2tWWY0]gkRVgmgg059nPy0]2HDKvunzqSE?-2]72?b79p[(PLe0uTTTz[pM-qYws8KnyTn2ml5BUw5^w3+dyKe;$WkKtcck1&zq.h~BfP74G[[1@)VD00n-7yZeBI5C%vu3-SRgE&:n$M;k*tfEZ#g5C9AM*6T(B3xWWfi)%-Xv2A1hm^I)@0$TFzwGap,csI,hD5r4ueJ~7A0SEvOkY9LLatrC:3-IA6[~nC7%mQ!ceZt3C2nzRyYy$)dLI4847v3enL3^VB0KcI/7T@U(baV?vaftUU3+h0(zVWa4FVDvy])h%7fP;=7&=a4u0i,X_00RDqyo,Q=5-j0DfH47nAOIKiedOE(0e+5w7xaKJTm&Ehnn8W#+W?3n5P$$*1?1V5?x[5XrU8cqApiis3,2/EhY^F20KcXIHsB!u08$I=]=4ZtfP;=7&=a5_1^%/j00RDqy!(KJ6H~x1]=4ZtfP;=7&=a6U1^Tod00RDyy&Hgp5K~Am3-SRgz5)-cCzBR:@skUR3PDX.DFrZtjWmJ[-6Fz?2kIkm)I(w5gbR/luV5dkK3],-=B#Xm:OuE&7wg~$)PnWc6vMzD2OuA*z.*H;],PKTNI+fy-[9LhFe[k)dZo[&V;Fn!1OSEya10rw2mn3(UwU=^Fdzbu02lVa:RbdM]*Hlt?_sM[1Rwwx0e$M+UxZe!]U8iL0SEvEkY9S&z%U:NAOIKkee2u/#EANV0AJDo[S1]cv-^^UJzo(Os2]YaAE.yGAp^Di1?%Q6BkyAMMn,XLfEZxN5C9^kzV:bcU@nhF059!-]P+k!Spu;!P.n@18z4Vv[h=WSy]py.3G/vbz%c.3AOJV;eeK);FQ.+]]SXXD0SEvEpkI5J3?9+R00sR(d$$1y8M_aA0_vPC00DnU,u1vj2m@/S1?uuL@W/k1qo7_VAOS#+2ml5BUwjt.fe]-!0Kc]YhTtIp?z-kwAO*P#1ONs7M(tw(0~iDf&uVoraI1V*0fQmC00CFF;~dRh5VUj)]Xh!00R#XAo.I.@rqt;40ap1hf[_*2tJuPPa1ek1ItBO30K?DdfB-^8@swt+5nj0k3-SRg;g9[1Pe8u-09%m1KmcFTvbpdOhyntA+H20QKn~OoOP~+b-2)=x5J3nQ??LBiN,OW82p$M875%UbHvtF$rjTEK@P]V81RwwxStEXYL-.Y9AhsY~?&mhHeOIUxAn.VCfMNn5Kmc#)[^G#_fdCYO0Kc]Yvfv:A?mGgFssV*HApiis3,7kz1@%I.00RElzUzR55C/#v3-SRg;g9[1eL%kZ/:TFx2tWWYQp)[JQ2.bY2knd(:L8D1jnB9TU+WnUKKw6O5CTrZ3=~IP01?E@em4OKAf_LC7xus~d-_l:fmuTS]X@w*K=Rs2pQ!/:[^[a&L.D./5,dl+00VzS,.[lg[gr6Q(E!AP5P$$*1?4N2!x-KH0AJJq:u;Z&0Eh+m1^ToO00RDyziWVm5CTXq3-SRg;g9[1M;k*)Kp24?5C9AMzWy!(U@cch059!-[M3x[]XGKvNC9p@K:z[N7vI&uA_+Yx3-SRg;g9[14IsY$;SNoF2tWWY0]i?9VZ;nM059o)]kRA~MZ?O8zqSE@-2]72=(b@!pCG-ozyM#+@y2GZ2:Ln&U(x[;5D.U:RD$]dwgG@vApiis1=r+R+/cpj0])N!2!MhBsNfgSYy$!bLI44O3+M(whzs-^0KcRF1Rx-*QfUSBe]2H+KtcckEewR6eLxHd0Ne$SuvefdQ8=(d/zwBD2tWW/VgqX!eVqU,0SE.-fDmAqa21O5@JG6#LI9Tmz$V_*5CA?(zJTNeVrxf03-KW.f&vf#1dv_q@P]V81RwwxK)!(@Tadp[0AJDoyHF571[6XQ2R%pw73dUq2m##g0IQHxKmf1O7FsY6vycT_Apo)OCX5pR:.8MI-6BhSJ@3XzfC2ZS?b8-&kXkwgU(*1;kPv@XRD$]jwgG@vApiis1=sOe+/cpj0])N!Jb-1#sNfgSYy$!bLI44O3+Ny~hzs-^0KcRG5g-J^Q3(a~e]2H+z(N243H8e7@3]Nv13(qE01?TCzQ8^H1N9Jxh![j2[uG9*5WRQ=k+28#w-/DJgB/SH1HZNb6Cfb~3TXxOe]2H+z(N246@7]g)IbK%4]uZ=x])D:&[]Qd2s^7&U:Jai5C9wcUqMm/Fdzbu02lVag2V(MKSw~m[oI[O0uTTTfL_p!z%W9%AOIKkzJmk/U@c!p059!-21p1%K8_HX?nft_1RwwxDP;^q0Uh]2XbZ*#!Fc5F[GqCahy&UIQSJfy3-j;KBj@_09t187]jdxO0SEvQNH3t,U:Fcn5C9ANp+7zX0M.aPn_~j*:J!KiLBm)l6X$T:fMNn5Kmc#)eFsPgFQ.+]]SXXD0SEvE&=Z6z1]lZD00RD;(0qV^5YC@%1?uuL0RadA2S@iW[(PLl0uTTTpkG1~0YHzV00sRZp%DQH5fex+3-SRgG6E0)r/VX#04:O0AOJ7v?z9f31@%M_/;Qv_94gR^6jO+P?nfbl1P_l!K)!?e7-y@n01NtH3q_GE:R.,(LSvjI6X$=dp*_%GA%FrG1=tE%WC&V10AJGp6c7+V76gL&zqSE?ARzz%dIj@-0?EiA00RDymCt~JK^~Yn)(Z7_K?TC3BcKn^-2)=hJcAWJHI1&JWfk,)1H=tnzqSE?ARzz(X$ABvYy$!cLI44Ok~inThyx52)9gUHkRSwJu+$0q0h~9[7/VZf02_&XLec?dAOetI7xus~!~[G!=c@Ps;SNo^2tWWYfqe@e+!w./01NsvLjnRIA^#Ms7xus~Bm?J-M;k)Yz^T~F0AJAn84wVF7xV)93-u,p%z%sl0VEgD]jdxO0SEvE&=Z8(1^Ub#00RDy(A0p02#KT=1?uuLu:lAG)6g%WfEMI05C9kSzJ_xk5p~AkU)un^5D.U:9D=2BtB@w$0AJDo9FPz^eH]Y&:40Ix2tWWY0eudL0Kp=wfB-^H[W/uEFM=o67xX8]gaj_EM;k)ZKm:sw5C9AMUqjLYFe2!X02lVahr^RRzfVBE(g0hK5I@K50]S123/rsC00sT9q5%O2FVWC1]*VSBfP;=7q!,ZyunY,F2ml5BFQO3vsu2(]@P]V81RwwxAijuXBp1[i0](~w5P*aL/-#-GPy,AvLI44O3+ReKFhikm02lVah]OaSKoKCmFYSO_$Ou3Hj)8p.fH49,AOIKizKH^[U@c2V059!-5/aO=ex8ASqyV/eAb.eB1=uZF2#c.F0]++rEP#Xnc-pw+1zdvq00RDy(J+95Bk1TCe=p[oKtcck&.p6A*aip[ga88m7tuI;L3^VB0KcI/Paq+H[Z=*l*us1W5WoQ+g8C:B0f8x0006(X?id!oh5C90]*VIPfPw%5-1^(I1?7ooU(x[;kPv@X9Rm6(0Ad3DKmaf4eH91=z;7On0AJexDv%I:CtHI0]jdxe0SEvENH3zXU:Fbq5C9ANUqx~P2qve11?uuL!2t*W(a.lVkOm+_ga88m7tv&Z3.xQt00sT9qR]~ef=P:LVL?R4059r*7RU%dK8_HX?*_J91Rwwx0KSWa3,oWtzoY;(ARzz%/:@y%Yy$!SLI44O3+TK+xDoVp1?qAz[2hp~jmR&e+W?3b5P$$*0]SozZbJP%0e;sV!azX)6%GsN]=4Z#fP;=7q!,bMunY(S2ml5BFQXX&97oa60])l/kbr~$2%s0y7/XVD01Ns+Mp6P0=K2Cm])G7jfQA49/oitL0gxl-00DnU/*~bw1OU.t0]++rpn!w[:F5]HKnrpg2mlNEUq+Gw2qvR^1?uuLQ2@[5(a.lWkOm+xga88m7tySM3.*i300sT9qhSFE0h6#V3=^T.00sR(qiF#M5Cupt3-SRg-sOu/qo7^#KnyUy2ml5BFQa(=7$J2)01NwIM*-#6AP$gU7xus~Bm?J-M;k)gU.iR92mlNEUq:PWFd[.902lVaj$]NNzfVBE(g0hK5I@K5g8DiT@(3r](*VPT5P$$*g8Dj-0f7Ki006(X?mZU2UkLaGFX)ee$OvEnj)8q0F&?UnFaTfnzK-Y1K1lr@fCPV[?m!m65plQ$fH45RAOIKizK/u%fgeXe3-IA9vH_nQXpmn/@P]VC1Rwwx-J%N90^p7!00Dn&//wlH1OQSC0]++r@.)1_so)pUYy$!bLI44O3+Vnph!OO30KcRGfFL0N3TXxOe]2H+KtcckYzyfE!F)koFX]kchzLLcq5*v%+W?4/5P$$*0]TIaVTJu2059qQAqWUS3-IEQU(?7?kPv@XJA(Q[h4;[+U(*1;5D.U:RD$^LwgG@)Apiis1=wm;0^XXm00Dn&/=39d5%hEmzoY;(pdkPN0*3Kk,,wM6JM-;-[Tl[n7BBbTrnCTX)Byk^0Ie@+00BQl2q?$a+rJQ2Fe-D]z?Xt-5D*QTG~-jp08k(rkSEb_o]/N~2!RlShYCQ70,vS.iXb5XdO8L4)&Rl]5P$$*.N-q$L-,:d7Ip+ZeDD;NC&(%S01Ew#q+tOFkq/NWU(*1)kPtusT!Q*WunY*X2ml5Bs4Zgw0~iF0c8_i:vz7V.uNdi25K/%TfB-L-qCnsgjyeFA5/Im:h6&W.0*9ypk02oc8af5?)BwW_5P$$*0A6BX!xLD]1$sywR0slG(g3=V5I@L00]Tdh0f[Xx006(F&Bvf20)Pep8i)cE0($H$/zu+=2-c(g3c(LxI^E*%M,/pu3Pj:ypQZtaARzz(ItBET0K.)XfB-^9[brQGUxa)DFZ4&iqy#Vk]Xo8wf1y4;AR+((i3RkQYy$!SLI44O3+XOEfdtfW0Kc]Ym:;kl[Z=*l(f~9F5P$$*g8EF50f8e#006(X?qL;cFiy7x3-SRgvH_nQ0+3%x@P]V81Rwwx0KSui7!XZQ01NwINzwukB0ivB7xaKJ!~[G!O(4FL;SNoG2tWWYL47C408of^zqSE@z##wtfnxd3$Ebzyy(kXi1OYAr5C/#q2mlKGFQo^q-6u?S7xcg;?aKz90MHP.9HIbFU54*b2eiOX0CW8iO]W1E?&p[Lr4iT~52d)L0f!1f00N(-?rIjlje0r,U(*1;P!NCs07L=6-D=Ya0/+2;1wc/p2!4e5lz=f+/-#-HNCOZdLI44O3+YTi1@W6W00RElG0_j8tbii(E^179.M~.2S-]THdjH;~pqAPhX#keJ33;z6)B,R7FcQ:*!iJRRIw0Ck?#Cxz1RwxVK)#g(7,9oQ01Ntn%uE6ht%L%v:/:Gmpexd(kW:f(uhIa!5D,8BdxH8?XSgqhFaQ@yzLjJIac=UJE&CXc!U7lo(2!qB@P]VA1Rwwx0KS!?7s4)A]*VSBfP;=7/oiws0_vzV00DnU:0UrW1dUP)0]++rz.[7RI=_l1;SNpx2tWWYL47Pp0Kk9:fB-^H[dJVVK]Y%AFYSO_$Ou3Hj)8qFfH49,AOIKizLtap#0l2GpavXAga88m7t+*#3/k;H00sT9rLh4BN72wP],6dJfP;=7q!,fMunY*f2ml5BFQvf&gcB3EFbp@f2ml5BFQv%/7!b8c01NwII/%uBa3@)9=&F)$et_V26,cr5-C:,i57a@wsRqNK9p3-S?a1*yAE?qZgb6.&*RT)N9[B$pIspAp0s4=jcm;^S1NAc4:OuhEf%VW2M!+A[R!2UUFofzBKd/FVARzz-X$ADVYy$!cLI44OY.K6t]Ocm?2*CZHokDnk:3D1Z1Rf3:FbqIM2mlTJFQw=L7!UzS01NwIOX30$^D&K?]eTP,0SEvEKrf~FU:G0*5C9ANUrYi5Fe2uV02lVam;Q)sM14TMFX-ec@y^A%fKtl*^F6dQz![v,vAM@(3jJdt8^j2/AV33b:HuNF2tWXDL47dD0KkHpfB-^H3Hk64),nZUn1-ar0UqH#n,TB]0H4tWVvrC(PaJ~!AQ+He5C9AMUrb?GF-AnQ1?qw@IROX&QNS-z*aiewga88m7t.hs3.v/v00sT9rbz(?N72wP]*VSBfP;=7.QLN=fM7&MKmaf8eKN/h=c.#grU8cqApiis1=z1y0^EeP00Dn&:6$/77xZ)szor3)ARzz%s0H,SYy$*-LI44O3+bLfAifFm0AJ9bXb/#.eH]Y&/:TE[2tWWYL47nx1@WHL00REl(=21Xfj-0DFYSO_$Ou3Hnn8Uu+W?3h5P$$*0]UtY0fYr(006(XQ:.ViW(AQezE7eT696Cp?u;0U17H?x0rr_t7/qhJ03UjQO/1EN4Wpo6]Xh&c0SEvENH3.jU:Fbr5C9ANTW](DfMCIB4&b+[t,[%F$SMc[SLpy%7ziK$0.Vd!UdP$UY:*8AgnR]B?hdxb1TX+9K)#zq7-+m&01NtHO^k+IAj?.nzqSE?ARzz%xCQjwU:G1z5C9ANUro]iFe8kR02lVaZhQnFRIr~[a?GJdAAmCf?&kN#1UuvdEkHk0K,/UH)MvVokXO=q5S5S_U)un^kPv@Y6oUG1wgG@vApiis1=zz[!V~&B0AJPsaF7sy08^3]0_vPC00DnU:BK,n1YFV!0]++rjDUmykEj:Z]U8iT0SEvERzaVi:Oc%Ifd#4dhOn:IHo;A_93lh&2L7N1lz=Z)DWn(E]jdxO0SEvER#2axw?[#LFh9MMC+a^e,%evtAQR@s:40Ja2tWXDL47&MNH3;31?o~VK:,K/(a.lapavMXga88m7t?GGzX$/K[al;f0uTTTkY7%sz%U@bAOIKkzMW(QfgeXe3-I9-!U7Ng2#]Y+@P]V81RwwxS96w(NCN~4Gy!d26/~W)L@h?=NCK[wK:z_-3+dcIhZeMS0KcXI7N8*jNc+eFGy!d26/~i-D1v.Oy?JTw0SEvJ&=ZQf1^UMw00RDy)5L&-2m&M*1?uuLp8*H_Y$w]wY2QczAAmCf?%1Ekr-)4!S#zjwVS*q+0B[DmJje(=f^=~nU)un]=DP9i1!Rf&ZFQbA2%V;gZFL^(Z:OQC5D.7c?uRFz1Rwx6AikcYfM7rcKmaf8eLaW:=PH_,FbcQ=1ONs7FQ:Tyg7]~!0e;n&=IXWWM3M]X]=4ZtfP;=7/oi!E0_6_i00Dng:GVKCgaJ;sAPhiX2ml5BFQ;f77!U$T01NwIPr;EakE5Vp]U8iL0SEvENH3=9U:Fbv5C9ANUr*u!hdSeMFYSO_$Ou3HjzN7tRmd,/059nPKnMsR]*Hlt?uRFU1Rwwx0KT9kfMAeSKmaf8eL#o?7r]P33-Gk_G6EO;qo7^.AOb*,2ml5BFQ@2@7!U;X01NwIP*MUAKnj3g7xus~!~[G!O(4FY;SNoM2tWWYfqg-9:BtjpPy,ALLI44O3+fO+h7t610KcdK2@PW/04N3Z1^ToO00RDy)F?.22)iT~1?uuLSpf(D(a.lbkOm+_ga88m7t_C,3.v/v00sT9sA&NRopZP?@P]Vh1RwwxAikl*fM7roKmaf8eM86y-]J^,7xcg^1Oy,e9]^3h5%3q[3-+xLFQ^zD-4jh8q5$;2Ab.eB1=#gj0^Efa00Dn&:Lx%!2mw$F0]++rP/JI0:LeG[]jdxO0SEvExG$)w0KtNFfB-^H[il;]fdCYO0Kc]Y7a$/3Dm4Z5+W?7.5P$$*g8GaQ0f8e#006(X?%)/[i~2eRU)2D=Fc5$MP]dl+ug3X+8G%pd3bh&@0^p4k00OUU:NY;?1V7RX0]++r](yu402TrT+2deZ4Zxtg1$vGU3V_G(zeocRKtccl=(b!ZpCG-ozyM#+[i~G0$;Y8iFX=0[$Ou3H8bN(W+W?3T5P$$*0]V~-0fGfo006(X?&uc30y/300e==*L@k6SWb6y,0]U;PU(?7=P!NCs0b?kA-diX+0/,Di0Kot%fB:)C[jQY3h%WSk0KcdKB@JUHdO8L5)BwW~5P$$*,m6+L5L?%h%nD+CRjDxmf]16htJubSkPv@X9Rm830zJen0e;g(P(VQd0g;-q]=4ZtfP;=7AQ#l6fL]n$3-IA9q5/:A:u@IEwgH0#Apiis1=$W+0^Edk00Dn&w?zVI9fa~$zP_j&0A:XB%I7dYpbyl-AE?ejga=]OE?ed]74.AN3FZf53:btX02Tdksc8WS?zq0qq5+8oApiis1=$f.!ISzr0AJStmyi&E9uxxlzqSE@ARzz%i3RmAYy$!oLI44O3+iG(C/v8=0KcRFG9V!UB54Kne]2H+z(N247F5M(dYA;X)XeDc#@rrIRqcRa2nav[j)8qm0aoJHfB;U!5VT+*?&ktssj1Q63G/]J(4Qcp5WoQog8G]f0f7(%006(XTXWzc0Y(bP,EUaLg!,GB2jUd+e]2H+Ktccl(hKTv*aid;ga88m.Uh_V3FH7M$*f-:akx*Zz%WDOAOI)!zNbV4U@b:R059!-PRIyA01?RxU)un^5D.U:?n&[HssV:FApiis]2TM&br1yvsp+b86R.E(0f7lC00BR;?*$gWzMeS+?guBn1Rwwx0KTW:fMA39Kmaf8eNYGpz.;4#0AJexppX!N0NaB47-s+=01NtHR3ZWpAO;@M7xus~WCS1p5dglZ!~*z00AJDoLr=Ta1[4AR!3]@QPiN7$:R/ckR71E4K~F&c#gz300DtI$QAh^Nr-b5/5DZ8!2ml5BFRC#C(i+jw?n@qT1P_lh0KTZ;V;D.a3-JV-f&vHt1dv_-@P]V81RwwxK)$IY7/a&001Ns+RH6b9A^]Yu7xus~WCS1p#?AoG0KpD*fB-^H[lb*NUr!u=(g3TF5I@K50]W(qVa5F&059o)Q,_yaAYuW1U)un^kPv@Xe1iI;C&(];FaQ@yzN!QSfgeXeU(*0PkPtusM1uOLwgG@[Apiis1=%%O7s3@=]*VSBfP;=7*ca7IzMO$J?#Cxy1RwwxK)$Mk7,4=$01NtnRZ-:FAOe720Ad3CKmaf4eN~7Ez.;q@0AJextB;;YeH]Y&/:TE[2tWWYL48&T0Kk9_fB-^H[mB%-IoCUae]2H-KtcckatrFTu0ee~0e;sWwm;Au5%3G=(H]W55WoOm0]X5HZO45b0e;?cx.Ekybdn3^]=4ZtfP;=7-1^@+0]B1]U(x[;kPv@X1A@Xm4h!N70e;&bz(7I(RB8+AwgH3yApiis1=&Pd!jAen0AJMru=De^h+KmD]jdxO0SEvEI4[RiU:Gn^5C9ANUsgf@3+dyK[al(O0tf&LpkG!_3?:1^00sRpt1$rx3G/[&0apQjfB;Uy?/BX-1?PM#]+I#WfPw%5q!,nounY(R2ml5BFRMubz7ViL?nft]1Rwwxz[m@Sz90rp?#Cxy1RwwxK)$VH7,4=$01NtnR:A=hLMnh;7xus~qy!)U6(GK;;SNoF2tWWY!F?kZ+!w./01NsvR[LQEA^]Yu7xus~1Oy,ew*bDbAQ!:@0])N&#DIhVSR5DC7-s+=01NtHS0VxsVPIfi0AYcAKmaf5eO$-02or4qKwk&~3-MtqLIMx~Xn.c/@P]Vf1Rwwxz[m_efMEepKmaf8eO,tM=PG-dr~!rxApiis1=(6z0^Gk.00Dn&:hM595%hEm]V)T#0R#XANH43&U:Fbr5C9ANUss^6d;V*=Py%hiK:z[N3+nbj1@S]T00REl)$o9XKo-N?0K=^LfB-^8[o545-tK.UOal%JLI44O3+ntpgaB0P0Kc]Ye-?;M7wHA]e?dhwKtcckZVT%G0fGfY006(X?;=KE0szSc0e==*1VBOnypRj)]=4ZxfP;=7*ca9eJ%M~ffB;Uw?=JcH0wRe80e==*3P3?t6b/jP3?*=]00sRptT6!yfE_.e0f+@g006(J?=kuK$QA@!s0I[lga88mL6)(AEQ^sL3k=Hb[vrscTFP$c0B^BaFsoRCz!X4yRqcRaNC,dx3Bi40!F=P=FX=0[s0cs+Dp[$fS9kNcxD-AKT0&G,Y*x4wYkf#U]X[zaBHCZn5COpR1O.A.wgG_IApiki1=(&]0^EeP00Dn&aP2=sje%Os1(xsM?+Ft5B7hq+Si%5+A?:2oYzly$75bnN(gFwo3Xoq^@P]V81Rwwx-J&fMg7^;zU(*1;kPv@X+XDK:fL]m!3-KW.d-$-vsensM;H=qr0tGVA*Q4.P%oNUK0,6k#z%tcoJ8.X#WC#Jkf*_L#0f8F.00H-5??qVU0su([0e==*BtSv]o6ZaCZVTze3-KW)G6DzyPf%Z3l/TJih5!Qo7uHaKXSk1~Pyk2tzOtkQ@./y+(*VPQ5P$$*g8Iu43*,d;e?dhsz(N24=#H600x~xQDyx1VBpJHcz.z_TfC&KPn4Lm+8^yA:*3/F];SNo_2tWXDL49Tj0Kk9:fB-^H[pl3Jf&e4_0Kc]Ynjj$nN[;jXhXwTF0KcdKn--.oBk2Y8e?3JuKtcck5DV)#Kre&/1?pll/:Z4-0!S~c[(PLl0uTTTa9:&Cz%XD2AOIKkbwpSMrT~NhpF7CzK6DE81]4(p00n,q)@]P72!SLQ1?uuL2:_QI20$-ZF#x@002lOtv@u3TKnWneFYSO_$Ou3HDZzbchXwHf0KcXIq#z*x0B8mEe]2H-KtcckYzym3#r!_8FX]kchzLLcB0+s/+W?3T5P$$*g8I]t1rPw*[(PLl0uTTTAYWR7#C&7te@R1.Ktlil(hKWSzy/U6ga88m7uKkNUkHhy[al;f0uTTTkY8G^z%U:LAOIKkzO]q^#1-17m.Ajdga88m7uK^Z3/jdJ00sT9t#JVeg;+Fu0fq(f006(J?]*fy1?^Zz0e==*U@e3uUup~MtwDT&0e=HmVn9IvB]BW[l/#Pp]/fm)fQSGT.QLY+#De-G0AJAn*?m%[5i^n&0_u/000DnU:u5ki3^x*20]++r)PRHlM%WkD!vgrh0AJJq+Yk@dDB6Ph7*Jmz01Nt]006I"⟩

def blockRows : Fin 4 → List AreaMap
  | 0 => decodeBlock payload0
  | 1 => decodeBlock payload1
  | 2 => decodeBlock payload2
  | 3 => decodeBlock payload3

end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14.WordData
end

section
namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open Geometry.Basic (length)

open Area.B14Part DiskCovering.N27.Lower.B14.Area

structure Cut where
  offset : Nat
  reverse : Bool
  deriving DecidableEq, Repr

def Cut.apply (c : Cut) (w : List Nat) : List Nat :=
  let v := if c.reverse then w.reverse else w
  v.drop c.offset ++ v.take c.offset

def Cut.shell (c : Cut) (k i : Nat) : Nat :=
  if c.reverse then (2*k+1-c.offset-i)%k else (c.offset+i)%k

def Cut.shellEdge (c : Cut) (k i : Nat) : Nat :=
  c.shell k (if c.reverse then i+1 else i)

def Cut.frame (c : Cut) (w : List Nat) : Pullback :=
  let k := w.length
  let offset := (w.take (c.shellEdge k 0)).sum % 14
  let slots := (List.range (28+k)).map fun i =>
    if i < 14 then
      if c.reverse then (offset+13-i)%14 else (offset+i)%14
    else if i < 28 then
      if c.reverse then 14+(offset+28-i)%14 else 14+(offset+i-14)%14
    else 28+c.shell k (i-28)
  ⟨c.reverse, slots.toArray⟩

/-- For each original fan, test just the two target sectors sharing the
mapped shell vertex. No scan of a rod graph or global face list occurs. -/
def Cut.Binds (c : Cut) (w : List Nat) : Prop :=
  let f := c.frame w
  let v := c.apply w
  v.length = w.length ∧
  (∀ i ∈ List.range 14, f.label i < 14 ∧
    ∀ e ∈ anchors i, f.edge e ∈ anchors (f.label i)) ∧
  ((cycleEdges 14 0).map f.oriented).Perm (cycleEdges 14 0) ∧
  ((cycleEdges v.length 28).map f.oriented).Perm (cycleEdges w.length 28) ∧
  ∀ i ∈ List.range v.length, ∀ a ∈ fan v i,
    ∃ j ∈ ([c.shellEdge w.length i,c.shellEdge w.length (i+1)] : List Nat),
      j < w.length ∧ ∃ b ∈ fan w j, (a.map f.label).Perm b

instance (c : Cut) (w : List Nat) : Decidable (c.Binds w) := by
  unfold Cut.Binds
  infer_instance

end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
end

section
namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open Geometry.Basic (length)

open Area.B14Part DiskCovering.N27.Lower.B14.Area
noncomputable section

def placed {w : List Nat} {s : ℝ} {z : Nat → Point} (r : Ring w s z) (i : Nat) : Point :=
  if i < 28+w.length then z i else
  if h : i-(28+w.length) < (faces false w).length then
    (r.face _ (List.getElem_mem h : (faces false w)[i-(28+w.length)] ∈ faces false w)).choose
  else (0,0)

private theorem core_placement {w : List Nat} {s : ℝ} {z : Nat → Point} (r : Ring w s z)
    (i : Nat) (hi : i < 28+w.length) : placed r i = z i := by simp [placed,hi]

private theorem face_placement {w : List Nat} {s : ℝ} {z : Nat → Point} (r : Ring w s z)
    (i : Fin (faces false w).length) (v : Nat) (hv : v ∈ (faces false w)[i.val]) :
    sqDist (placed r (28+w.length+i.val)) (placed r v) ≤ s^2 := by
  rw [core_placement r v (in_range_of_face (List.getElem_mem i.isLt) hv)]
  have hindex : 28+w.length+i.val-(28+w.length) = i.val := by omega
  simp only [placed,ite_eq_right (show ¬ 28+w.length+i.val < 28+w.length by omega),
    hindex,dite_eq_left i.isLt]
  exact (r.face (faces false w)[i.val] (List.getElem_mem i.isLt)).choose_spec v hv

theorem polygon_congr {z y : Nat → Point} (n a : Nat)
    (eqs : ∀ i, i<n → z (a+i) = y (a+i)) : polygon n a z = polygon n a y := by
  unfold polygon cycleEdges
  simp only [List.map_map]
  apply congrArg (fun xs : List ℝ => xs.sum/2)
  apply List.map_congr_left
  intro i hi
  have hb := List.mem_range.mp hi
  have hmod := Nat.mod_lt (i+1) (show 0<n by omega)
  simp only [Function.comp_apply,eqs i hb,eqs _ hmod]

theorem excludes_ring {w : List Nat} (excluded : Excluded false w) {s : ℝ} {z : Nat → Point}
    (hs : 0 ≤ s) (hU : s ≤ DiskCovering.N27.Root.upperRadius) (r : Ring w s z) : False := by
  apply excluded (placed r) s hs hU
  · intro i hi
    rw [core_placement r i (by omega)]
    exact r.unit i hi
  · intro e he
    obtain ha|hf := List.mem_append.mp he
    · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp ha
      have hb := List.mem_range.mp hi
      have hm := Nat.mod_lt (i+1) (by decide : 0<14)
      have hz := r.arms i hb e he
      change e ∈ anchors i at he
      simp only [anchors,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl
      · simpa only [core_placement r i (by omega),core_placement r (14+i) (by omega)] using hz
      · simpa only [core_placement r i (by omega),core_placement r (14+(i+1)%14) (by omega)] using hz
    · obtain ⟨⟨f,i⟩,hrow,he⟩ := List.mem_flatMap.mp hf
      obtain ⟨hi,hvalue⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hrow)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
      change sqDist (placed r (28+w.length+i)) (placed r v) ≤ s^2
      apply face_placement r ⟨i,hi⟩ v
      rwa [hvalue]
  · intro _
    rw [polygon_congr w.length 28 (fun i hi => core_placement r (28+i) (by omega))]
    exact r.shell
  · rw [polygon_congr 14 0 (fun i hi => core_placement r (0+i) (by omega))]
    exact r.lower

end
end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
end

section
namespace DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
open Geometry.Basic (length)

open Area.B14Part DiskCovering.N27.Lower.B14.Area

def ownerAt (w : List Nat) (i d : Nat) := 14 + ((w.take i).sum+d)%14
def shellAt (w : List Nat) (i : Nat) := 28+i%w.length

def «matches» (a b x y : Nat) := (a=x ∧ b=y) ∨ (a=y ∧ b=x)
instance (a b x y : Nat) : Decidable («matches» a b x y) := by unfold «matches»; infer_instance

def sectorEdge (c : Cut) (w : List Nat) (i : Nat) : Nat :=
  c.shellEdge w.length (if c.reverse then i+1 else i)

def sectorOffset (c : Cut) (v : List Nat) (i d : Nat) : Nat :=
  if c.reverse then v.getD i 0-(d+1) else d

/-- Check the two mapped shell endpoints and the two owner endpoints of
each step directly. Target face lists are never constructed or searched. -/
def Cut.Slots (c : Cut) (w : List Nat) : Prop :=
  let f := c.frame w
  let v := c.apply w
  v.length = w.length ∧
  (∀ i ∈ List.range 14, f.label i < 14 ∧
    ∀ e ∈ anchors i, f.edge e ∈ anchors (f.label i)) ∧
  ((cycleEdges 14 0).map f.oriented).Perm (cycleEdges 14 0) ∧
  ((cycleEdges v.length 28).map f.oriented).Perm (cycleEdges w.length 28) ∧
  ∀ i ∈ List.range v.length,
    let j := c.shellEdge w.length i
    let a := sectorEdge c w i
    j < w.length ∧ a < w.length ∧
    «matches» (f.label (shellAt v i)) (f.label (shellAt v (i+1))) (shellAt w j) (shellAt w (j+1)) ∧
    f.label (ownerAt v i 0) = ownerAt w j 0 ∧
    (∀ d ∈ List.range (v.getD i 0),
      let t := sectorOffset c v i d
      t < w.getD a 0 ∧ f.label (shellAt v (i+1)) = shellAt w (a+1) ∧
      «matches» (f.label (ownerAt v i d)) (f.label (ownerAt v i (d+1)))
        (ownerAt w a t) (ownerAt w a (t+1)))

instance (c : Cut) (w : List Nat) : Decidable (c.Slots w) := by
  unfold Cut.Slots
  infer_instance

private theorem perm_front {a b x y : Nat} (h : «matches» a b x y) (z : Nat) :
    ([a,b,z] : List Nat).Perm [x,y,z] := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .refl _
  · exact .swap _ _ _

private theorem perm_back {a b x y : Nat} (h : «matches» a b x y) (z : Nat) :
    ([z,a,b] : List Nat).Perm [z,x,y] := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .refl _
  · exact .cons _ (.swap _ _ [])

private theorem fan_eq (w : List Nat) (i : Nat) :
    fan w i = [shellAt w i,shellAt w (i+1),ownerAt w i 0] ::
      (List.range (w.getD i 0)).map fun d =>
        [shellAt w (i+1),ownerAt w i d,ownerAt w i (d+1)] := by
  simp [fan,shellAt,ownerAt,Nat.add_assoc]

theorem slots_bind (c : Cut) (w : List Nat) (h : c.Slots w) : c.Binds w := by
  obtain ⟨hlen,hunit,ha,hs,physical⟩ := h
  refine ⟨hlen,hunit,ha,hs,?_⟩
  intro i hi a hf
  obtain ⟨hj,hb,hpair,howner,steps⟩ := physical i hi
  rw [fan_eq] at hf
  obtain rfl|hstep := List.mem_cons.mp hf
  · let j := c.shellEdge w.length i
    refine ⟨j, by simp [j], hj, [shellAt w j, shellAt w (j+1), ownerAt w j 0], ?_, ?_⟩
    · rw [fan_eq]; simp
    · simpa only [List.map_cons,List.map_nil,howner] using perm_front hpair (ownerAt w j 0)
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hstep
    obtain ⟨ht,hsite,hpair⟩ := steps d hd
    let b := sectorEdge c w i
    let t := sectorOffset c (c.apply w) i d
    refine ⟨b, ?_, hb, [shellAt w (b+1), ownerAt w b t, ownerAt w b (t+1)], ?_, ?_⟩
    · cases hr : c.reverse <;> simp [b,sectorEdge,hr]
    · rw [fan_eq]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,List.mem_range.mpr ht,rfl⟩)
    · simpa only [List.map_cons,List.map_nil,hsite] using perm_back hpair (shellAt w (b+1))

end DiskCovering.N27.Lower.B14.RingArea.Classification.Area14
end
