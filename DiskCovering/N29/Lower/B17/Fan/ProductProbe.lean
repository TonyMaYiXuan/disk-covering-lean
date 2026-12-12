module

public import DiskCovering.N29.Lower.B17.Fan.Ledger
meta import DiskCovering.N29.Lower.B17.Fan.Ledger
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample
open DiskCovering.Exact.Certificate
def wordIndex : Nat := 6516
def word : List Int := [0,2,3,4,4,6,7,10,12,15,17]
def size : Nat := 15
def tablesPayload : CompactStream.Payload := ⟨1024, String.intercalate "" [
    "0^8S*009Vq6cZ5+R~i,,08%0~^9F50zheXhtIgACPF0$utPHD9YSmPg/JjegS^HlAf~;_v1.zJMRd$vuSn9M5r[lyyCc3(BP?szx1d&zf)r6v_qN:7xu(/gs",
    "0azMpxGJmJD#~S5*A,Z$O,m_HucS=^StZzRb9$.UDz,6I@Z41zS%WIEQmn0I%hgsaRYh]D,zt%3l~&a^B_SY^r7xi5T4f~WRMxtw$0~Y0p]tcW?,,m29m/Td",
    "so$+sqg2]59=wf_Du]QLj[cvy0iW,ks2:$1)KoqoBtEJ*s*-^S,c;FZQbc-B8mSItB@&jKRRxx+S@*wgn$JZ#BPwR?(x&m*@oh;1)dnP~c;yQip*S=]QBbTx",
    "3?b=kDe&b~4%F~EG/VB^Z.tP]AtGO4H[/A&skpdPAC&0LJcDX;qMiliiEU3BQ/wL-EGfm9W/Ry/1uwg5Dle7o)2ShzQnqBIV5xkeXonQYr8XYQr%IcjrmjIv",
    "9#c&S#R93FN;e]4T$L+u.[i#_qtJ06&]8@ys:[W5N;XNLxb,jCOiXH+#HIjIbG%ahl(32?lFC#ok#wadAU7c^NTSA_^He@Y6p*5*[6?E^l_tq[sY:vQt)iue",
    "sY)4AVAP+rB5f*5uaBt(=gI@JL6D)fsLCc$7gTp#BTGs[dXlNt/VeK/QfRKEt^/%oLU&Y-H6ITO[!9]G$VndcP^uX0ov4*!H3w8%H67uqXljrmq(Iq7u~H/9",
    "eQqfa:O1mOA:^uKVL$JTU)aDNs-DkLAuZG[6%]Osu7ZqDqmXe%VNu-0b(pB~syUKW2UQwZ#Zyv=4(X9M9*/6S1p5p6=[Zn-S7_4zQC:)*u@(e)Gp?KS)fywJ",
    ";Q)EhqN-I4wecmAbc3nS@t;X_(!a]MO_9[-)Hl]BY^0_tilbE%kwu.TUgo09sHfFYJCsWTKzhC)bV4w51Rfxu]u@tHl7d:*j_bylQ2EZG],_+6CXdufMH2Vw",
    "AySD0p~7uM5z(.sf$&Jh+qhTmtF6^[[WldR.4&9dH!QYg3&r&N+vr@(uWp]iK9N(*+$Dx2eEf)8y1k0#tg$/-Jj*2fpG)CO*B:rLKILNDls^RBO71eAi!ixj",
    "7LE9yLPCq;HA8ZGn!?XTN^@Hib4b!:Mc(D@sN-7eDC_]2,k28,[!uesYkWP(f%p6]4XjRl=on0CGqklyQG2d5x%6uN7u]HvxsQij(kD7paAt^COnpr(+OT6W",
    "de2t.1+a_*aD.VbS0End:z&/=JMRwcadpECjc!]xK@iNv]QXevFveUI$~)d*u[fOSbw04.pdq?8w_ry5V-S:Qakf]kL=H^D$4oFB7NOq(ilqtsYmCIv[uAkZ",
    "+=8]dQsjRG[yYDg[v*RJCfT1I,3iFBM;czkMxPANNre.ZZCNg[6C@JJx4?sppW+eUp$g$YrxZ.=HUZv41V+Ifw@[OqOA,tAj:#;UeTqQmJ.mUM0r%-B8pz&a",
    "3_.OS5gZ6_&jjKHW=K^(,8HN[XXLl-xQSaijGk_r[5E):((:kwwHuqUH*!QYd]-GLd[;&6/:&[2ekC]U]NeYIe()wW@,Z:E8Z?N-(729IsvvY&wcLr30Kb#s",
    "TSznJ/v(($3#74&:c,c0]OSOG.Ybp#5-thX@kGUrkR;i:[GX3p-Lpw;1X(x7x3p*InKCaB/ulgyFnGmXY4LI1G93W!M.H::-S^]%ochJ!m~WCnky+ii@Z+,z",
    "6A_#T+mVZlX0PWtZ%S#s%Em!*PylfV#uoNayeCFsICji&.lw&$&2!My+?;D=]B[%-RfbrBbb$$?9^w2(Sd]=Sc?Lhe*$=WYb$mR*9*tmFnKN6u:)tTxtc:qW",
    "Drq4LnB*I#d@?Tu4KWo6F^O!@/%95Ps1=5=&wMhR,g;H]b[/;&2XPRB5D&aU9d!+lc:vFN,0OtH0/^vYfRcjZVC*X;cgBp41v:2KhBi&bw&-BvC)&G1a[Wh&",
    "uvwbkNyp:HT74JpQG8v5R;ud:cQ/h2N1I*ukHk&oHtlI@n[6CSM=y95[If&8/tSWM7];J:acNscMnGa6/JYihTm8$9OwM,yi+Db+]%T)~gRe2_WiQUa7CCzZ",
    "ZW0K9Ag7yRV5_@4uU$C^Elr:lQ3ZB^WtsMlDCt_ai.VUH]%&)Ar:zW_c~E^+g)Q;EPQh%v[YV89UoB!%r495?9NXfOq_t-HOpO(G,Q!MRJUMjZ.^DpeC)4.h",
    "i3.6A%Qph~0dt-%m&c-VX7S?dDEAAhkFKMu(/$m+JO3QwfFqzECZ(8&%8H*h8ktJ#/FD3ME%Qf~z3;e4y5Fd^x/4q+SO;48b@/n,nMU#$OTxhkfK;1cKo1?P",
    "Zu4g8*)*C$%mfnKJ;rEfo+5wIlyz=wJ%by45$FELhEX4EjH_-F9_JkHN%riFw78A$;,JqO=4btidUYc]ZKX=t0UGeMVdY07]5fm*WJ5BkG9NxN4e^KGve8@a",
    "7ewi,*FlNp]jKQJxuW*#/!T3g5UH[J5Kd,ln4XNMjEy/BuS^FtTIYOeV2reKsV)clBX!g)yKS+2J+7_E2r~(k:r8?Ooa#)e42nSvQA~VTSNn[.j2t(78Z@Y4",
    "waGV$e44e^wY$[rclr+c%cnvaOa*3C21iC@wx&L=Ei~pfz9zHA8d3b(WNiut=t/I4fW79Ts(s!dJdoOlOJrw]W/0wYJElI:Fa@o_W+!y!z[h/NvN~Jbq?7M8",
    "O7y8rQd+(gs:S,/Bk-r$$X]H?ILF7([25E1#Ynux$ix=i$hX50p.hg,l?cbkQeMvN&~R7UsV%6v[C2k9G2k6BzcHWhQ^~c!F%Voa._lWtlr8X]x@90/CMaO(",
    "2yd!FZ![TevSS1WH_q_lY?COH4r~IR)8uQHYAuXvT4_m4TkGiS1I;[0AFBzIjC8H!xEb,g:9$3^x*4/YuYW1A-jNy*nvtsmrc4Q@Iiv~US8t(acvm^#D7oGF",
    "=D9ECsu=kWjhBASz:SC-W[B)$jZ-t!t@;$O9z](tjR,*vvwZaJD3T1M+=xa5fZLQ.H/NoW*ZSnyfY&XY]m9k%)9TFB(9,W9Wfaks&!lkB7tSrHCL/LqVZxh,",
    "8$vr9oSP*(&)u5(8nrZ.4H_qlR::M]8Zb4QJDLopz2lkh[J&R9jDcbnD,1q#ihd26&3tkVgAHglMGOs9O*FzydQBuq00#]eO!Rw/!p!3DyGTsZLZ+]L/ExA]",
    "R:r=*vROvC#-WCp#fG9dk57h^28i9pw.dwfaJ~k1Mrep88zx+(%UQlzT^BcKvsqk29K%-yP!BUx!%Ms)gfmE*Kqf-%b2~qi%7ZtzE]xMM.0~H]gkLBDc%h6g",
    "sq7i6QK+a%81bhfqZz5CNuj%$Rym*En?H,g(V1q6%So3+fPdeWVt]S-IBFOSboyz_X!+!61ZcQQ..e*_XGmCQGG?ie,OgrA.RACtn12!Nf*M~(Gx!/n8W,rA",
    "u$llq%uN~U[K:+~FQqc-Z!rJA5W;,Lxd@ot&]z1,w9iq]EBMZU&3RzXU(7F9dI$aYh7W;_H3om2c9%wc/5Yyz-09^MV4;.RCRq6f^9(~p^4rV3oqYL$QJjh4",
    "Yw;./m=uiD-g[H2!y%PSsDIy,U.Nz)2xg~,Is^57Wx!HqMrEq9;8s#!::u~!m*kd([I&[oYFim/nN2bot(iV*hyD3B03"
  ]⟩
def tables : Array (Array Int) :=
  let flat := tablesPayload.decode.getD #[]
  Array.ofFn (n := 4) fun i => flat.extract (256 * i.val) (256 * i.val + 256)
def steps : List DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.Step := [⟨0,0,2,0⟩,⟨1,2,3,1⟩,⟨2,3,4,1⟩,⟨4,4,6,2⟩,⟨5,6,7,1⟩,⟨6,7,10,3⟩,⟨7,10,12,2⟩,⟨8,12,15,3⟩,⟨9,15,0,2⟩]
def fullCredit : ℚ := (762621616658922273083/12500000000000000000)
def upper : ℚ := (98129766657287527517903501349602888465066243/4096000000000000000000000000000000000000000)
def diagonal : Int := -369496764
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample
end

/-! Closed min-plus replay for the actual nine fans of original word 6516.
The two priced geometric inequalities are displayed at the point of use. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample
open DiskCovering.N29.Lower.B17.B17Unit22 (codeAt words)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct

def first := steps.head!
def rest := steps.tail

theorem source_checked : words[wordIndex]?=some word ∧ codeAt wordIndex=5 ∧ validFaces word=true ∧
    first::rest=steps ∧ steps.all (physical word)=true ∧
    (steps.flatMap slots).Perm (1::ordinary) ∧ joined first.last rest first.first ∧
    tables.size=4 ∧ (∀ M∈tables.toList, M.size=(size+1)^2) ∧
    (∀ s∈steps,s.table<tables.size) := by native_decide

theorem trace_checked : lower (matrix size tables first.table) (rest.map (fun s => matrix size tables s.table))=diagonal ∧
    upper+881/10000<2*price*(31415/10000)+(diagonal:ℚ)/unit := by native_decide

def inBin (k : Fin (size+1)) (x : ℝ) : Prop :=
  (ownerGrid (size+1) k.val:ℝ)≤x ∧ x≤(ownerGrid (size+1) (k.val+1):ℝ)

/-- Both occurrences of a physical owner use one bin. The only local price
hypothesis is its actual two radial intervals and the charge of those faces. -/
theorem real_lower {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {K : DiagramLabels n} {t : TurnBox 17} {label : Fin 29 ↪ Fin n}
    (freq : Recurs d mark r K) (L : CappedMinimum 29 n r d) (coarse : (10/49:ℝ)≤r)
    (cap : r≤(Root.cap:ℝ)) (H : StrictArcFamily (rimOrder label) d t)
    (real : ∀ j : Fin 39, labelledTriangle label (fs word j.val) ∈ K.1)
    (localPrice : ∀ s∈steps,∀ a b, inBin a (length (scaled d label (owner s.first).val)) →
      inBin b (length (scaled d label (owner s.last).val)) →
      (value (matrix size tables s.table) a b:ℝ)≤(unit:ℝ)*charge word (scaled d label) s) :
    (upper:ℝ)+881/10000 < interior word (scaled d label) := by
  obtain ⟨_,_,vf,split,_,perm,cycle,_⟩ := source_checked
  have D := from_original word freq L.covering cap H vf real
  obtain ⟨idx,ok⟩ := owner_bins D L coarse size
  have perm' : ((first::rest).flatMap slots).Perm (1::ordinary) := by rwa [split]
  have lowerReal := funded size D tables idx first rest perm' cycle
    (fun s m => localPrice s (split ▸ m) _ _ (ok _) (ok _))
  rw [trace_checked.1] at lowerReal
  have gap : (upper:ℝ)+881/10000<2*(price:ℝ)*(31415/10000)+(diagonal:ℝ)/(unit:ℝ) := by
    have lifted : ((upper + 881 / 10000 : ℚ) : ℝ) <
        ((2 * price * (31415 / 10000) + (diagonal : ℚ) / unit : ℚ) : ℝ) :=
      Rat.cast_lt.mpr trace_checked.2
    push_cast at lifted
    exact lifted
  have pi : (31415/10000:ℝ)<Real.pi := by linarith only [Real.pi_gt_d4]
  have shift := mul_lt_mul_of_pos_left pi (show 0<2*(price:ℝ) by norm_num [price])
  linarith only [lowerReal,gap,shift]

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample
