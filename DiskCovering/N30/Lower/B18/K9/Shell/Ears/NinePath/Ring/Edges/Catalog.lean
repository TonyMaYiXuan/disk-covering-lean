module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges.Rows
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges.Rows
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges

def payloads : Array Exact.Certificate.CompactStream.Payload := #[
  ⟨217, r"0RdA(2:/1v5)TdyGgcQC0stjs$p/7C+]f$pii&,RnFW5+Kml(W+AZYQ*Qg@(nPLF8+F.?U$p9?(,2%iwdqe;i-@@+p0Ji@=%,sRvTM&AYh.1@y0=j4h9qx31)kEexVgR-H-NpIl04,U#Jd3C4fCAMH(v8,1!VU2XNOAyLwN.BJM(bh#Wmj0:,Dv.V)tVNH4D*lz1*b$P0X]V#09r/$#Jt^oNj^6].H^q@w1d*Z/IderO&[eGM[,]p)DDCS7&DLp1*Ct8!HK0H09p[C2%XN6ed1+%&Bj0rV=&0F&:kQQ;uzo5WPld/K961Vz:osnU;yv+%!0pvL;@u=6hRw002cM=BHmE+V?0nlO%MgP3o57Y0?D,v,1;P:wuPHx9+4yf1+ds.Z)gt;*pDiXY!r^J7Ps2G;]lO8?%RlV5Cycb2N(3a1DB~"⟩,
  ⟨217, r"0RdA(3jhJx5)TdyBvuy^0stj,2;s!M/0Q*2$]gJ3QA)mqm-ftMq(ge#S^XeLnE)%KnC7L(Pmlt+1#/K~WA~&GWq3un%E16u4lV=F5CXPcOhs1ioPZUr;qx]u-RFDzWQ_T5lUoo4I$R5Skc0rOXfRP!BC]X[R$$rHRxC0A1!B-XXSvf556(U(C/dd@Hq0mV2k[([XCEn-$N?ujv;s]yasXGdx[@Q8zo+l*cQHpaOFy0S0Iw!H.%IU+09S*0(nt;L0.3F&fGeMGMZV;OS0TaWtdc;i0/EO$-[qggR@Q!7u6M!!0/E$?iE]!FKoz*86W**)+D1yC0RA8f,i)?Qh(HR@YO=s.R&W4Tf8?/D6[7R1o5Jisu+us#Oi~a66=x1!lGU65);*KJ0a%SysFYsBD:+:HeF-GT1%HT~;NhrD1l_Ji"⟩,
  ⟨187, r"0RdA(4FmzZ77[B*Gd36(0swP00rEg@rTsh~6nt8:xeiXNhyh6OAOzoZn1B;6G,R$di,ZABVc0cQfGH80i0BV+LP/zHjdVZ;Q]8E6TgoB-0,CEky7Tc6fE3Z@,Cf-8kOGyxX/~n;p#V~.wBKWu1taYKR+?C=0Hfncs=f1FKoog@/$!%l6uSwkRG$cd0Hq+9@N!.@AO$DQE2W&WkpL+(SW:QikJIV,s(TUH4haFW0Z&uf?M!-+08[HViu~T,%7+A;Kmezy(+c~YZXXlnWEA:-g=1Z:!w:a%00NP3L^5#uRZci0=gM~~KGn@=7XSfI2g~LF?#0tH[Q0aKIiiMC1vyjzuZlhZ/yKf%Knic$W_MTa00NuTJXfn1mxe,PKmeu4*ox-XypJa%05"⟩]

attribute [irreducible] payloads

def payloadAt (k : Fin 3) : Exact.Certificate.CompactStream.Payload :=
  payloads.getD k.val ⟨0, ""⟩

set_option maxRecDepth 100000 in
theorem acceptedAt : ∀ k : Fin 3, acceptsStream (payloadAt k) = true := by native_decide

attribute [irreducible] payloadAt

def bank := Exact.Certificate.IndexedBlocks.flattenCheckedLists check
  (List.ofFn fun k : Fin 3 => certifiedStream (payloadAt k) (acceptedAt k))

theorem paid (r : Row) (member : r∈bank.val) {g a b V d x y : ℝ} (e : Edge r.cut g a b V d x y)
    (X : r.l=true → x≤3.805) (Y : r.r=true → y≤3.805) :
    (r.p.slope:ℝ)*g-V-(r.p.first:ℝ)*a-(r.p.last:ℝ)*b-(r.p.side:ℝ)*d≤(r.p.cap:ℝ):=
  sound r (List.all_eq_true.mp bank.property r member) e X Y

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Edges
