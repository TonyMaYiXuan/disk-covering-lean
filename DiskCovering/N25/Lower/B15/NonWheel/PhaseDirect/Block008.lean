module

public import DiskCovering.N25.Lower.B15.PhaseArea.Block001
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block010
public import DiskCovering.N25.Lower.B15.PhaseExtra.Block011
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block010
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block011
public import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block012
public import DiskCovering.Exact.Certificate.CheckedArrayBlocks
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
public import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec
meta import DiskCovering.N25.Lower.B15.PhaseArea.Block001
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block010
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Block011
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block010
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block011
meta import DiskCovering.N25.Lower.B15.PhaseExtra.Wide.Block012
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Model
meta import DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec

@[expose] public section

namespace DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block008
open DiskCovering.Geometry.Basic (length)

open _root_.DiskCovering

abbrev Row := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Data.check
abbrev blockSize : Nat := 107

private def banks : Array DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.SourceBank := #[
  .extra PhaseExtra.Block010.signatures,
  .extra PhaseExtra.Wide.Block010.signatures,
  .main PhaseArea.Block001.shapes PhaseArea.Block001.publication.val PhaseArea.Block001.publication.property,
  .extra PhaseExtra.Wide.Block011.signatures,
  .extra PhaseExtra.Block011.signatures,
  .extra PhaseExtra.Wide.Block012.signatures]

private def payload : Exact.Certificate.CompactStream.Payload := ⟨2660, r"00C1&0RR,@1q1?EG*k%(VE])&?_hfIZR;F0e5];TG^BR;$=7e!/8W]JdVresW$pgkU?2zPfEimSSq&Nao?hoBq!^E$1Sl~A$,[@Sl:ucin1IR-I57gG^7nNW0RVwt$?r?9m.R^7!kRPL?9BTg6r-Ru3@xrlKnGGE1~iw[hz8?bQ@9#0Qeps#AW)D7]OzzGK=1fs884z911:etyZj8wfXbNjRJ]p9ATx*tk6X^gN+?e?J+AdYtRM)d5eTToq#kPqWCQ43U.,rt2x,q7&*ruQBnXlz,eTx*9aQ(dnurOA0soAgd*bg9RwM;hY61ZT)eS,O3_MB9LG=w+2MPpb7v0]Z.ir6LR/?Qw6hQ#[2M#wST99RsvT6h9K_=]jV8nyu5D%kk+iy=jtsa5.ARGR?0H]=AqyMd.VAlFXhytM1e8Kd#2FrkY8vE5my#u0xbO(d-!TCUR[dfkNyix.f:MvW+YLHc=%:6~_4S&,K2pBnHB63n$H5cvQ;@CGQ0E(0PBakG*vT%6tKt7$;g~&mW(E.;plTaUCTA.dS5OfFZh.hv#RG-?HfVfb?iaEgW$TtO$tjIzFmHv.%gahXTm.*H+NDwsEbV1j!kpau!0uBNJ-q@.,N6,C9OJNBJ)hq&GiW6Z1pC54P1PYYYFcUZ^5D*pr2u%NgH,iupM4&j-11#FuBdi.5Q+,-fD3Q*?CsTdeq6n4i!OiFeH.R_OX9$TE]UBjbIu%XmRbJ2EK?@q0i1C!dCgqqnZNd!zBq9MfdgKYj-7))OQh/NGW)Z~.4u,7w+b1SK9T3UM1zq&WSbjYL6&JSqtRw/$f&q%dS$og^8bNSV&492VfkIZF0q[I)wQ22!z5:E7TD[45tvoQm9tjeukrKIZJXN/a*4~(W2m_)l1PK@(a7,vIOb7^NFrXkH$Ag4]yqqevASk[A#]D2BVggF=X1:1kEDvU2(4[xeKo&~.9(Tbsrc!cPfyU;_1[1h$,^!Iv3g4tD3s7PPwU]M10eB!@d)a_5#MLKZSsAUp((NE-$T~^4Y&c]Da7+XO?1_GPVtC:biSuj%HDLv]ECd;];I4n1lOP]fTL3+u2#yEq8;)O;tWT#7z_PVb0LzXQ7i9xs&:Y=)OdvQQb3).t[++9l57sx-xE5#3[2hO%#=PbQ1j+jwKr)rADF8s?[=9D+0?WYc5Ei*-D]mkwP[i3VU?q]p!UgN~MxcSPvOn+MMLZyK1D1xt0roD?2if?D-C][pwE+7*@I_9o9I0yoX~0/.01"⟩

@[no_expose] def decoded : Option (Array Row) := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Codec.decodeBlock banks payload

theorem checked : DiskCovering.Exact.Certificate.IndexedBlocks.checkArrayBlock accept blockSize decoded = true := by
  native_decide

opaque checkedBlock : DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock accept blockSize :=
  DiskCovering.Exact.Certificate.IndexedBlocks.CheckedArrayBlock.ofDecoded decoded checked

def rows : List Row := checkedBlock.rows.toList

theorem rows_checked : rows.all accept = true := by
  simpa only [rows, Array.all_toList] using checkedBlock.checked

theorem rows_length : rows.length = blockSize := by
  simpa only [rows, Array.length_toList] using checkedBlock.count

/-- The list assembler consumes the same export from packed and array blocks. -/
def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, rows_checked⟩

theorem row_checked (i : Fin blockSize) : accept (checkedBlock.get i) = true :=
  checkedBlock.get_check i

def tickets : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.bindAll rows rows_checked

def word326 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 0).take 8
def word327 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 8).take 1
def word328 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 9).take 1
def word329 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 10).take 1
def word330 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 11).take 3
def word332 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 14).take 3
def word334 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 17).take 4
def word335 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 21).take 2
def word336 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 23).take 2
def word337 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 25).take 11
def word338 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 36).take 13
def word339 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 49).take 6
def word341 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 55).take 5
def word342 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 60).take 1
def word343 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 61).take 1
def word344 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 62).take 2
def word345 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 64).take 1
def word346 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 65).take 4
def word347 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 69).take 4
def word348 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 73).take 1
def word349 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 74).take 1
def word350 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 75).take 1
def word351 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 76).take 1
def word352 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 77).take 6
def word353 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 83).take 4
def word354 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 87).take 7
def word355 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 94).take 8
def word356 : List DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Ticket := (tickets.drop 102).take 5

end DiskCovering.N25.Lower.B15.NonWheel.PhaseDirect.Block008
