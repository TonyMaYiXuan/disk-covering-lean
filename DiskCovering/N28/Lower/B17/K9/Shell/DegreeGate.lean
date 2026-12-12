module

public import DiskCovering.N28.Lower.B17.DegreePrice
public import DiskCovering.N28.Lower.B17.K9.Shell.Census
meta import DiskCovering.N28.Lower.B17.DegreePrice

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K9.Shell.NineShell.DegreeGate
open DiskCovering.N28.Lower.B17.K9.NineShell (at_key blocks)
open Root (upperRadius)
open Geometry.Basic (length)
open Classification.ActualCentral Classification.AnnularReading Classification.AnnularCensus
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

def payload : Exact.Certificate.CompactData.Payload := ⟨288, "7z 2be2mq1c7ow3390 2be2mq1c7ow3391 2be2mq1c7ow3394 2be2mq1c7ow3395 2be2mq1d39dvyuc 2be2mq1d39dvyud 2be2mq1d39dvyuf 2be2mq1d39dvyug 2be2mq1d39dvyuh 2be2ny1a8w1tid0 2be2ny1a8w1tid4 2be2ny1a8w1tid5 2be2ny7gzm3e050 2be2ny7gzm3e051 2be2ny7gzm3e053 2be2ny7gzm3e054 2be2ny7gzm3e055 2be2ny7hv24qzp0 2be2ny7hv24qzp4 2be2ny7hv24qzp5 2be2ny7hv25ddmh 2be2ny7hv25dgro 2be2ny7hv25dgrt 2be2ny7hv25zrjo 2be2ny7hv25zrjs 2be2ny7hv25zrjt 2be2ny7hv25zup0 2be2ny7hv25zup5 2be2ny7hv6kkeno 2be2ny7hv6kkens 2be2ny7hv6kkent 2be2ny7hv6kkht0 2be2ny7hv6kkht1 2be2ny7hv6kkht3 2be2ny7hv6kkht4 2be2ny7hv6kkht5 2be2ny7hv6l6sl0 2be2ny7hv6l6sl1 2be2ny7hv6l6sl4 2be2ny7hv6l6sl5 2be2ny7hv6l6vqc 2be2ny7hv6l6vqg 2be2ny7hv6l6vqh 2be2ny7iqi7cr3o 2be2ny7iqi7cr3s 2be2ny7iqi7cr3t 2be2ny7iqmmjs50 2be2ny7iqmmjs51 2be2ny7iqmmjs53 2be2ny7iqmmjs54 2be2ny7iqmmjs55 2be2ny7iqmn662c 2be2ny7iqmn662d 2be2ny7iqmn662f 2be2ny7iqmn662g 2be2ny7iqmn662h 2be2nydph88x8vo 2be2nydph88x8vs 2be2nydph88x8vt 2be2nydqcoawmd0 2be2nydqcoawmd1 2be2nydqcoawmd4 2be2nydqcoawmd5 2be2nydqcsq3nec 2be2nydqcsq3ned 2be2nydqcsq3nef 2be2nydqcsq3neg 2be2nydqcsq3neh 2be2nydqcsqq1bo 2be2nydqcsqq1bp 2be2nydqcsqq1bs 2be2nydqcsqq1bt 2be2p6dnifennzo 2be2p6dnifennzs 2be2p6dnifennzt 2be2p6dnifenr50 2be2p6dnifenr51 2be2p6dnifenr53 2be2p6dnifenr54 2be2p6dnifenr55 2be2p6jv4li7j90 2be2p6jv4li7j94 2be2p6jv4li7j95 2be2p6jw01k6wqc 2be2p6jw01k6wqg 2be2p6jw01k6wqh 2be2p6jw05zdxro 2be2p6jw05zdxrs 2be2p6jw05zdxrt 2be2p6jw0600bp0 2be2p6jw0600bp4 2be2p6jw0600bp5 2bebe1tgf62z96c 2bebe1tgf62z96d 2bebe1tgf62z96f 2bebe1tgf62z96g 2bebe1tgf62z96h 2bebe1zo1c6j4fo 2bebe1zo1c6j4ft 2bebfa5topftet0 2bebfa5topftet4 2bebfa5topftet5 2bebfac1avjda2c 2bebfac1avjda2g 2bebfac1avjda2h 2d449md8v14xruc 2d449md8v14xrud 2d449md8v14xruf 2d449md8v14xrug 2d449md8v14xruh 2d44aud60s8oth0 2d44aud60s8oth1 2d44aud60s8oth3 2d44aud60s8oth4 2d44aud60s8oth5 2d44aud6w8ao6yc 2d44aud6w8ao6yg 2d44aud6w8ao6yh 2d44aujdmyc8oqc 2d44aujdmyc8oqd 2d44aujdmyc8oqf 2d44aujdmyc8oqg 2d44aujdmyc8oqh 2d44aujeiedloac 2d44aujeiedloag 2d44aujeiedloah 2d44aujeiee827t 2d44aujeiee85d0 2d44aujeiee85d5 2d44aujeieeug50 2d44aujeieeug54 2d44aujeieeug55 2d44aujeieeujac 2d44aujeieeujah 2d44aujeiitf390 2d44aujeiitf394 2d44aujeiitf395 2d44aujeiitf6ec 2d44aujeiitf6ed 2d44aujeiitf6ef 2d44aujeiitf6eg 2d44aujeiitf6eh 2d44aujeiiu1h6c 2d44aujeiiu1h6d 2d44aujeiiu1h6g 2d44aujeiiu1h6h 2d44aujeiiu1kbo 2d44aujeiiu1kbs 2d44aujeiiu1kbt 2d44aujfdug7fp0 2d44aujfdug7fp4 2d44aujfdug7fp5 2d44aujfdug7iuc 2d44aujfdug7iud 2d44aujfdug7iuf 2d44aujfdug7iug 2d44aujfdug7iuh 2d44aujfdugtwro 2d44aujfdugtwrp 2d44aujfdugtwrr 2d44aujfdugtwrs 2d44aujfdugtwrt 2d44aujfdyvegqc 2d44aujfdyvegqg 2d44aujfdyvegqh 2d44aujfdyvejvo 2d44aujfdyvejvp 2d44aujfdyvejvr 2d44aujfdyvejvs 2d44aujfdyvejvt 2d44aujfdyw0uno 2d44aujfdyw0unp 2d44aujfdyw0uns 2d44aujfdyw0unt 2d44aupm4khrxh0 2d44aupm4khrxh4 2d44aupm4khrxh5 2d44aupm4khs0mc 2d44aupm4khs0md 2d44aupm4khs0mg 2d44aupm4khs0mh 2d44aupn00jrayc 2d44aupn00jrayg 2d44aupn00jrayh 2d44aupn00jre3o 2d44aupn00jre3p 2d44aupn00jre3r 2d44aupn00jre3s 2d44aupn00jre3t 2d44aupn04yybzo 2d44aupn04yybzs 2d44aupn04yybzt 2d44aupn04zkpx0 2d44aupn04zkpx4 2d44aupn04zkpx5 2d44c2pk5rnicl0 2d44c2pk5rnicl4 2d44c2pk5rnicl5 2d44c2vrrxr27uc 2d44c2vrrxr27ug 2d44c2vrrxr27uh 2d44c2vsndt1lbo 2d44c2vsndt1lbs 2d44c2vsndt1lbt 2d4d0ybjt3y7eic 2d4d0ybjt3y7eid 2d4d0ybjt3y7eif 2d4d0ybjt3y7eig 2d4d0ybjt3y7eih 2d4d0ybjt8defjo 2d4d0ybjt8defjs 2d4d0ybjt8defjt 2d4d0ybkok06rzo 2d4d0ybkok06rzp 2d4d0ybkok06rzs 2d4d0ybkok06rzt 2d4d0ybkooerf3o 2d4d0ybkooerf3s 2d4d0ybkooerf3t 2d4d0ybkoofdt15 2d4d0ybkoofdw6c 2d4d0ybkoofdw6h 2d4d0ybkoog06yc 2d4d0ybkoog06yg 2d4d0ybkoog06yh 2d4d0ybkoog0a3o 2d4d0ybkoog0a3t 2d4d0ybkosuku2c 2d4d0ybkosuku2g 2d4d0ybkosuku2h 2d4d0ybkosukx7o 2d4d0ybkosukx7s 2d4d0ybkosukx7t 2d4d0ybkosv77zo 2d4d0ybkosv77zs 2d4d0ybkosv77zt 2d4d0yblk4hd6ic 2d4d0yblk4hd6ih 2d4d0yblk4hd9no 2d4d0yblk4hd9ns 2d4d0yblk4hd9nt 2d4d0yblk8wk7jo 2d4d0yblk8wk7js 2d4d0yblk8wk7jt 2d4d0yblk8x6lh0 2d4d0yblk8x6lh4 2d4d0yblk8x6lh5 2d4d0yhsauixoac 2d4d0yhsauixoah 2d4d0yht6akx1ro 2d4d0yht6akx1rt 2d4d26hqc1o1ph0 2d4d26hqc1o1ph4 2d4d26hqc1o1ph5 2d4d26hqc1oo3eh 2d4d26hqc1oo6jo 2d4d26hqc1oo6jt 2d4d26hqc1pahbo 2d4d26hqc1pahbs 2d4d26hqc1pahbt 2d4d26hqc1pakh0 2d4d26hqc1pakh5 2d4d26hqc63v4fo 2d4d26hqc63v4fs 2d4d26hqc63v4ft 2d4d26hqc63v7l0 2d4d26hqc63v7l4 2d4d26hqc63v7l5 2d4d26hqc64hid0 2d4d26hqc64hid4 2d4d26hqc64hid5 2d4d26hr7hqngvo 2d4d26hr7hqngvt 2d4d26hr7m5uhx0 2d4d26hr7m5uhx4 2d4d26hr7m5uhx5 2d4d26nxy7s7ynt 2d4d26nxy7s81t5 2d4d26nxy7sucl0 2d4d26nxy7sucl4 2d4d26nxy7sucl5 2d4d26nxyc7ezp0 2d4d26nxyc7ezp5 2d4d26nytnu7c55 2d4d26nytnu7fah 2d4d26nytnutq2c 2d4d26nytnutq2h"⟩
def excludedPairs : List Nat := (Exact.Certificate.CompactData.parse payload (Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat)).getD []
def index := lookupIndex id excludedPairs
def rejected (w m : Nat) := present (keys:=excludedPairs) id index (16*w+m)

theorem count : excludedPairs.length=287 := by native_decide

def shape {ks : List Nat} (B : Block ks) := B.rows.all fun r =>
  (List.range 10).all (fun m => !(rejected r.key m) || decide (DiskCovering.N28.Lower.B17.DegreePrice.bill 9 r m<0))

private theorem shape000 : shape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block000.certified=true := by native_decide
private theorem shape001 : shape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block001.certified=true := by native_decide
private theorem shape002 : shape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block002.certified=true := by native_decide
private theorem shape003 : shape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block003.certified=true := by native_decide
private theorem shape004 : shape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block004.certified=true := by native_decide
private theorem shape005 : shape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block005.certified=true := by native_decide
private theorem shape006 : shape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block006.certified=true := by native_decide
private theorem shape007 : shape DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Block007.certified=true := by native_decide

private theorem shapes : blocks.Forall (fun p => shape p.2=true) := by
  simp only [blocks,List.forall_cons]
  exact ⟨shape000, shape001, shape002, shape003, shape004, shape005, shape006, shape007, True.intro⟩

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem physical {rev : Bool} (S : Reading 9 A.rim.size rev) (hb : C.count=17)
    (full : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hn : NormalizedCover d upperRadius) (hu : σ≤upperRadius) (span : ∀ i,A.advance i≤3)
    (hw : appendDigits "" (word A S)∈DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Census.residual) {z : Fin 28} (hz : z∈deepSites d)
    (lo : 4≤(neighbors d z).card) (hi : (neighbors d z).card≤9) :
    rejected (appendDigits "" (word A S)) (neighbors d z).card=false := by
  have key := DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Census.residual_price _ hw
  obtain ⟨B,hB,r,hr,id,_⟩ := at_key _ key
  rw [←id]
  have must := DiskCovering.N28.Lower.B17.DegreePrice.required A S hb (by decide) full ho hn hu span r (B.2.checked_rows r hr)
    (DiskCovering.N28.Lower.B17.K9.Shell.NineShell.Census.row_shape B hB r hr) id hz lo (by omega)
  have tests := List.all_eq_true.mp (List.forall_iff_forall_mem.mp shapes B hB) r hr
  have gate := List.all_eq_true.mp tests (neighbors d z).card (List.mem_range.mpr (by omega))
  cases hit : rejected r.key (neighbors d z).card with
  | false => rfl
  | true => simp only [hit,Bool.not_true,Bool.false_or,decide_eq_true_eq] at gate
            exact False.elim ((not_lt_of_ge must) gate)

end
attribute [irreducible] payload
end DiskCovering.N28.Lower.B17.K9.Shell.NineShell.DegreeGate
