module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.N29.Lower.B16.K10.DiskAtlas
public import DiskCovering.N29.Lower.B16.K10.CapPlansCore
public import DiskCovering.N29.Lower.B16.K10.CapPlansBlocks.Group00
public import DiskCovering.N29.Lower.B16.K10.CapPlansBlocks.Group01
public import DiskCovering.N29.Lower.B16.K10.DiskComplete
public import DiskCovering.N29.Lower.B16.K10.DiskFootprint
public import DiskCovering.N29.Lower.B16.Ring97Sparse
public import DiskCovering.N29.Lower.B16.RingStar
public import DiskCovering.N29.Lower.Classification.OriginalScaledTariff
public import DiskCovering.N29.Lower.B16.K10.DiskWindowGate
public import DiskCovering.N29.Lower.B16.OuterTenCatalog

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area
def deepSite (j:Fin 3):Site:=⟨10+j.val,by omega⟩
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped

private theorem cap_plans_of_shards (h : ∀ k : Fin 16, testCapShard k = true) :
    ∀ i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id, testCap i = true :=
  fun i => cap_plans_of_shard ⟨i.val % 16, Nat.mod_lt _ (by decide)⟩ (h _) i rfl

theorem cap_plans : ∀i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id,testCap i=true :=
  cap_plans_of_shards fun ⟨j, hj⟩ => match j with
    | 0 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block00.checked
    | 1 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block01.checked
    | 2 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block02.checked
    | 3 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block03.checked
    | 4 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block04.checked
    | 5 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block05.checked
    | 6 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block06.checked
    | 7 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block07.checked
    | 8 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block08.checked
    | 9 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block09.checked
    | 10 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block10.checked
    | 11 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block11.checked
    | 12 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block12.checked
    | 13 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block13.checked
    | 14 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block14.checked
    | 15 => CapPlansBlocks.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Block15.checked
    | n + 16 => False.elim (Nat.not_le_of_gt hj (Nat.le_add_left 16 n))

end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped Classical
noncomputable section
variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}
def Survives (D:PhysicalDiagram d m r) (Q:Finset (Fin n)) (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10):Prop :=
  ∃ L:Placement D Q W hk,∀ f a,footprint L.index L.pose f a →
    ∃ j,W.g ((finCongr hk).symm j)≠DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Sparse97.runs.get f a j

theorem joint (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10) (obs:Observed D Q W hk)
    (sparse:DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Sparse97.Forbidden D W hk):Survives D Q W hk:=by
  obtain ⟨L⟩:=classified W hk obs
  refine ⟨L,?_⟩
  intro f a hits
  by_contra! word
  apply sparse f a word
  obtain ⟨x,y,left,mid,right⟩:=hits
  have shell (i:Fin 10):L.label (footprintShell L.pose f a i)=v (W.perm ((finCongr hk).symm (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a i))):=by
    change L.label (shellSite (inverseShell L.pose (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell f a i)))=_
    rw [L.shell,inverseShell_eq]
  have actual (t:Face) (belongs:t∈source L.index):t.map L.label∈D.labels.1 := by
    have mapped:=Finset.mem_image_of_mem (fun g:Face=>g.map L.label) belongs
    rw [L.faces] at mapped
    exact (Finset.mem_filter.mp mapped).1
  refine ⟨L.label x,L.label y,?_,?_,?_⟩
  · simpa only [Finset.map_insert,Finset.map_singleton,shell] using actual _ left
  · simpa only [Finset.map_insert,Finset.map_singleton,shell] using actual _ mid
  · simpa only [Finset.map_insert,Finset.map_singleton,shell] using actual _ right
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
def ids : Exact.Certificate.CompactData.Payload := ⟨1562, "!sBiyGOGkAQAKCQoJBwcHCAcHCAcHCAcHBgYHBwYHBwcHBwcGBwcGCAcIBgYGBgYGBgYGBgYGBgYGCAAAAAAAAAAAAAAACwAAAAAACwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACwALAAAABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwAHAAcABwDWl_z_v_v_v_8gf52_z1_kT-af5q_nL-dP51_kL_Yn-zv7R_tr-3P7d_t_-4f7l_uj-6_7KUTVFtRdUXlGJRnUalGxRtUb1HBRxUdVHdR4UeVHpR7URlMdTIUyVNZTXU2VNtThU5FOpTsU7lPFTyU81PRT2U-1LxU-VP1UBVBVQ1URVMVT1VZVZVWlVtVcVXlV9VgVYVWJVE-I3xH-JHxL-JnxR-KXxX-LHxf-MHxi-Mfxm-Nfxv-OPxEVxVcpXLVzFc5XPV11dhXcV3Vd5XfV4leNXkV5VeZXoV6Ve9X5V-lb1Y_WQFkJZDWRVkZZIWSVkpZLWTFldZbWXVmxZuWclnRZ1WdlnhZ6We1jz5e_L75zfOf50_Ov52fPX57_Lxa_WzVs9bQW1FtlbcW3lt9bhW4luNbnW6VupbrW7Fu1b4W-Vvpb7WvFz1c_XQV0RdHXSl1BdSXVF1ddYXWV1pdcXYV2JdkXZV2ZdnXaV2pdyXdVzz6f_UD6g_UL6ifUX6jfUf6kfWX6zfWj60_Wr62_W76eL3y-Ivjr6K-ovwL8S_Gvzr9C_Wv2r9y_gv4r-S_sv8L_K_0v9r3jCKwjMI7CQwksJjCewsMLTC2wvML7DSw1sNjDew4MOrDuw8MPTD2wegPgH4EICGBFAjARwJAEkCYBNAoAUQKYFQCqBWArgYAMYGQDKBnA0AaQNgG4DeBwA4gcgOYHYDuB4A9AewHgL0F-DABggwgYYMQGSDKBlgzAZoM4GeDQBog0ga4NkG0DbBuA3QcAOMHIDlBzA5wdAOkHUDrB2A7QdwO8HgD4B8g-gfYLxjEYxWMZjHYyGM9jQY0WNJjTY1GNVjWY12NhjZY2mNtjyY9GPpi9ZPmUBlCZRWUZlHZSGUplPZUGVJlTZVGVVlXZWGVtleZZGWdloZaWWplsZbWW5lvZcGXJl0Zd2Xll7ZPQn4UAKCFCCiBRwpAUoKWFMCmhTwqAVEKmFVCthXAroV4K-FhCxBYwsgWULMFnC0hbAtoW4LeFxC5BcwugXYLuE8Zv2cFnCZxWcZnHZyWcpnNZzmc9nQZ0WdNnUZ1WdZnXZ2WdpnbZ3Gd1npZ7Ge1nuZ72fFnyZ82fRn1Z-GcFpCaQ2kVpGaR2khpJaTWk5pPaUGlFpSaVGlVpXaWGllpaaW2lxpdaXml9pgaYWmJpjaZGnNp0admndp4ae2jxrKay2s1rOaz2tJrTa32uFria42uhrpa62uxrta72vBrxa8mvNr0a9WvZr4a-Wrxs9bPm0BtBbRm0dtMbTm1BtRbV21htcbXW15tfbYm2NtkbZW2ZtobaW29t4beW3ts9bvm8BvBbw28RvGbx28hvJbym85vSb1G95vgb5W-dvob6W-tvtb7m-9vwb8W_hv6bwXENxEcR3EhxLcTHE1xOcUXFJxTcVHFVxXcWHF5xkcZXGZxocaXGpxrcbXG5xwccXHJxzcdHHhx6ce3D4N-HADghww4gcUOMHHDkhyg5gc8OgHRDqh1g64dgO0HbDuB3Q7wd8PCHiDxh5A8wecPQHrD2B7g94fAPiHyD5h9Q-wfcPwH5D9hvHL5y_cwHMFzCcx3M1zQc03NVzWc33OBzjc5HOdzoc6XOpzrc7HO1zvc8HPJzzc9HPVz2c-HPlz6c-3L50_dQHUF1CdRXUZ1HdSHUl1KdS3Ux1NdTnU91QdUXVJ1fdYXWV1ndaHWl1rdbXW51vdcHXF09EfiQBIIkMSKJGEjiSBJIk4SiJSEpiVBKolYSuJYEsiWxLgl0S8JfEwiYhMYmQTKJmEziaBNImsTYJtE3CbxIX3E-433H-533Q-7f3d-7_3g-8_3p--H3y--n31-_H35-3jt67fO37uA7gu4TuG7iO4ruM7ju5DuS7lO5buY7pu6ruu7sO7Lu07uO7ru-7f_kb8j_lT8q_mf80fm784_nX89fjwV6K_FgCwRYQsMWKLGFjiyBZQssWYLOFoi0hagtUWsLYFtC3Bbot4W-LhFyC5hc4ugXSLrF2C7hd4vEXkL1F7C9xfAvoX2K8GejPhoI0YaONLGmDThp41AaiNSGpjWBrQ1sa6NeGvjYRsQ2MbKNmGzjaRtQ2sbYNtG4DchuY3QbqN2G8jexng74d-PEHjDxx5I8oecPPHoD0R6Y9QeqPXHsD2R7Q9se4PdHvj4B8I-IfGPnH0j6h9Y-wfaPuH3j8B-Q_MfqP2H7j-B_I_sd4Q9IfEPyIBEIiGREIikRiI5EgiSRKIlkTCJpE4ieRQIokUiKZFQiqRWIskWyLhF4i-RhIxEZCMpGYjORpI1EbCNpG4jgRxI5EcyOpHYjwR5I9kPSXxL8mATBJhEwyZZMwmcTPJoE0SaRNMmoTWJrk2CbJNom2TcJvE3ycZOUnMTnJ0k6idZOwnaTvJ4E8SeRPMnoT1J7k-CfRPsl6U-KflQCoJUIqGVFKjFRypBUkqUVNKnFTyqBVEqmVUKqlVirJV0q-VgKwlYisZWQrKVmKzlaCtJWorWVxK5FcyuhXUruV4K9lPC3pb4uAXBLhFwy4hcUuMXOLnl0C6JdMuoXVLrF2C7Jdou6XeLwF4S8ReMvIXmLzl6S9RewvaXuL3l8C-JfMvoX1L7l-C_Jfov2W8MgmQjIZkQyKZGMjmSDJJksyYZNMnGTzKJlIymZUMqmVjK5lgyyZaMtmXTLxl8zAZiMxmZDMpmYzOZoM0majNZm4zgZxM5mdDOpnczwZ5M9mPDXpr41-bBNhGwzYhsU2QbKNlmzTZxtQ2sbYNum3jb5uA3EbjNyG5zdBuk3UbrN2G7jd5vA3kb1N7G-DfJvo32a8OenPjn50E6EdEOinRjo50g6UdMOmnTjp51A6idSOpnVDqp1Y6udYOsnWjrZ1w66deOvnYDsJ2I7GdkOynZjs52o7WdtO3HbzuB3E7kdzO6HdTux3g7yd6O9nPD3x78-AfBPhHwz4h8U-MfHPkHyT5R8s-YfNPnHzz6B9Y-yfbPuH3T7x98_AfhPxn5D8p-Y_QfpP1H6z9h-4_efwP4n8j-Z_Q_qf2P8H-T_R71B8g_QgIQUISENCKhGQkISUJSEtCahOQnoUUKSFVC0heQvoYEMKGJDIhlQzIZ0NCGlDWhsQ2obkN6HBDihyQ6IdUOyHdDwh5Q9oPEXyL9GAjCRhoxEYyMdGQjJRlozEZqM5GejQRpI00aiNZGujYRso20biN1G8jfRwo4kcyOdHQjpR1I60dqO5HejwR4o8keaPRHqj2R7o-UfSPtF4k9SfJP0oCUFKElDSiJR0pCUtKYlNSnJT0qCVJKmlUSqpVkrCVlK0lbSuJXUryV9LAlhSxJY0siWVLMlnS0JaUtSWtLYlvS4JckuaXRLql2S7peEvKXpL2k8TfJv04CcFOEnDTiJxU4ycdOSnKTlpzU56dBOinTTqJ1U6yddOwnZTtJ308KeJPGnlTzJ509ie1PcnvT4J8U-SfNPon1T7J90_CflP0n7Tefr39ffr_9gfsH9hfsP9ifsX9jfsf9kfoA"⟩
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Ports
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.OriginalArea
open DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot (q)
open scoped Classical BigOperators
noncomputable section
variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}
variable {W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {hk:k=10}
omit [NeZero k] in
theorem lower (P:ShellPatch (positiveOwners d) Q D.labels.1) (sz:P.size=10) (q13:Q.card=13)
    (A:Full D Q v o) (Y:Measured A) (auto:Autonomous d m r D.labels Q) (M:CappedMinimum 29 n r d)
    (cap:r≤(Root.cap:ℝ)) (hn:n=29) (sixteen:(positiveOwners d).card=16) (T:Orientation D.labels) :
    (137/5)*(Root.cap:ℝ)^2-10*(faceCap:ℝ)*r^2≤∑ f∈onBlock D.labels.1 Q,raw T d f:=by
  let K:=DiskCovering.N29.Lower.B16.Classification.SixteenRingStar.kept A
  let F:=onBlock D.labels.1 Q
  obtain ⟨count,_,total⟩:=DiskCovering.N29.Lower.B16.Classification.SixteenRingStar.account A M T sixteen hn
  have rawTotal:(∑ f∈K,raw T d f)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.rawNet A:=by
    have eq (f) (mem:f∈K):area T d f=(q:ℝ)^2*raw T d f:=by
      have real:=(Finset.mem_sdiff.mp mem).1
      rw [area,raw,dite_eq_left real,dite_eq_left real]
      simp only [tripleArea,p,scaled_orient];ring
    have same:(∑ f∈K,area T d f)=(q:ℝ)^2*∑ f∈K,raw T d f:=by
      rw [Finset.mul_sum];exact Finset.sum_congr rfl eq
    have pos:0<(q:ℝ)^2:=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
    exact mul_left_cancel₀ pos.ne' (same.symm.trans total)
  have sub:F⊆K:=by
    intro f hf
    obtain ⟨real,inside⟩:=Finset.mem_filter.mp hf
    refine Finset.mem_sdiff.mpr ⟨real,?_⟩
    rintro removed
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp removed
    have win:D.owner j∈positiveOwners d:=D.listed.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have own:D.owner j∈f:=eq ▸ (by simp [side]:D.owner j∈side D A.third j)
    exact Finset.disjoint_left.mp auto.nonowners (inside own) win
  have faces:F.card=14:=by have h:=P.face_count;change (onBlock D.labels.1 Q).card=14;omega
  have rest:(K\F).card=10:=by rw [Finset.card_sdiff_of_subset sub,faces];change (DiskCovering.N29.Lower.B16.Classification.SixteenRingStar.kept A).card-14=10;omega
  have budget:=Finset.sum_le_sum (s:=K\F) fun f h=>raw_cap T M.covering (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
  simp only [Finset.sum_const,nsmul_eq_mul,rest,Nat.cast_ofNat] at budget
  have sum:=Finset.sum_sdiff (f:=raw T d) sub
  rw [rawTotal] at sum
  have floor:=DiskCovering.N29.Lower.B16.Classification.SixteenNet.original A Y M cap sixteen
  norm_num [DiskCovering.N29.Lower.B16.Classification.SixteenNet.target] at floor
  change _≤∑ f∈F,raw T d f
  linarith only [floor,budget,sum]

def corner (L:Placement D Q W hk) (f:Face) (j:Fin 3):ℝ :=
  if deepSite j∈f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f.map L.label) (L.label (deepSite j)) else 0

theorem each (P:ShellPatch (positiveOwners d) Q D.labels.1) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (L:Placement D Q W hk) (j:Fin 3):∑ f∈source L.index,corner L f j=2*Real.pi:=by
  let x:=L.label (deepSite j)
  let α:=fun g=>if x∈g then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g x else 0
  have corners (f:Face):corner L f j=α (f.map L.label):=by
    simp [corner,α,x]
  simp_rw [corners]
  rw [←Finset.sum_image (Finset.map_injective L.label).injOn,L.faces]
  unfold α
  rw [←Finset.sum_filter]
  exact (B.star _ (L.deep _ (by dsimp [deepSite];omega))).2.2

theorem balance (P:ShellPatch (positiveOwners d) Q D.labels.1) (B:DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (L:Placement D Q W hk) (prices:Fin 3→ℝ):
    (∑ f∈source L.index,∑ j,prices j*corner L f j)=2*Real.pi*∑ j,prices j:=by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←Finset.mul_sum,each P B L,mul_comm]
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Area
namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer
open scoped Classical
noncomputable section
variable {n k:ℕ} [NeZero k] {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {v o:Fin k→Fin n} {hb:(positiveOwners d).card=16}
def Active (D:PhysicalDiagram d m r) (Q:Finset (Fin n)) (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10):Prop :=
  ∃ L:Placement D Q W hk,¬forbidden L.index ∧ ∀ f a,footprint L.index L.pose f a →
    ∃ j,W.g ((finCongr hk).symm j)≠raw DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Sparse97.runs.get f a j

theorem original (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (W:DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hk:k=10)
    (wordPrice:DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Active W.g hk) (joined:Survives D Q W hk): Active D Q W hk:=by
  subst k
  obtain ⟨L,paid⟩:=joined
  refine ⟨L,?_,paid⟩
  rintro ⟨kind,h,c,real⟩
  obtain ⟨⟨ext,f,a⟩,miss,measured⟩:=wordPrice
  obtain ⟨z,hz⟩:=retained ext miss
  have word_eq:W.g=raw (word z) f a:=by
    funext j
    have same : (finCongr (show 10=10 from rfl)).symm j=j := Fin.ext rfl
    simpa only [word,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Cover.atWord,hz,same] using measured j
  obtain ⟨g,b,transform⟩:=relative f a (reverse L.pose) (start L.pose) h c
  obtain ⟨e,memb,nonzero⟩:=every_pattern z g b kind
  let s:=side g b e
  let t:=index s.1 s.2
  have code:0<witness z t:=nonzero
  have resolve:=cycles z f a t
  have neg:negative (raw (word z) f a) (side f a (piece t)).1 (side f a (piece t)).2
      (cycle (word z) (witness z t) f a)=true:=by
    simpa [checked,ne_of_gt code] using resolve
  have trueEdge:
      v (W.perm (oldShell f a s.2))∈neighbors D.labels.1 (v (W.perm (oldShell f a s.1))):=by
    obtain ⟨t,actual,u,vv⟩:=real e memb
    have lift:=Finset.mem_image_of_mem (fun t:Face=>t.map L.label) actual
    rw [L.faces] at lift
    have ne:=proper h c kind e memb
    have different:shellSite (side h c e).1≠shellSite (side h c e).2:=
      fun eq=>ne (Fin.ext (congrArg (fun v : Site => v.val) eq))
    have ed:=adjacent_of_face (Finset.mem_filter.mp lift).1 (L.label.injective.ne different)
      (Finset.mem_map.mpr ⟨_,u,rfl⟩) (Finset.mem_map.mpr ⟨_,vv,rfl⟩)
    rw [L.shell,L.shell] at ed
    have align (j:Shell):oldShell f a (oldShell g b j)=shellMove L.pose (oldShell h c j):=transform j
    change v (W.perm (oldShell f a (oldShell g b e.2)))∈neighbors D.labels.1 (v (W.perm (oldShell f a (oldShell g b e.1))))
    rw [align,align]
    exact ed
  have edge:v (W.perm (side f a (piece t)).2)∈neighbors D.labels.1 (v (W.perm (side f a (piece t)).1)):=by
    rcases pair_index g b kind e memb with ⟨x,y⟩|⟨x,y⟩
    · change v (W.perm (oldShell f a (piece t).2))∈neighbors _ (v (W.perm (oldShell f a (piece t).1)))
      rw [show (piece t).1=s.1 from x,show (piece t).2=s.2 from y];exact trueEdge
    · change v (W.perm (oldShell f a (piece t).2))∈neighbors _ (v (W.perm (oldShell f a (piece t).1)))
      rw [show (piece t).2=s.1 from x,show (piece t).1=s.2 from y];exact neighbor_symm trueEdge
  have recovered:=sound (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.phase W) (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.ChordWindow.local_bound W M cap edge) (cycle (word z) (witness z t) f a)
  rw [word_eq] at recovered
  exact Bool.noConfusion (neg.symm.trans recovered)
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Window
