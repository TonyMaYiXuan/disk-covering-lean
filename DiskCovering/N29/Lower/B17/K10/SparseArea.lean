module

public import DiskCovering.N29.Lower.B17.K10.EightFilter
meta import DiskCovering.N29.Lower.B17.K10.EightFilter

@[expose] public section

section
section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
open Central.Classification.SeventeenCentral
def original : Central.Classification.SeventeenCentral.Catalog.Root := ⟨3,1,452,2,1,2⟩
def actualWord : List Int := [0, 2, 4, 4, 4, 4, 5, 8, 11, 14, 17]
def originPair : Central.Classification.SeventeenCentral.Annular.ShellSlot×Central.Classification.SeventeenCentral.Annular.ShellSlot:=(0,2)
def walk : Witness:=⟨13,8,9523641122926038925⟩
def rejectStart : Fin 17:=0
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open scoped Classical
noncomputable section
def actualPattern : Fin 471:=⟨original.pattern%471,by omega⟩
theorem sample : original∈remainingRoots ∧ actualWord∈DiskCovering.N29.Lower.B17.B17Unit22.words ∧
    criterion actualPattern (ear original) actualWord originPair.1 originPair.2 walk.start walk.steps.val=true ∧
    accepted actualPattern (ear original) actualWord walk=true ∧
    criterion actualPattern (ear original) actualWord originPair.1 originPair.2 rejectStart walk.steps.val=false ∧
    accepted actualPattern (ear original) actualWord {walk with code:=2}=false := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
theorem not_sample {T : Placed D src} (P : Drawn T) (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) (which : src=original) :
    T.word≠actualWord := by
  intro word
  have pattern : T.pattern=actualPattern:=Fin.ext (by rw [←T.original_shape,which];decide)
  have gate:=no_shortcut P cap originPair.1 originPair.2 walk.start walk.steps.val
  have path:=no_path P hr cap walk
  rw [pattern, congrArg ear which, word] at gate path
  simp only [sample.2.2.1, sample.2.2.2.1] at gate path
  cases gate

structure Filtered (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends SourceNetworks D Q hb cover where
  paid : ∀ E : EarOffset (origins D hb) frame cumulative,
    let C:=toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    ∀ src∈entries key (actualIndex C E),
      ∃ (b : Bool) (H : PhysicalDiagram (centers b d) (marks b mark) r),H.labels.1=D.labels.1 ∧ H.labels.2=border b D.labels.2 ∧
        ∃ T : Placed H src,T.word=usedWord b (word E) ∧ Nonempty (Drawn T) ∧ gate T.pattern (ear src) T.word=false ∧
          (∀ s : Witness,accepted T.pattern (ear src) T.word s=false) ∧ (src=original → T.word≠actualWord)

theorem original_filter (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (net : Nonempty (SourceNetworks D Q hb cover)) : Nonempty (Filtered D Q hb cover) := by
  obtain ⟨C⟩ := net
  refine ⟨⟨C, ?_⟩⟩
  intro E
  dsimp only
  intro src hit
  obtain ⟨_,b,H,f,e,T,id,⟨P⟩⟩:=C.actual E src hit
  exact ⟨b,H,f,e,T,id,⟨P⟩,survives P cap,no_path P L.covering.1 cap,not_sample P L.covering.1 cap⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PairLabels PhysicalDiagram Rim cycleNext positiveOwners)
open Geometry.Basic (cross length vsub)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SwitchMatrix
open DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}

/-- The tight rational area charge is paid on a common true face witness. -/
theorem sharp_face (L : CappedMinimum 29 n r d) (Y : Orientation D.labels) (f : Finset (Fin n)) (inc : f∈D.labels.1) :
    DiskCovering.N29.Lower.Classification.OriginalArea.raw Y d f≤(ownerFaceArea:ℝ)*r^2 := by
  let t:=Y.val ⟨f,inc⟩
  have id:=(Y.property.1 ⟨f,inc⟩).1
  change ({t.1,t.2.1,t.2.2}:Finset (Fin n))=f at id
  obtain ⟨z,_,bounds⟩:=D.face_rods L.covering inc
  have close (i : Fin n) (h : i∈({t.1,t.2.1,t.2.2}:Finset (Fin n))) : length (vsub z (d i))≤r:=
    Geometry.Rod.TwoLayerBoundaryCount.length_le_radius_of_sqDist_le L.covering.1 ((sqDist_swap z (d i)).trans_le (bounds i (id ▸ h)).1)
  have pay:=B17Unit22.SwitchMatrix.triangle_budget z (d t.1) (d t.2.1) (d t.2.2) (close _ (by simp)) (close _ (by simp)) (close _ (by simp))
  rw [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left inc]
  change orient (d t.1) (d t.2.1) (d t.2.2)/2≤_
  dsimp [orient,vsub,cross,B17Unit22.SwitchMatrix.twice] at pay ⊢;nlinarith only [pay]

variable {sheet : Central.Classification.SeventeenCentral.SourceRods.Word} {A : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D sheet}
theorem owner_boundary_general (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) :
    cycleArea P.points 17=∑ e∈D.labels.2,cross (d e.1) (d e.2)/2 := by
  let o:=rimOrder A.label
  have row (i : Slot) : P.points (17+i.val)=d (o i):=by
    let v : Fin 29:=⟨i.val,by have h:=i.isLt;omega⟩
    have eq : site i.val=v:=Fin.ext (Nat.mod_eq_of_lt v.isLt)
    simpa only [o,rimOrder,eq] using P.sites v
  change (1/2:ℝ)*(∑ i : Slot,cross (P.points (17+i.val)) (P.points (17+(cycleNext i).val)))=_
  rw [←A.order.2.2];unfold PairLabels
  rw [Finset.sum_image (fun i _ j _ eq=>A.order.1 (congrArg Prod.fst eq))]
  simp only [row,←Finset.sum_div];ring

theorem owner_upper_general (P : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn A) (L : CappedMinimum 29 n r d) :
    cycleArea P.points 17≤39*(ownerFaceArea:ℝ)*r^2 := by
  obtain ⟨Y,pos⟩:=D.incidences.recurs.original_orientation L
  have positive : (positiveOwners d).card=17:=by
    have e:=congrArg Finset.card A.order.2.1
    simpa only [Finset.card_image_of_injective _ A.order.1,Finset.card_univ,Fintype.card_fin] using e.symm
  have n29:=L.count_le
  have count:=D.incidences.face_count;change D.labels.1.card+(positiveOwners d).card+2=2*n at count
  have size : (D.labels.1.card:ℝ)≤39:=by exact_mod_cast (by omega : D.labels.1.card≤39)
  have fpay:=Finset.sum_le_sum (s:=D.labels.1) (fun f mem=>sharp_face L Y f mem)
  rw [Finset.sum_const,nsmul_eq_mul,raw_stokes] at fpay
  rw [owner_boundary_general P]
  exact fpay.trans (by nlinarith only [mul_le_mul_of_nonneg_right size (show 0≤(ownerFaceArea:ℝ)*r^2 by norm_num [ownerFaceArea];positivity)])


theorem owner_boundary (P : Drawn T) :
    cycleArea P.points 17=∑ e∈D.labels.2,cross (d e.1) (d e.2)/2 :=
  owner_boundary_general P.as_general

theorem owner_upper (P : Drawn T) (L : CappedMinimum 29 n r d) :
    cycleArea P.points 17≤39*(ownerFaceArea:ℝ)*r^2 :=
  owner_upper_general P.as_general L

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual
