module

public import DiskCovering.N29.Lower.B17.K10.Single.OrbitDirect
public import DiskCovering.N29.Lower.B17.K10.ProviderProjectionExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (EarOffset checked word)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Central.Classification.SeventeenCentral K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.B17Unit22

/-- The chart position used by `Placed`. Its physical fields come from the actual labelled diagram. -/
def chart (k:Fin 471) (e:Fin 10):Central.Classification.SeventeenCentral.Catalog.Root:=⟨0,0,k.val,0,e.val,0⟩
@[simp] theorem at_ear (k:Fin 471) (e:Fin 10):DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.ear (chart k e)=e:=Fin.ext (Nat.mod_eq_of_lt e.isLt)

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cover:covers n d r}

theorem on_chart (k:Fin 471) (e:Fin 10) (w:List Int) (ok:w∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (G:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Layout D (packet k e w)) (P:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.General.Drawn G) (M:CappedMinimum 29 n r d)
    (cap:r≤(Root.cap:ℝ)) (c:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record) (valid:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.checked c=true)
    (shape:k=c.key) (ear:e=c.earIndex) (cuts:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.inside c.data.box w):False:=by
  let src:=chart k e
  let A:Placed D src:=⟨k,rfl,w,ok,G.label,G.turns,G.order,G.arcs,by simpa [src] using G.faces⟩
  let B:Drawn A:=⟨P.points,P.gaps,P.winds,P.sites,P.disk,by simpa [A,src] using P.count,by simpa [A,src] using P.bounds⟩
  exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SingleOrbits.ProviderProjection.excluded B M cap c valid shape (by simpa [src] using ear) cuts

/-- Inclusive boxes are paid by the original source proof for the complete coordinate interval and every actual pose. -/
theorem excluded (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ))
    (E:EarOffset (origins D hb) C.frame C.cumulative) (ok:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    (p:Central.Classification.SeventeenCentral.Catalog.Pose) (agrees:Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) (c:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.Record) (valid:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.Schur.checked c=true)
    (shape:C.key=c.key) (ear:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E p=c.earIndex)
    (cuts:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box.inside c.data.box (usedWord (oriented C.cumulative p) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E))):False:=by
  let b:=oriented C.cumulative p
  let w:=usedWord b (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.word E)
  have member:w∈DiskCovering.N29.Lower.B17.B17Unit22.words:=by cases h:b <;> simp [w,usedWord,h,ok,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.belongs ok]
  obtain ⟨H,_,_,G,⟨P⟩⟩:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.physical C M cap E ok p agrees
  have min:CappedMinimum 29 n r (centers b d):=by cases eq:b with | false=>exact M | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum M
  exact on_chart C.key (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleDegree.address C E p) w member G P min cap c valid shape ear cuts
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.Window
