module

public import DiskCovering.N29.Lower.B17.K10.BoxCertified
meta import DiskCovering.N29.Lower.B17.K10.BoxCertified
public import DiskCovering.N29.Lower.B17.K10.BoxPrice
meta import DiskCovering.N29.Lower.B17.K10.BoxPrice
public import DiskCovering.N29.Lower.B17.K10.WordCycles
meta import DiskCovering.N29.Lower.B17.K10.WordCycles

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
def originalWindow : Window:=⟨#v[0,2,2,4,6,9,10,12,14,15,17],#v[0,4,4,5,8,9,10,12,14,15,17]⟩
def sourceCount : Nat:=30
def rawIdentifiers : List Nat:=[137, 145, 825, 833, 1513, 1521, 2201, 2209, 2889, 2897, 3577, 3585, 4265, 4273, 4953, 4961, 5641, 5649, 6329, 6337, 7017, 7025, 7705, 7713, 8393, 8401, 9081, 9089, 9769, 9777, 10457, 10465, 11145, 11017, 31417, 31425, 31433, 32233, 32097, 32113, 43113, 43121, 43003, 43801, 43809, 43683, 44489, 44497, 44234, 45177, 45185, 45075, 45865, 45873, 45769, 46553, 46561, 46457, 47241, 47249, 47153, 47929, 47937, 47849, 48617, 48625, 48537, 49305, 49233, 49097, 49913, 49921, 49929, 50593, 50609, 50673, 51273, 51345, 51353, 51969, 51977, 52033, 52657, 52665, 52673, 53337, 53353, 53401, 54017, 54073, 54081, 54713, 54721, 54761, 55401, 55409, 55441, 56089, 56097, 56121, 56777, 56785, 56793, 57457, 57473, 57481, 32923, 32793, 32801, 33603, 33481, 33489, 34522, 34169, 34177, 34977, 34857, 34865, 35890, 35545, 35553, 36570, 36233, 36241, 37025, 36921, 36929, 37713, 37609, 37617, 38401, 38297, 38305, 39081, 38985, 38993, 39769, 39673, 39681, 40449, 40361, 40369, 41137, 41049, 41057, 41825, 41737, 41745, 42505, 42425, 42297]
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22 DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress
open scoped Classical
noncomputable section
def reference : Row :=
  let s:=DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]!
  ⟨originalWindow,s.weights,s.scale,s.ownerPrice,s.diagonal,false⟩
def identifier (l : Leg) := (l.a*85+l.b)*8+l.cost
deriving instance DecidableEq for DiskCovering.N29.Lower.B17.B17Unit22.Price

theorem row_input :
    (legs originalKey (ear singleSource) reference.box).map identifier=rawIdentifiers ∧
    (form originalKey (ear singleSource) reference).priced=sparsePrices DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]! ∧
    (∀ i : Fin 10,originalWindow.lo.get i.castSucc=DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]!.lo.getD i.val 0 ∧
      originalWindow.hi.get i.castSucc=DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]!.hi.getD i.val 0) ∧
    originalWindow.lo.get 10=originalWindow.lo.get 0+17 ∧ originalWindow.hi.get 10=originalWindow.hi.get 0+17 ∧
    (words.filter (containsWord DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]!)).length=sourceCount := by native_decide

theorem source_valid : valid originalKey (ear singleSource) reference=true := by
  have same : form originalKey (ear singleSource) reference=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.booked:=by
    let s:=DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]!
    change (⟨(form originalKey (ear singleSource) reference).priced,s.scale,s.ownerPrice,s.diagonal,false⟩:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.PriceForm)=_
    rw [row_input.2.1];rfl
  simp only [valid,same,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sample.1,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.sample.2.2.2.1,Bool.and_true]
  native_decide

theorem within_reference {w : List Int} (member : w∈words) (insideRow : containsWord DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]! w=true) :
    inside reference.box w := by
  have part:=(Bool.and_eq_true_iff.mp insideRow).2
  have first (j : Fin 10) : originalWindow.lo.get j.castSucc≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w j.val ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w j.val≤originalWindow.hi.get j.castSucc:=by
    rw [(row_input.2.2.1 j).1,(row_input.2.2.1 j).2]
    exact of_decide_eq_true (List.all_eq_true.mp part j.val (List.mem_range.mpr j.isLt))
  intro k
  by_cases early : k.val<10
  · let j : Fin 10:=⟨k.val,early⟩
    have id : k=j.castSucc:=Fin.ext rfl
    rw [id];exact first j
  · have id : k=10:=Fin.ext (by have h:=k.isLt;change k.val=10;omega)
    rw [id];change originalWindow.lo.get 10≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 10 ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 10≤originalWindow.hi.get 10
    rw [row_input.2.2.2.1,row_input.2.2.2.2.1,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.periodic member]
    have left:=first 0;change originalWindow.lo.get 0≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0 ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.Back.read w 0≤originalWindow.hi.get 0 at left;omega

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r} {T : Placed D src}
theorem reference_out (P : Drawn T) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (record : src=singleSource) : containsWord DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]! T.word=false := by
  cases h : containsWord DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]! T.word with
  | false=>rfl
  | true=>
    have key : T.pattern=originalKey:=Fin.ext (by rw [←T.original_shape,record];decide)
    exact False.elim (full_rectangle P L cap reference (by rw [key,record];exact source_valid) (within_reference T.allowed h))

theorem all_orientations (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover)
    (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (E : EarOffset (origins D hb) C.frame C.cumulative) (member : word E∈DiskCovering.N29.Lower.B17.B17Unit22.words)
    {src : Central.Classification.SeventeenCentral.Catalog.Root} (hit : src∈entries C.key (actualIndex C E)) (p : Central.Classification.SeventeenCentral.Catalog.Pose)
    (earAt : act p (ear src)=Central.Classification.SeventeenCentral.Annular.cell C.cumulative E.marked)
    («matches» : Central.Classification.SeventeenCentral.Catalog.agrees C.labels C.key p) :
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named (packet C.key (ear src) (usedWord (oriented C.cumulative p) (word E)))=false ∧
    DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.result (packet C.key (ear src) (usedWord (oriented C.cumulative p) (word E)))=false ∧
    ∀ item∈Schur.bank, ∀ cs, Schur.rowsStream item.1=some cs → ∀ c∈cs,
      C.key=c.key → ear src=c.earIndex → ¬inside c.data.box (usedWord (oriented C.cumulative p) (word E)) := by
  let b:=oriented C.cumulative p
  obtain ⟨H,_,_,T,eqWord⟩:=placed_at C E member hit p earAt «matches» L cap
  have minimum : CappedMinimum 29 n r (centers b d):=by
    cases eq:b with
    | false=>exact L
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L
  obtain ⟨P⟩:=draw T minimum
  have key : T.pattern=C.key:=Fin.ext (T.original_shape.symm.trans (original_orbit hit).2.1)
  refine ⟨?_,?_,?_⟩
  · rw [←key,←eqWord];exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.no_named P.winds minimum.covering.1 cap P.bounds
  · rw [←key,←eqWord]
    exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.no_cycle P.winds minimum.covering.1 cap P.bounds
  intro item h cs decoded c mem shape earIndex
  rw [←eqWord]
  exact Schur.excludes_mem P minimum cap h decoded mem (key.trans shape) earIndex

structure PricedWindows (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=17)
    (cover : covers n d r) extends DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Guarded D Q hb cover where
  area : ∀ E : EarOffset (origins D hb) frame cumulative,
    let C:=toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    ∀ src∈entries key (actualIndex C E),∃ (b : Bool) (H : PhysicalDiagram (centers b d) (marks b mark) r),
      H.labels.1=D.labels.1 ∧ H.labels.2=border b D.labels.2 ∧ ∃ T : Placed H src,T.word=usedWord b (word E) ∧
        Nonempty (Drawn T) ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.gate T.pattern (ear src) T.word=false ∧
        (∀ s : Row,valid T.pattern (ear src) s=true → ¬inside s.box T.word) ∧
        (src=singleSource → containsWord DiskCovering.N29.Lower.B17.B17Unit22.sourceRows[9]! T.word=false) ∧
        ∀ item∈Schur.bank, ∀ cs, Schur.rowsStream item.1=some cs → ∀ c∈cs,
          T.pattern=c.key → ear src=c.earIndex → ¬inside c.data.box T.word

  orbit_windows : ∀ E : EarOffset (origins D hb) frame cumulative,
    let C:=toGuarded.toFiltered.toSourceNetworks.toDispatched.toMarkedSource.toAlignedSource.toSourceFans.toBoundedFans.toMeasured.toCoordinates
    ∀ src∈entries key (actualIndex C E),∀ p : Central.Classification.SeventeenCentral.Catalog.Pose,act p (ear src)=Central.Classification.SeventeenCentral.Annular.cell cumulative E.marked →
      Central.Classification.SeventeenCentral.Catalog.agrees labels key p → DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named (packet key (ear src) (usedWord (oriented cumulative p) (word E)))=false ∧
      DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.result (packet key (ear src) (usedWord (oriented cumulative p) (word E)))=false ∧
      ∀ item∈Schur.bank,∀ cs,Schur.rowsStream item.1=some cs → ∀ c∈cs,
      key=c.key → ear src=c.earIndex → ¬inside c.data.box (usedWord (oriented cumulative p) (word E))

theorem original_windows (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (stock : Nonempty (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Dual.Guarded D Q hb cover)) : Nonempty (PricedWindows D Q hb cover) := by
  obtain ⟨C⟩:=stock
  refine ⟨⟨C,?_,?_⟩⟩
  swap
  · intro E
    dsimp only
    intro src hit p earAt «matches»
    have one : (origins D hb).card=1:=by rw [E.sole];simp
    exact all_orientations _ L cap E (source_member E (C.single one)) hit p earAt «matches»
  intro E
  dsimp only
  intro src hit
  obtain ⟨b,H,faces,edges,T,id,⟨P⟩,noShortcut,_,_⟩:=C.dual_empty E src hit
  have L' : CappedMinimum 29 n r (centers b d):=by cases b with
    | false=>exact L
    | true=>exact DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.minimum L
  exact ⟨b,H,faces,edges,T,id,⟨P⟩,noShortcut,full_rectangle P L' cap,reference_out P L' cap,
    fun _ hit _ read _ mem key slot => Schur.excludes_mem P L' cap hit read mem key slot⟩

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
