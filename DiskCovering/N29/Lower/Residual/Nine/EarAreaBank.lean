module

public import DiskCovering.N29.Lower.Residual.Nine.EarAreaPrice
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaDefaults
public import DiskCovering.N29.Lower.Residual.Nine.EarAll
public import DiskCovering.N29.Lower.Residual.Nine.EarBankFast
public import DiskCovering.N29.Lower.Residual.Twelve.AreaPlainAll
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaPrice
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaDefaults
meta import DiskCovering.N29.Lower.Residual.Nine.EarAll
meta import DiskCovering.N29.Lower.Residual.Nine.EarBankFast
meta import DiskCovering.N29.Lower.Residual.Twelve.AreaPlainAll

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (original)
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular
open scoped BigOperators

def receipt (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k,_) => if k=.area then (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any fun t =>
      t.1==.area && (if wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w t.2 standard then check DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w t.2 standard else true)
    else true

def bank (e : ℕ) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) :=
  let l:=(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words e).toArray
  (List.range l.size).all (fun j => receipt b j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (l.getD j [])))

@[no_expose] private def lossAllowQ : Lower.NativeKernel.Q :=
  Lower.Classification.NativeBridge.ofRat DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance

private def receiptFast (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) (j : ℕ) (w : Slot→ℕ) : Bool :=
  match DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => false
  | some (k,_) => if k=.area then
      let tbl := table w
      let wArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr w
      let tblArr := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr tbl
      let wiOK := withinStandardFast w
      (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j).any fun t =>
        t.1==.area &&
          if walletFast lossAllowQ t.2 standardPhInt then
            pdCheckFastWith w tbl wArr tblArr standardPhCos standardPhSin wiOK t.2
          else true
    else true

private def bankFast (e : ℕ) (b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source) : Bool :=
  let l := (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words e).toArray
  (List.range l.size).all (fun j => receiptFast b j (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (l.getD j [])))

private theorem receipt_of_fast {b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} {j : ℕ} {w : Slot→ℕ}
    (h : receiptFast b j w = true) : receipt b j w = true := by
  unfold receiptFast at h
  unfold receipt
  cases hl : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.lookup b j with
  | none => simp [hl] at h
  | some kp =>
    rcases kp with ⟨k, payload⟩
    simp only [hl] at h ⊢
    by_cases hk : k = .area
    · simp only [hk, ite_true] at h ⊢
      cases hr : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow b j with
      | none => simp [hr] at h
      | some t =>
        simp only [hr, Option.any_some] at h ⊢
        obtain ⟨hk1, hrest⟩ := Bool.and_eq_true_iff.mp h
        refine Bool.and_eq_true_iff.mpr ⟨hk1, ?_⟩
        set tbl := table w
        have hwalEq : walletFast lossAllowQ t.2 standardPhInt = wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w t.2 standard :=
          walletFast_eq lossAllowQ DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance
            (Lower.Classification.NativeBridge.ofRat_den_pos _)
            (Lower.Classification.NativeBridge.toRat_ofRat _)
            w t.2 standard standardPhInt standardPhInt_den_pos standardPhInt_toRat
        by_cases hwal : walletFast lossAllowQ t.2 standardPhInt = true
        · simp only [hwal, ite_true] at hrest
          have hw : wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w t.2 standard = true := hwalEq.symm.trans hwal
          simp only [hw, ite_true]
          exact check_of_pdCheckFastWith_standard DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance (rfl : tbl = table w)
            (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toWArr_getD w) (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.toTblArr_getD tbl)
            standardPhCos_getD standardPhSin_getD rfl hw hrest
        · have hw : wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance w t.2 standard = false :=
            hwalEq.symm.trans (Bool.eq_false_iff.mpr hwal)
          simp [hw]
    · simp only [hk, ite_false] at h ⊢

private theorem bank_of_fast {e : ℕ} {b : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Source} (h : bankFast e b = true) : bank e b = true := by
  unfold bankFast at h
  unfold bank
  rw [List.all_eq_true] at h ⊢
  intro j hj
  exact receipt_of_fast (h j hj)

set_option maxRecDepth 1000000 in
private theorem one_fast : Book.One.source.any (bankFast 1) = true := by native_decide
set_option maxRecDepth 1000000 in
private theorem two_fast : Book.Two.source.any (bankFast 2) = true := by native_decide

theorem ordinary_one : Book.One.source.any (bank 1)=true :=
  option_any_imp (fun _ h => bank_of_fast h) one_fast

theorem ordinary_two : Book.Two.source.any (bank 2)=true :=
  option_any_imp (fun _ h => bank_of_fast h) two_fast

open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q A.labels.1}
variable {hs : P.size=9} {B : Placed A Q hb P hs}

structure Row (K : Canonical B) extends DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.AreaRow K where
  subset_bound : ∃ T : Orientation A.labels, ∀ F : FaceSet n,F⊆A.labels.1 →
    (∑ f∈F,raw T d f)≤F.card*(faceCap:ℝ)*r^2 ∧ (F.card*(faceCap:ℝ)-(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance:ℝ))*r^2≤∑ f∈F,raw T d f
  ordinary : kind=.area → ∃ v,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow book address=some (.area,v) ∧
    (wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance K.w v standard=false ∨ ¬Measured K DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance)

theorem classify (K : Canonical B) (M : CappedMinimum 29 n r d) (hn : n=29)
    (coarse : 10/49≤r) (hu : r≤(Root.cap:ℝ)) : Nonempty (Row K) := by
  obtain ⟨R⟩ := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.remaining K M.covering hu
  have run : (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook K.sep).any (bank (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep))=true := by
    by_cases z : K.sep=0
    · simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count,z] using ordinary_one
    · simpa [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Pure.originalBook,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count,z] using ordinary_two
  rw [R.original] at run
  obtain ⟨T,_⟩ := A.incidences.recurs.original_orientation M
  refine ⟨⟨R,⟨T,fun F h => DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.subset hb M hn coarse hu T F h⟩,?_⟩⟩
  intro actual
  let L:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.words (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index.count K.sep)
  have hit : L[R.address]?=some (List.ofFn K.w) := R.word
  obtain ⟨bound,get⟩ := List.getElem?_eq_some_iff.mp hit
  have charge := List.all_eq_true.mp run R.address (List.mem_range.mpr (by simpa only [List.size_toArray] using bound))
  have id : L.toArray.getD R.address []=List.ofFn K.w := by
    simp only [Array.getD_eq_getD_getElem?,List.getElem?_toArray,hit,Option.getD_some]
  have same : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (List.ofFn K.w)=K.w := by
    funext i
    have lt : i.val<(List.ofFn K.w).length := by simpa only [List.length_ofFn] using i.isLt
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  change receipt R.book R.address (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (L.toArray.getD R.address []))=true at charge
  rw [id,same] at charge
  simp only [receipt,R.source,actual,ite_true] at charge
  cases input : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.integerRow R.book R.address with
  | none => simp [input] at charge
  | some p =>
    have good := Bool.and_eq_true_iff.mp (by simpa only [input,Option.any_some] using charge)
    have kind_of (k : DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Book.Kind) : (k == .area)=true → k=.area := by cases k <;> decide
    have kind := kind_of p.1 good.1
    refine ⟨p.2,?_,?_⟩
    · cases p;cases kind;rfl
    · by_cases paid : wallet DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance K.w p.2 standard=true
      · right;intro H
        exact excludes K DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Loss.allowance H p.2 standard (by simpa [paid] using good.2) M.covering hu
      · exact Or.inl (by simpa using paid)

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area
