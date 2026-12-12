module

public import DiskCovering.N29.Lower.B16.K11.CoreArc
public import DiskCovering.N29.Lower.B16.K11.AreaController
public import DiskCovering.N29.Lower.B16.K11.CoreMeshGate
public import DiskCovering.N29.Lower.B16.K11.ControllerGate

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
open Fin.NatCast

abbrev Shape := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape

structure View where
  price : ℚ
  ears : Finset S
  edges : Finset (S×S)
  deriving Inhabited

def roof (s : Shape) := min (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.cost (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.source s))
  (min (13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount s 11) (13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount s 12))

def original (s : Shape) : View :=
  ⟨roof s,Finset.univ.filter (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.present s),Finset.univ.filter (fun p : S×S =>
     SignedCore.Cut.seen s (shellSite p.1) (shellSite p.2))⟩

def viewTable : Array View := Array.ofFn original
def view (s : Shape) := viewTable.getD s.val default

private theorem lookup {n : ℕ} {α : Type} (f : Fin n→α) (s : Fin n) (fallback : α) :
    (Array.ofFn f).getD s.val fallback=f s := by
  have h : s.val<(Array.ofFn f).size := by simpa only [Array.size_ofFn] using s.isLt
  rw [Array.getD,dite_eq_left h]
  exact Array.getElem_ofFn h

theorem view_eq (s : Shape) : view s=original s := lookup original s default
attribute [irreducible] view

structure Arc where
  start : S
  finish : S
  left : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.Anchor
  right : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.Anchor
  deriving Inhabited
structure Cut where
  row : Fin 423
  start : S
  four : Bool
  deriving Inhabited
structure Mark where
  row : Fin 1928
  tips : List S
  deriving Inhabited
structure Menu where
  word : Id
  band : ℚ
  account : Fin 221
  arcs : List Arc
  cuts : List Cut
  marks : List Mark
  empty : List S
  deriving Inhabited

def read (data : Array Int) (off : Nat) : Menu :=
  let atN := fun j => (data.getD (off+j) 0).toNat
  let sh := fun j => (atN j : S)
  let ow := fun j => (atN j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.Anchor)
  let arcs := (List.range (atN 4)).map fun k => let j:=8+4*k
    Arc.mk (sh j) (sh (j+1)) (ow (j+2)) (ow (j+3))
  let first := 8+4*(atN 4)
  let cuts := (List.range (atN 5)).map fun k => let j:=first+3*k
    Cut.mk ⟨atN j%423,by omega⟩ (sh (j+1)) (decide (atN (j+2)=1))
  let next := first+3*(atN 5)
  let marks := (List.range (atN 6)).map fun k => let j:=next+2*k
    Mark.mk ⟨atN j%1928,by omega⟩ ((List.finRange 11).filter (fun t => (atN (j+1)).testBit t.val))
  ⟨⟨atN 0%9312,by omega⟩,(atN 1:ℚ)/(atN 2:ℚ),⟨atN 3%221,by omega⟩,arcs,cuts,marks,(List.finRange 11).filter (fun t => (atN 7).testBit t.val)⟩

def envelope (m : Menu) := 13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-m.band
def mapped (b : Bool) (a j : S) := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a j

def certificates (m : Menu) : Prop :=
  let s := Shifted.Controller.item m.account
  let limits := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.pass (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.short (g m.word)) 1
  s.entry.word=m.word ∧ s.loss=m.band ∧
    (∀ t∈m.arcs,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.apart limits t.left t.right ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.pair (g m.word) t.start t.left ∧
      DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.pair (g m.word) t.finish t.right) ∧
    (∀ t∈m.cuts,let p:=Shifted.Chord.item t.row; p.entry.word=m.word ∧ p.start=t.start ∧ p.four=t.four) ∧
    (∀ t∈m.marks,let p:=Shifted.Ears.item t.row; p.entry.word=m.word ∧ Shifted.Ears.used p=t.tips.toFinset) ∧
    (∀ j∈m.empty,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.EmptyEar.common (g m.word) j)

instance (m : Menu) : Decidable (certificates m) := by unfold certificates;infer_instance

def covers (m : Menu) (s : Shape) (b : Bool) (a : S) : Prop :=
  let V := view s
  let v := mapped b a
  V.price ≤ envelope m ∨
    (∃ t∈m.arcs,(v t.start,v t.finish)∈V.edges) ∨
    (∃ t∈m.cuts,(v t.start,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b (v t.start) (if t.four then 4 else 3))∈V.edges) ∨
    (∃ t∈m.marks,∀ j∈t.tips,v j∈V.ears) ∨ ∃ j∈m.empty,v j∈V.ears

instance (m : Menu) (s : Shape) (b : Bool) (a : S) : Decidable (covers m s b a) := by
  unfold covers
  infer_instance

noncomputable section
open scoped Classical
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

attribute [local irreducible] DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.reach DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.faces in
set_option maxHeartbeats 650000 in
theorem excludes (m : Menu) (binding : certificates m) (Z : Placed W (g m.word) b a)
    (hr : 0≤r) (cap : r≤(Root.cap:ℝ)) {s : Shape} (C : SignedCore.Cut.Chart (Z.z∘inn) s r)
    (high : Shifted.Controller.High m.word Z.z)
    (noCut : ∀ q : Fin 423,(Shifted.Chord.item q).entry.word=m.word →
      ¬SignedCore.Cut.edge s (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start (Shifted.Chord.item q).start) C.back (Shifted.Chord.item q).four)
    (noEar : ∀ q : Fin 1928,(Shifted.Ears.item q).entry.word=m.word →
      ¬(∀ j∈Shifted.Ears.used (Shifted.Ears.item q),DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.present s (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.addr C j)))
    (noEmpty : ∀ j,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.EmptyEar.common (g m.word) j → ¬DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.present s (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.addr C j))
    (bound : shellArea Z.z ≤ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.cost (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.source s):ℝ)*(Root.cap:ℝ)^2 ∧
      ∀ j : Fin 13,11≤j.val → shellArea Z.z ≤ ((13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount s j:ℚ):ℝ)*(Root.cap:ℝ)^2)
    (matching : covers m s C.back C.start) : False := by
  obtain ⟨word,band,arc,cut,mark,empty⟩:=binding
  unfold covers at matching
  rw [view_eq] at matching
  rcases matching with fee|⟨t,ht,edge⟩|⟨t,ht,edge⟩|⟨t,ht,all⟩|⟨j,hj,ear⟩
  · have h := high m.account word
    change (Shifted.Controller.floor (Shifted.Controller.item m.account):ℝ)<_ at h
    rw [Shifted.Controller.floor,band] at h
    have floor : shellArea Z.z≤(roof s:ℝ)*(Root.cap:ℝ)^2 := by
      unfold roof
      rcases le_total (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.cost (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh.source s)) (min (13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount s 11)
        (13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount s 12)) with major|minor
      · rw [min_eq_left major];exact bound.1
      · rw [min_eq_right minor]
        rcases le_total (13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount s 11) (13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount s 12) with l|u
        · rw [min_eq_left l];exact bound.2 11 (by decide)
        · rw [min_eq_right u];exact bound.2 12 (by decide)
    change roof s ≤ envelope m at fee
    have limit := mul_le_mul_of_nonneg_right (by exact_mod_cast fee : (roof s:ℝ)≤(envelope m:ℝ)) (sq_nonneg (Root.cap:ℝ))
    exact (not_lt_of_ge (by simpa only [envelope,Rat.cast_mul,Rat.cast_pow] using floor.trans limit)) h
  · obtain ⟨p,l,r'⟩:=arc t ht
    have e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.edge s C.back C.start t.start t.finish := (Finset.mem_filter.mp edge).2
    have ruled : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.forbidden (g m.word) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.pass (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.short (g m.word)) 1) t.start t.finish :=
      ⟨t.left,t.right,p,Or.inl ⟨l,r'⟩⟩
    exact DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.sound Z hr cap C t.start t.finish ruled e
  · obtain ⟨w,st,k⟩:=cut t ht
    apply noCut t.row w
    rw [st,k]
    exact (Finset.mem_filter.mp edge).2
  · obtain ⟨w,tips⟩:=mark t ht
    apply noEar t.row w
    intro j hj
    rw [tips,List.mem_toFinset] at hj
    exact (Finset.mem_filter.mp (all j hj)).2
  · exact noEmpty j (empty j hj) (Finset.mem_filter.mp ear).2

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen
