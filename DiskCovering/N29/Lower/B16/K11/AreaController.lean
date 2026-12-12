module

public import DiskCovering.Energy.Schur.HermitianSchurBridge
meta import DiskCovering.Energy.Schur.HermitianSchurBridge
public import DiskCovering.N29.Lower.B16.K11.ChordPriceBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.ChordPriceBlocks.Group01
public import DiskCovering.N29.Lower.B16.K11.PriceCheck
public import DiskCovering.N29.Lower.B16.K11.EarSurface
public import DiskCovering.N29.Lower.Classification.OriginalFourFaces
public import DiskCovering.N29.Lower.B16.K11.JointRoute
public import DiskCovering.N29.Lower.B16.K11.AnchorSchur
public import DiskCovering.N29.Lower.B16.K11.EarCollar
public import DiskCovering.N29.Lower.B16.K11.EarPriceBlocks.Group00
public import DiskCovering.N29.Lower.B16.K11.EarPriceBlocks.Group01
public import DiskCovering.N29.Lower.B16.K11.EarPriceBlocks.Group02
public import DiskCovering.N29.Lower.B16.K11.EarPriceBlocks.Group03
public import DiskCovering.N29.Lower.B16.K11.EarPriceBlocks.Group04

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord
def item (j : Fin 423) : Receipt :=
  if j.val < 40 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block000.item (j.val-0) else
  if j.val < 80 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block001.item (j.val-40) else
  if j.val < 120 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block002.item (j.val-80) else
  if j.val < 160 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block003.item (j.val-120) else
  if j.val < 200 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block004.item (j.val-160) else
  if j.val < 240 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block005.item (j.val-200) else
  if j.val < 280 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block006.item (j.val-240) else
  if j.val < 320 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block007.item (j.val-280) else
  if j.val < 360 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block008.item (j.val-320) else
  if j.val < 400 then ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block009.item (j.val-360) else
  ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block010.item (j.val-400)

theorem paid (j : Fin 423) : check (item j)=true := by
  have bound : j.val < 423 := j.isLt
  unfold item
  by_cases h0 : j.val < 40
  · rw [ite_eq_left h0]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block000.checked ⟨j.val-0,by omega⟩
  rw [ite_eq_right h0]
  by_cases h1 : j.val < 80
  · rw [ite_eq_left h1]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block001.checked ⟨j.val-40,by omega⟩
  rw [ite_eq_right h1]
  by_cases h2 : j.val < 120
  · rw [ite_eq_left h2]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block002.checked ⟨j.val-80,by omega⟩
  rw [ite_eq_right h2]
  by_cases h3 : j.val < 160
  · rw [ite_eq_left h3]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block003.checked ⟨j.val-120,by omega⟩
  rw [ite_eq_right h3]
  by_cases h4 : j.val < 200
  · rw [ite_eq_left h4]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block004.checked ⟨j.val-160,by omega⟩
  rw [ite_eq_right h4]
  by_cases h5 : j.val < 240
  · rw [ite_eq_left h5]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block005.checked ⟨j.val-200,by omega⟩
  rw [ite_eq_right h5]
  by_cases h6 : j.val < 280
  · rw [ite_eq_left h6]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block006.checked ⟨j.val-240,by omega⟩
  rw [ite_eq_right h6]
  by_cases h7 : j.val < 320
  · rw [ite_eq_left h7]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block007.checked ⟨j.val-280,by omega⟩
  rw [ite_eq_right h7]
  by_cases h8 : j.val < 360
  · rw [ite_eq_left h8]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block008.checked ⟨j.val-320,by omega⟩
  rw [ite_eq_right h8]
  by_cases h9 : j.val < 400
  · rw [ite_eq_left h9]
    exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block009.checked ⟨j.val-360,by omega⟩
  rw [ite_eq_right h9]
  exact ChordPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord.Block010.checked ⟨j.val-400,by omega⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Chord
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)

open DiskCovering.Energy.Schur.Exact.HermitianSchur
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient)

structure Receipt where
  entry : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Filled.Entry
  loss : ℚ
  shellPrice : Nat

def floor (s : Receipt) : ℚ := (13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-s.loss)*Root.cap^2

def check (s : Receipt) : Bool :=
  let e := s.entry
  (comparisonFor e.src e.pose e.word && DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.BoundaryPrice.aligned e) &&
    (decide ((∀ t : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.Row,(t.val < 113 ∨ 217 ≤ t.val) → 0 ≤ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.coin e.src t) ∧
       0 < s.loss ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bill e.src + s.shellPrice*floor s < 0) &&
      DiskCovering.Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.total e.src ++ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.scale s.shellPrice (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV)))

noncomputable section

variable {n : Nat} {d : Fin n → Point} {m : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {v o : S → Fin n} {hb : (positiveOwners d).card = 16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

theorem lower (s : Receipt) (ok : check s = true) (Z : Placed W (g s.entry.word) b a)
    (fees : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Charges (g s.entry.word) Z.z r) (areas : AreaWallet (g s.entry.word) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r ≤ (Root.cap:ℝ)) (tiles : Tiles (g s.entry.word)) :
    (floor s : ℝ) < shellArea Z.z := by
  let e := s.entry
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨transport,frameOK⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨cash,schur⟩ := Bool.and_eq_true_iff.mp last
  obtain ⟨sign,_,neg⟩ := of_decide_eq_true cash
  obtain ⟨forward,images⟩ := of_decide_eq_true frameOK
  let z := points e.pose e.word Z.z
  have old := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.account e.src z sign (fits e.src e.pose e.word transport Z fees areas M cap tiles)
  have positive := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ schur z
  have sites (j : S) : z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV j) = Z.z (inn j) := by
    simp [z,points,e,images,forward,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Function.comp_def]
  have angle : eval z (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV) = shellArea Z.z := by
    simp only [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_all,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.crossTerm,eval,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,sites,
      Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,one_mul,add_zero,shellArea,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly,Function.comp_apply]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_append,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.eval_scale,angle,Rat.cast_natCast] at positive
  have negative : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.bill e.src : ℝ)+(s.shellPrice:ℝ)*(floor s:ℝ)<0 := by exact_mod_cast neg
  by_contra! le
  have hi := mul_le_mul_of_nonneg_left le (show 0 ≤ (s.shellPrice:ℝ) by positivity)
  linarith only [old,positive,negative,hi]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Controller
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.EmptyEar
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes)

def row (w : S→Nat) (f : Fin 27) := Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.row ((table w).get f)

def common (w : S→Nat) (j : S) : Prop :=
  ∃ u : O,(∃ f : Fin 27,row w f={DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j-1),DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite u}) ∧
    ∃ f : Fin 27,row w f={DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j+1),DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite u}
instance (w : S→Nat) (j : S) : Decidable (common w j) := by unfold common;infer_instance

noncomputable section
open scoped Classical
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {w : S→Nat} {b : Bool} {a : S}

private theorem distinct {x y z : Fin n} (h : ({x,y,z}:Finset (Fin n))∈D.labels.1) :
    x≠y ∧ x≠z ∧ y≠z := by
  have c := (D.incidences.faces _ h).1
  have pair (i k : Fin n) : ({i,k}:Finset (Fin n)).card≤2 := by
    simpa using (Finset.card_insert_le i ({k}:Finset (Fin n)))
  have few (i j k : Fin n) (h : ({i,j,k}:Finset (Fin n)).card=3) : i≠j := by
    intro equal
    rw [equal,Finset.insert_idem] at h
    have le:=pair j k
    omega
  have swap (i j k : Fin n) : ({i,j,k}:Finset (Fin n))={j,k,i} := by ext q;simp [or_comm,or_left_comm]
  have d1:=few x y z c
  have d2:=few y z x (by rw [←swap x y z];exact c)
  have d3:=few z x y (by rw [←swap y z x,←swap x y z];exact c)
  exact ⟨d1,d3.symm,d2⟩

theorem physical (B : Attached D Q v rfl) (Z : Placed W w b a)
    (C : SignedCore.Cut.Chart (Z.z∘inn) B.index r)
    (labels : ∀ j,sourceLabel W w b a (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j)=B.label (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start j)))
    (j : S) (shared : common w j) : ¬ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.present B.index (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.addr C j) := by
  intro tip
  obtain ⟨u,⟨l,lrow⟩,t,trow⟩ := shared
  let site := sourceLabel W w b a
  let left := site (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j-1))
  let mid := site (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite j)
  let right := site (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite (j+1))
  let hub := site (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite u)
  have outer (f : Fin 27) (i k : S) (eq : row w f={DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite i,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite k,DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.ownerSite u}) :
      ({site (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite i),site (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.shellSite k),hub}:Finset (Fin n))∈D.labels.1 := by
    have src := Z.actual f
    change (row w f).image site∈_ at src
    simpa only [eq,Finset.image_insert,Finset.image_singleton] using src
  have p : ({left,mid,hub}:Finset (Fin n))∈D.labels.1 := outer l _ _ lrow
  have q : ({mid,right,hub}:Finset (Fin n))∈D.labels.1 := outer t _ _ trow
  let f := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.source B.index (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.addr C j)
  obtain ⟨_,which⟩ := (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.found _ _ tip).1 C.back
  have mem : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt B.index f).map B.label ∈ D.labels.1 := by
    have inside : (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt B.index f).map B.label ∈ onBlock D.labels.1 Q := by
      rw [←B.faces]
      exact Finset.mem_image_of_mem _ (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.member B.index f)
    exact (Finset.mem_filter.mp inside).1
  have movement := (by decide : ∀ (b : Bool) (p j : S),
      DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b p j) 10=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b p (j-1) ∧
      DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b p j) 1=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b p (j+1)) C.back C.start j
  have inner : ({left,mid,right}:Finset (Fin n))∈D.labels.1 := by
    rw [which] at mem
    simpa only [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.vertices,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.addr,nodes,Finset.map_insert,Finset.map_singleton,
      movement.1,movement.2,←labels,left,mid,right,site] using mem
  obtain ⟨xy,xz,yz⟩ := distinct inner
  obtain ⟨_,xh,yh⟩ := distinct p
  obtain ⟨_,_,zh⟩ := distinct q
  apply DiskCovering.N29.Lower.Classification.OriginalFour.no_four D xy xz yz xh yh zh inner p q
  exact original_three D (adjacent_of_face inner xz.symm (by simp) (by simp))
    (adjacent_of_face p xh (by simp) (by simp)) (adjacent_of_face q zh.symm (by simp) (by simp))

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.EmptyEar
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (split)

open DiskCovering.Exact.Certificate.CompactData

private def blockPayloads : Array Payload := #[
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block000.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block001.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block002.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block003.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block004.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block005.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block006.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block007.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block008.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block009.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block010.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block011.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block012.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block013.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block014.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block015.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block016.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block017.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block018.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block019.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block020.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block021.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block022.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block023.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block024.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block025.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block026.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block027.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block028.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block029.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block030.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block031.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block032.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block033.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block034.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block035.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block036.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block037.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block038.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block039.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block040.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block041.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block042.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block043.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block044.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block045.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block046.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block047.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block048.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block049.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block050.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block051.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block052.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block053.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block054.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block055.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block056.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block057.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block058.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block059.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block060.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block061.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block062.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block063.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block064.payload,
  JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block065.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block066.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block067.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block068.payload, JointBlocks.Classification.SixteenRingCore.Eleven.Annular.Joint.Block069.payload]

private theorem blockPayloads_size : blockPayloads.size = matrixBlockCount := rfl

private theorem blockPayloads_eq (b : Block) :
    blockPayloads[b.val]'(by rw [blockPayloads_size]; exact b.isLt) = payload b :=
  rfl

private def mkRowThunk (p : Payload) : Thunk (Array K10.Classification.SixteenRingCore.TenJoint.Row) :=
  Thunk.mk fun _ => ((parse p readRows).getD []).toArray

private theorem mkRowThunk_get (p : Payload) :
    (mkRowThunk p).get = ((parse p readRows).getD []).toArray := rfl

@[noinline] private def rowDirectory : Array (Thunk (Array K10.Classification.SixteenRingCore.TenJoint.Row)) :=
  blockPayloads.map mkRowThunk

private theorem rowDirectory_size : rowDirectory.size = matrixBlockCount := by
  rw [rowDirectory, Array.size_map, blockPayloads_size]

private theorem rowDirectory_get (b : Block) :
    (rowDirectory[b.val]'(by rw [rowDirectory_size]; exact b.isLt)).get =
      ((parse (payload b) readRows).getD []).toArray := by
  unfold rowDirectory
  rw [Array.getElem_map, blockPayloads_eq b, mkRowThunk_get]

private theorem atRow_eq_rowDirectory (b : Block) (j : Nat) :
    atRow b j = ((rowDirectory[b.val]'(by rw [rowDirectory_size]; exact b.isLt)).get)[j]? := by
  rw [rowDirectory_get b]
  unfold atRow
  cases hp : parse (payload b) readRows with
  | none => simp
  | some rs => simp

@[no_expose] private def fetchFast (t : Int) : Option K10.Classification.SixteenRingCore.TenJoint.Row :=
  let code := t.toNat
  let b := code % matrixBlockCount
  if 0 ≤ t then
    if ok : b < matrixBlockCount then
      let j := code / matrixBlockCount
      ((rowDirectory[b]'(by rw [rowDirectory_size]; exact ok)).get)[j]?
    else none
  else none

private theorem fetchFast_eq (t : Int) :
    fetchFast t = (fetch t).map Pick.row := by
  unfold fetchFast fetch
  dsimp only
  split_ifs with h0 hb
  · rw [← atRow_eq_rowDirectory ⟨t.toNat % matrixBlockCount, hb⟩ (t.toNat / matrixBlockCount)]
    split <;> simp_all
  · rfl
  · rfl

@[no_expose] def rangeCheckFast (slots : Array Int) (lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    if h : lo + d < 9312 then
      let i : Id := ⟨lo + d, h⟩
      if live i then
        match fetchFast (slots.getD d (-1)) with
        | some row => identifies i row
        | none => false
      else true
    else false

theorem rangeCheck_of_fast {slots : Array Int} {lo len : Nat}
    (h : rangeCheckFast slots lo len = true) : rangeCheck slots lo len = true := by
  unfold rangeCheckFast at h
  unfold rangeCheck
  rw [List.all_eq_true] at h ⊢
  intro d hd
  have hd' := h d hd
  dsimp only at hd' ⊢
  by_cases hl : lo + d < 9312
  · simp only [dite_eq_left hl] at hd' ⊢
    by_cases hlive : live ⟨lo + d, hl⟩ = true
    · simp only [ite_eq_left hlive] at hd' ⊢
      rw [fetchFast_eq] at hd'
      cases hf : fetch (slots.getD d (-1)) with
      | none =>
        have hf' : fetch (slots[d]?.getD (-1)) = none := by
          simpa only [Array.getD_eq_getD_getElem?] using hf
        simp [hf'] at hd'
      | some pick =>
        have hf' : fetch (slots[d]?.getD (-1)) = some pick := by
          simpa only [Array.getD_eq_getD_getElem?] using hf
        simpa [hf'] using hd'
    · simp only [ite_eq_right hlive] at hd' ⊢
  · simp only [dite_eq_right hl] at hd'
    exact absurd hd' Bool.false_ne_true

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Joint
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.Signed
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (dot sqNorm)

open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open Residual.Twelve.Receiver.BridgeLeaf.Angles (Kind degree)
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal (epsilon)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped BigOperators

def weights (rows : Array Int) (j : Nat) (p : Pair) : ℚ × ℚ :=
  if p.1 < p.2 then
    let a := p.1.val
    let b := p.2.val
    let col := 241*j+1+2*(a*(31-a)/2+b-a-1)
    ((rows.getD col 0 : ℚ)/10^5,(rows.getD (col+1) 0 : ℚ)/10^5)
  else (0,0)

def kindAt (rows : Array Int) (j : Nat) : Kind :=
  let d := rows.getD (241*j) 0
  if d=2 then .gram else if d=3 then .cubic else .quartic

def factor : ℚ := 320000000000 * 10^5
abbrev Cache := Vector (Vector (Vector Int 5) 16) 16

def score (k : Kind) (w : Pair → ℚ × ℚ) (p : Pair) (h : Nat) : Int :=
  ⌊DiskCovering.N29.Lower.B16.Classification.SixteenSigned.combination k w p h * factor⌋

def cache (k : Kind) (w : Pair → ℚ × ℚ) : Cache :=
  Vector.ofFn fun a => Vector.ofFn fun b => Vector.ofFn fun h => score k w (a,b) h.val

def read (k : Kind) (w : Pair → ℚ × ℚ) (c : Cache) (p : Pair) (h : Nat) : Int :=
  if hh : h<5 then c[p.1.val][p.2.val][h] else score k w p h

theorem read_cache (k : Kind) (w : Pair → ℚ × ℚ) (p : Pair) (h : Nat) :
    read k w (cache k w) p h = score k w p h := by
  by_cases hh : h<5 <;> simp [read,hh,cache,Vector.getElem_ofFn]

def countAt {k : Kind} (t : _root_.Sym (Fin 16) (degree k)) (p : Pair) : Nat :=
  (t.val.map fun j => (K9.Classification.SixteenNinePlain.mask p j).toNat).sum

def angle (k : Kind) (w : Pair → ℚ × ℚ) : Bool :=
  let c := cache k w
  decide (∀ t : _root_.Sym (Fin 16) (degree k),
    threshold * factor ≤ ((∑ p : Pair, read k w c p (countAt t p) : Int) : ℚ))

theorem angle_paid {k : Kind} {w : Pair → ℚ × ℚ} (pass : angle k w = true)
    (t : _root_.Sym (Fin 16) (degree k)) : threshold ≤ DiskCovering.N29.Lower.B16.Classification.SixteenSigned.coefficient k w t := by
  have low := (of_decide_eq_true pass) t
  simp only [read_cache] at low
  apply le_of_mul_le_mul_right (low.trans ?_) (by norm_num [factor])
  rw [Int.cast_sum,DiskCovering.N29.Lower.B16.Classification.SixteenSigned.coefficient,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  exact Int.floor_le _

def rowOK (rows : Array Int) (j : Nat) (i : Id) : Bool :=
  let w := weights rows j
  DiskCovering.Energy.Schur.Exact.HermitianSchur.check (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.hermitian (residual i w)) && angle (kindAt rows j) w

def condition (i : Id) : Bool :=
  decide (retained i) && (polynomial i).isSome && (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.entry i).isNone

def rangeTest (offsets rows : Array Int) (lo len : Nat) : Bool :=
  (List.range len).all fun d =>
    if h : lo+d < 9312 then
      let i : Id := ⟨lo+d,h⟩
      if condition i then
        let j := offsets.getD d (-1)
        decide (0 ≤ j ∧ 241*(j.toNat+1) ≤ rows.size) && rowOK rows j.toNat i
      else true
    else false

theorem range_paid {offsets rows : Array Int} {lo len : Nat}
    (pass : rangeTest offsets rows lo len = true) (i : Id) (active : condition i=true)
    (lower : lo ≤ i.val) (upper : i.val < lo+len) :
    ∃ j, rowOK rows j i = true := by
  have d : i.val-lo ∈ List.range len := List.mem_range.mpr (by omega)
  have atWord := List.all_eq_true.mp pass _ d
  have addr : lo+(i.val-lo) = i.val := by omega
  have paid : (decide (0 ≤ offsets.getD (i.val-lo) (-1) ∧
      241*((offsets.getD (i.val-lo) (-1)).toNat+1) ≤ rows.size) &&
      rowOK rows (offsets.getD (i.val-lo) (-1)).toNat i) = true := by
    simpa [addr, i.isLt, active] using atWord
  exact ⟨_,(Bool.and_eq_true_iff.mp paid).2⟩

noncomputable section

variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {v o : S → Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}

theorem exclude {i : Id} (live : (polynomial i).isSome=true) (Z : Placed W (g i) b a)
    (fees : Charges (g i) Z.z r) (areas : AreaWallet (g i) Z.z r) (hr : 0≤r)
    (cap : r≤(Root.cap:ℝ)) (rows : Array Int) (j : Nat) (pass : rowOK rows j i = true) : False := by
  let w := weights rows j
  let k := kindAt rows j
  have ok := Bool.and_eq_true_iff.mp pass
  have low := DiskCovering.N29.Lower.B16.Classification.SixteenSigned.price k w threshold (fun p bad => by simp [w,weights,bad])
    (angle_paid ok.2) Z.order
  have top := original_budget live Z fees areas
  have psd : 0 ≤ value Z.z (residual i w) := by
    rw [← DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.hermitian_sound]
    exact DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ ok.1 Z.z
  have val : value Z.z (boundForm w) = DiskCovering.N29.Lower.B16.Classification.SixteenSigned.terminalValue w (Z.z∘anchor) := by
    simp only [boundForm,sq,det,value_all,value_append,value_weight,value_one,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,
      Rat.cast_div,Rat.cast_ofNat,DiskCovering.N29.Lower.B16.Classification.SixteenSigned.terminalValue,Fintype.sum_prod_type,Function.comp_apply]
  have each (u : O) : dot (Z.z (anchor u)) (Z.z (anchor u))=1 := by
    have unit := Z.order.unit_length u
    dsimp [Function.comp_apply,sqNorm,dot] at unit ⊢
    linarith only [unit]
  have unit : value Z.z unitForm=16 := by simp [unitForm,xy,Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form.Atom.value,each]
  simp only [residual,value_append,value_weight,Rat.cast_neg,Rat.cast_one,val,unit] at psd
  simp only [threshold,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at low
  linarith only [psd,low,top,pow_le_pow_left₀ hr cap 2]

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Price.Signed
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry
open Geometry.Basic (cross length length_le_of_sq_le length_nonneg length_sq length_vsub_triangle sqNorm vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.SignedCore
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (Triangle nodes)
open scoped BigOperators
open Fin.NatCast

abbrev L := Fin 13
abbrev T := Triangle 13
def pointId (b : Bool) (a : S) (swap : Bool) (i : L) : L :=
  if h : i.val<11 then shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a ⟨i.val,h⟩)
  else if (i==11) != swap then 11 else 12
def move (b : Bool) (a : S) (swap : Bool) (t : T) : T :=
  let f:=pointId b a swap
  (f t.1,f t.2.1,f t.2.2)
def index (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (t : T) : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face :=
  ((List.finRange 13).find? (fun f => decide (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.cyclic (triangle s b f) t))).getD 0
def seen (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) (swap : Bool) (ts : List T) : Prop :=
  let names:=ts.map (move b a swap)
  (names.map (index s b)).Nodup ∧ ∀ t∈names,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.cyclic (triangle s b (index s b t)) t
instance (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) (swap : Bool) (ts : List T) : Decidable (seen s b a swap ts) := by
  unfold seen;infer_instance

structure Link where
  p : S
  q : S
  hops : Nat
  weight : Nat
  deriving Inhabited

def path (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) (l : Link) : Prop :=
  let e := fun j k => SignedCore.Cut.seen s (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a j)) (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a k))
  (l.hops=1 ∧ e l.p l.q) ∨ (l.hops=2 ∧ ∃ t : S,e l.p t ∧ e t l.q)
instance (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) (l : Link) : Decidable (path s b a l) := by unfold path;infer_instance

noncomputable section
open scoped Classical
variable {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape} {r : ℝ} {x : S→Point}

def pts (C : SignedCore.Cut.Chart x s r) (swap : Bool) := C.point ∘ pointId C.back C.start swap

theorem rim (C : SignedCore.Cut.Chart x s r) (swap : Bool) (i : S) : pts C swap (shellSite i)=x i := by
  have h : (shellSite i).val<11 := i.isLt
  rw [pts,Function.comp_apply,pointId,dite_eq_left h]
  exact (C.shell i).symm

theorem radial (C : SignedCore.Cut.Chart x s r) (swap : Bool) (adj : SignedCore.Cut.seen s 11 12) (i : Bool) :
    sqNorm (pts C swap (if i then 12 else 11))≤(coreRadius:ℝ)^2 := by
  have back : SignedCore.Cut.seen s 12 11 := by obtain ⟨f,u,v⟩:=adj;exact ⟨f,v,u⟩
  cases i <;> cases swap <;> simp [pts,pointId] <;>
    first | exact C.radius 11 12 (by decide) (by decide) (by decide) adj
          | exact C.radius 12 11 (by decide) (by decide) (by decide) back

private theorem equalNodes {t u : T} (cyc : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.cyclic t u) : nodes t=nodes u := by
  rcases cyc with h|h|h <;> rw [h] <;> ext i <;> simp [nodes] <;> tauto

private theorem equalArea {t u : T} (z : L→Point) (cyc : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.cyclic t u) : area z t=area z u := by
  rcases cyc with h|h|h <;> rw [h] <;> simp [area,Geometry.Rod.orient,cross,vsub] <;> ring

theorem transfer (C : SignedCore.Cut.Chart x s r) (swap : Bool) (ts : List T)
    (known : seen s C.back C.start swap ts) :
    (∀ t∈ts,∃ w,∀ j∈nodes t,sqDist (pts C swap j) w≤r^2) ∧
    (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x-(ts.map (area (pts C swap))).sum ≤ (13-(ts.length:ℝ))*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2) ∧
    (ts.length=13 → DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x=(ts.map (area (pts C swap))).sum) := by
  let f:=fun t=>index s C.back (move C.back C.start swap t)
  let ids:=ts.map f
  have nd : ids.Nodup := by simpa [ids,f,List.map_map,Function.comp_def] using known.1
  have ok (t : T) (ht : t∈ts) := known.2 _ (List.mem_map_of_mem ht)
  let mass:=fun i=>area C.point (triangle s C.back i)
  have eq (t : T) (ht : t∈ts) : mass (f t)=area (pts C swap) t := equalArea C.point (ok t ht)
  have sum : (ts.map (area (pts C swap))).sum=∑ i∈ids.toFinset,mass i := by
    rw [List.sum_toFinset _ nd]
    apply congrArg List.sum
    change ts.map _ = (ts.map f).map mass
    rw [List.map_map]
    exact List.map_congr_left (fun t ht=>(eq t ht).symm)
  have count : ids.toFinset.card=ts.length := by rw [List.toFinset_card_of_nodup nd];simp [ids]
  have outside := Finset.sum_le_sum (s:=Finset.univ \ ids.toFinset) (fun i _=>C.upper i)
  have sub : ids.toFinset⊆(Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) := Finset.subset_univ _
  have all:=Finset.sum_sdiff (f:=mass) sub
  have ordered : x=fun j=>(C.point∘shellSite) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start j) := funext C.shell
  have total : (∑ i,mass i)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly x := by rw [ordered,spin];exact sourceSum _ _ _
  rw [total,←sum] at all
  simp only [Finset.sum_const,nsmul_eq_mul] at outside
  have size := Finset.card_sdiff_add_card_eq_card sub
  rw [count,Finset.card_univ,Fintype.card_fin] at size
  have delta : (((Finset.univ : Finset DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face) \ ids.toFinset).card:ℝ)=13-(ts.length:ℝ) := by
    exact eq_sub_of_add_eq (by exact_mod_cast size)
  rw [delta] at outside
  constructor
  · intro t ht
    obtain ⟨w,disk⟩:=C.disk (f t)
    have actual := (atlas s C.back).1 (f t)
    rw [←actual,equalNodes (ok t ht)] at disk
    refine ⟨w,?_⟩
    intro j hj
    simp only [nodes,Finset.mem_insert,Finset.mem_singleton] at hj
    apply disk
    rcases hj with rfl|rfl|rfl <;> simp [move,nodes]
  constructor
  · change (∑ i∈Finset.univ \ ids.toFinset,mass i) ≤ _ at outside
    linarith only [all,outside]
  · intro len
    have univ : ids.toFinset=Finset.univ := Finset.eq_of_subset_of_card_le sub (by simp [count,len])
    rw [sum,univ,total]

theorem rods (C : SignedCore.Cut.Chart x s r) (hr : 0≤r) (l : Link) (hit : path s C.back C.start l) :
    sqDist (x l.p) (x l.q)≤(2*(l.hops:ℝ))^2*r^2 := by
  have edge (p q : S) (h : SignedCore.Cut.seen s (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start p)) (shellSite (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin C.back C.start q))) :
      length (vsub (x p) (x q))≤2*r := by
    obtain ⟨f,hp,hq⟩:=h
    have H:=C.leg f _ _ hp hq
    rw [←C.shell p,←C.shell q] at H
    apply length_le_of_sq_le (by positivity)
    change sqDist (x p) (x q)≤_
    nlinarith only [H]
  have bound : length (vsub (x l.p) (x l.q))≤(2*(l.hops:ℝ))*r := by
    rcases hit with ⟨h,e⟩|⟨h,t,e,f⟩
    · simpa [h] using edge l.p l.q e
    · have c:=length_vsub_triangle (x l.p) (x t) (x l.q)
      rw [h];push_cast
      linarith only [edge _ _ e,edge _ _ f,c]
  have square:=pow_le_pow_left₀ (length_nonneg _) bound 2
  rw [length_sq] at square
  change sqDist (x l.p) (x l.q)≤_ at square
  simpa only [mul_pow] using square

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears
def item (j : Fin 1928) : Receipt :=
  if j.val < 48 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block000.item (j.val-0) else
  if j.val < 96 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block001.item (j.val-48) else
  if j.val < 144 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block002.item (j.val-96) else
  if j.val < 192 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block003.item (j.val-144) else
  if j.val < 240 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block004.item (j.val-192) else
  if j.val < 288 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block005.item (j.val-240) else
  if j.val < 336 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block006.item (j.val-288) else
  if j.val < 384 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block007.item (j.val-336) else
  if j.val < 432 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block008.item (j.val-384) else
  if j.val < 480 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block009.item (j.val-432) else
  if j.val < 528 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block010.item (j.val-480) else
  if j.val < 576 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block011.item (j.val-528) else
  if j.val < 624 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block012.item (j.val-576) else
  if j.val < 672 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block013.item (j.val-624) else
  if j.val < 720 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block014.item (j.val-672) else
  if j.val < 768 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block015.item (j.val-720) else
  if j.val < 816 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block016.item (j.val-768) else
  if j.val < 864 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block017.item (j.val-816) else
  if j.val < 912 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block018.item (j.val-864) else
  if j.val < 960 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block019.item (j.val-912) else
  if j.val < 1008 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block020.item (j.val-960) else
  if j.val < 1056 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block021.item (j.val-1008) else
  if j.val < 1104 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block022.item (j.val-1056) else
  if j.val < 1152 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block023.item (j.val-1104) else
  if j.val < 1200 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block024.item (j.val-1152) else
  if j.val < 1248 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block025.item (j.val-1200) else
  if j.val < 1296 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block026.item (j.val-1248) else
  if j.val < 1344 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block027.item (j.val-1296) else
  if j.val < 1392 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block028.item (j.val-1344) else
  if j.val < 1440 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block029.item (j.val-1392) else
  if j.val < 1488 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block030.item (j.val-1440) else
  if j.val < 1536 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block031.item (j.val-1488) else
  if j.val < 1584 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block032.item (j.val-1536) else
  if j.val < 1632 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block033.item (j.val-1584) else
  if j.val < 1680 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block034.item (j.val-1632) else
  if j.val < 1728 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block035.item (j.val-1680) else
  if j.val < 1776 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block036.item (j.val-1728) else
  if j.val < 1824 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block037.item (j.val-1776) else
  if j.val < 1872 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block038.item (j.val-1824) else
  if j.val < 1920 then EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block039.item (j.val-1872) else
  EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block040.item (j.val-1920)

theorem paid (j : Fin 1928) : check (item j)=true := by
  have bound : j.val < 1928 := j.isLt
  unfold item
  by_cases h0 : j.val < 48
  · rw [ite_eq_left h0]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block000.checked ⟨j.val-0,by omega⟩
  rw [ite_eq_right h0]
  by_cases h1 : j.val < 96
  · rw [ite_eq_left h1]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block001.checked ⟨j.val-48,by omega⟩
  rw [ite_eq_right h1]
  by_cases h2 : j.val < 144
  · rw [ite_eq_left h2]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block002.checked ⟨j.val-96,by omega⟩
  rw [ite_eq_right h2]
  by_cases h3 : j.val < 192
  · rw [ite_eq_left h3]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block003.checked ⟨j.val-144,by omega⟩
  rw [ite_eq_right h3]
  by_cases h4 : j.val < 240
  · rw [ite_eq_left h4]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block004.checked ⟨j.val-192,by omega⟩
  rw [ite_eq_right h4]
  by_cases h5 : j.val < 288
  · rw [ite_eq_left h5]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block005.checked ⟨j.val-240,by omega⟩
  rw [ite_eq_right h5]
  by_cases h6 : j.val < 336
  · rw [ite_eq_left h6]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block006.checked ⟨j.val-288,by omega⟩
  rw [ite_eq_right h6]
  by_cases h7 : j.val < 384
  · rw [ite_eq_left h7]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block007.checked ⟨j.val-336,by omega⟩
  rw [ite_eq_right h7]
  by_cases h8 : j.val < 432
  · rw [ite_eq_left h8]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block008.checked ⟨j.val-384,by omega⟩
  rw [ite_eq_right h8]
  by_cases h9 : j.val < 480
  · rw [ite_eq_left h9]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block009.checked ⟨j.val-432,by omega⟩
  rw [ite_eq_right h9]
  by_cases h10 : j.val < 528
  · rw [ite_eq_left h10]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block010.checked ⟨j.val-480,by omega⟩
  rw [ite_eq_right h10]
  by_cases h11 : j.val < 576
  · rw [ite_eq_left h11]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block011.checked ⟨j.val-528,by omega⟩
  rw [ite_eq_right h11]
  by_cases h12 : j.val < 624
  · rw [ite_eq_left h12]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block012.checked ⟨j.val-576,by omega⟩
  rw [ite_eq_right h12]
  by_cases h13 : j.val < 672
  · rw [ite_eq_left h13]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block013.checked ⟨j.val-624,by omega⟩
  rw [ite_eq_right h13]
  by_cases h14 : j.val < 720
  · rw [ite_eq_left h14]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block014.checked ⟨j.val-672,by omega⟩
  rw [ite_eq_right h14]
  by_cases h15 : j.val < 768
  · rw [ite_eq_left h15]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block015.checked ⟨j.val-720,by omega⟩
  rw [ite_eq_right h15]
  by_cases h16 : j.val < 816
  · rw [ite_eq_left h16]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block016.checked ⟨j.val-768,by omega⟩
  rw [ite_eq_right h16]
  by_cases h17 : j.val < 864
  · rw [ite_eq_left h17]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block017.checked ⟨j.val-816,by omega⟩
  rw [ite_eq_right h17]
  by_cases h18 : j.val < 912
  · rw [ite_eq_left h18]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block018.checked ⟨j.val-864,by omega⟩
  rw [ite_eq_right h18]
  by_cases h19 : j.val < 960
  · rw [ite_eq_left h19]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block019.checked ⟨j.val-912,by omega⟩
  rw [ite_eq_right h19]
  by_cases h20 : j.val < 1008
  · rw [ite_eq_left h20]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block020.checked ⟨j.val-960,by omega⟩
  rw [ite_eq_right h20]
  by_cases h21 : j.val < 1056
  · rw [ite_eq_left h21]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block021.checked ⟨j.val-1008,by omega⟩
  rw [ite_eq_right h21]
  by_cases h22 : j.val < 1104
  · rw [ite_eq_left h22]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block022.checked ⟨j.val-1056,by omega⟩
  rw [ite_eq_right h22]
  by_cases h23 : j.val < 1152
  · rw [ite_eq_left h23]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block023.checked ⟨j.val-1104,by omega⟩
  rw [ite_eq_right h23]
  by_cases h24 : j.val < 1200
  · rw [ite_eq_left h24]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block024.checked ⟨j.val-1152,by omega⟩
  rw [ite_eq_right h24]
  by_cases h25 : j.val < 1248
  · rw [ite_eq_left h25]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block025.checked ⟨j.val-1200,by omega⟩
  rw [ite_eq_right h25]
  by_cases h26 : j.val < 1296
  · rw [ite_eq_left h26]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block026.checked ⟨j.val-1248,by omega⟩
  rw [ite_eq_right h26]
  by_cases h27 : j.val < 1344
  · rw [ite_eq_left h27]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block027.checked ⟨j.val-1296,by omega⟩
  rw [ite_eq_right h27]
  by_cases h28 : j.val < 1392
  · rw [ite_eq_left h28]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block028.checked ⟨j.val-1344,by omega⟩
  rw [ite_eq_right h28]
  by_cases h29 : j.val < 1440
  · rw [ite_eq_left h29]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block029.checked ⟨j.val-1392,by omega⟩
  rw [ite_eq_right h29]
  by_cases h30 : j.val < 1488
  · rw [ite_eq_left h30]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block030.checked ⟨j.val-1440,by omega⟩
  rw [ite_eq_right h30]
  by_cases h31 : j.val < 1536
  · rw [ite_eq_left h31]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block031.checked ⟨j.val-1488,by omega⟩
  rw [ite_eq_right h31]
  by_cases h32 : j.val < 1584
  · rw [ite_eq_left h32]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block032.checked ⟨j.val-1536,by omega⟩
  rw [ite_eq_right h32]
  by_cases h33 : j.val < 1632
  · rw [ite_eq_left h33]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block033.checked ⟨j.val-1584,by omega⟩
  rw [ite_eq_right h33]
  by_cases h34 : j.val < 1680
  · rw [ite_eq_left h34]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block034.checked ⟨j.val-1632,by omega⟩
  rw [ite_eq_right h34]
  by_cases h35 : j.val < 1728
  · rw [ite_eq_left h35]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block035.checked ⟨j.val-1680,by omega⟩
  rw [ite_eq_right h35]
  by_cases h36 : j.val < 1776
  · rw [ite_eq_left h36]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block036.checked ⟨j.val-1728,by omega⟩
  rw [ite_eq_right h36]
  by_cases h37 : j.val < 1824
  · rw [ite_eq_left h37]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block037.checked ⟨j.val-1776,by omega⟩
  rw [ite_eq_right h37]
  by_cases h38 : j.val < 1872
  · rw [ite_eq_left h38]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block038.checked ⟨j.val-1824,by omega⟩
  rw [ite_eq_right h38]
  by_cases h39 : j.val < 1920
  · rw [ite_eq_left h39]
    exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block039.checked ⟨j.val-1872,by omega⟩
  rw [ite_eq_right h39]
  exact EarPriceBlocks.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Block040.checked ⟨j.val-1920,by omega⟩

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears
namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector
open Geometry.Basic (cross length)

open DiskCovering.Energy.Schur.Exact.HermitianSchur
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry (L T Link)
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes polygon)
open Fin.NatCast
open scoped BigOperators

abbrev V := Fin 94
abbrev E := Terms 94

structure Face where
  sites : T
  a : Nat
  b : Nat
  c : Nat
  deriving Inhabited
structure Receipt where
  ear : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.Receipt
  root : Bool
  small : Nat
  big : Nat
  seam : S
  radial : Nat
  upper : Nat
  lower : Nat
  faces : List Face
  links : List Link

def read (raw left right : Array Int) (j off o : Nat) : Receipt :=
  let get:=fun k=>(right.getD (o+k) 0).toNat
  let faces := (List.range (get 7)).map fun k => let t:=9+6*k
    Face.mk (↑(get t),↑(get (t+1)),↑(get (t+2))) (get (t+3)) (get (t+4)) (get (t+5))
  let h:=9+6*(get 7)
  let links := (List.range (get 8)).map fun k => let t:=h+4*k
    SectorGeometry.Link.mk (get t:S) (get (t+1):S) (get (t+2)) (get (t+3))
  ⟨DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.read raw left j off,decide (get 0=1),get 1,get 2,get 3,get 4,get 5,get 6,faces,links⟩

def tipTriangle (j : S) : T := (shellSite (j-1),shellSite j,shellSite (j+1))
def triples (s : Receipt) : List T := (s.ear.tickets.map (fun t=>tipTriangle t.tip))++s.faces.map Face.sites
def location (s : Receipt) (shape : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) (swap : Bool) : Prop :=
  (SignedCore.Cut.seen shape 11 12 ∨ (s.small=0 ∧ s.big=0)) ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.seen shape b a swap (triples s) ∧
  (∀ j∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.used s.ear,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.present shape (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a j)) ∧ ∀ l∈s.links,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.SectorGeometry.path shape b a l
instance (s : Receipt) (shape : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) (swap : Bool) : Decidable (location s shape b a swap) := by
  unfold location;infer_instance

def castOld (j : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.V) : V := ⟨j.val,by omega⟩
def tag (j : L) : V := if h:j.val<11 then castOld (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV ⟨j.val,h⟩)
  else ⟨j.val+81,by omega⟩
def atom {n : Nat} (f : Fin n→V) : Atom n→Atom 94
  | .norm i=>.norm (f i)
  | .rod i j=>.rod (f i) (f j)
  | .cross i j=>.cross (f i) (f j)
def lift {n : Nat} (f : Fin n→V) (ts : Terms n) : E := ts.map (fun p=>(p.1,atom f p.2))
def scale (q : ℚ) (ts : E) : E := ts.map (fun t => (q*t.1,t.2))
def sum {α : Type} (ts : List α) (f : α→E) := ts.flatMap f

def orient (t : T) : E := [(1/2,.cross (tag t.1) (tag t.2.1)),(1/2,.cross (tag t.2.1) (tag t.2.2)),(1/2,.cross (tag t.2.2) (tag t.1))]
def weight (t : Face) : ℚ := (t.a:ℚ)+t.b+t.c
def rods (t : Face) : E :=
  let a:=tag t.sites.1; let b:=tag t.sites.2.1; let c:=tag t.sites.2.2
  let W:=weight t
  [((t.a:ℚ)*t.b/W,.rod a b),((t.a:ℚ)*t.c/W,.rod a c),((t.b:ℚ)*t.c/W,.rod b c)]

def bond (l : Link) : E := [((l.weight:ℚ),.rod (tag (shellSite l.p)) (tag (shellSite l.q)))]
def shapeForm (s : Receipt) : E :=
  ([(s.small,.norm (tag 11)),(s.big,.norm (tag 12)),(-(s.radial:ℚ),.norm (tag (shellSite s.seam)))]:E) ++
  scale ((s.upper:ℚ)-s.lower) (lift castOld (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.polygon DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Price.shellV)) ++
  scale ((s.lower:ℚ)-s.upper) (sum (triples s) orient) ++ sum s.faces rods ++ sum s.links bond
def bill (s : Receipt) : ℚ :=
  let len:=(triples s).length
  ((s.small:ℚ)+s.big)*coreRadius^2-s.radial*(1-3*Root.cap)^2+
    Root.cap^2*(s.upper*(13-(len:ℚ))*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap+
      (s.faces.map weight).sum+(s.links.map (fun l=>(l.weight:ℚ)*(2*l.hops)^2)).sum)

def check (s : Receipt) : Bool :=
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.valid s.ear &&
  (decide ((∀ f∈s.faces,0<weight f) ∧ (triples s).length≤13 ∧
    (s.lower=0 ∨ (triples s).length=13) ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.cost s.ear+bill s<0) &&
    DiskCovering.Energy.Schur.Exact.HermitianSchur.check (lift castOld (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Ears.form s.ear)++shapeForm s))

end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted.Sector
