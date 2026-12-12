module

public import DiskCovering.N29.Lower.B16.K11.FinalWords
public import DiskCovering.N29.Lower.B16.K11.PhasePatch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Last
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Shifted
open Fin.NatCast
def word (second : Bool) : Id := if second then 8950 else 9311

structure Book where
  arcs : List DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.Arc
  empty : List S
  table : Array Int
  deriving Inhabited

def read (data paths : Array Int) : Book :=
  let atN := fun j=>(data.getD j 0).toNat
  let arcs := (List.range (atN 0)).map fun k=>let j:=2+4*k
    Screen.Arc.mk (atN j:S) (atN (j+1):S) (atN (j+2):DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.Anchor) (atN (j+3):DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.Anchor)
  ⟨arcs,(List.finRange 11).filter (fun j=>(atN 1).testBit j.val),DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal.unpack paths 0 (paths.size/2)⟩

def valid (d : Book) (q : Bool) : Prop :=
  let w:=g (word q)
  let m:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.pass (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.short w) 1
  (∀ t∈d.arcs,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.apart m t.left t.right ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.pair w t.start t.left ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.pair w t.finish t.right) ∧
    ∀ j∈d.empty,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.EmptyEar.common w j
instance (d : Book) (q : Bool) : Decidable (valid d q) := by unfold valid;infer_instance

def key (d : Book) (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) : Shifted.Sector.Special.Index×Bool :=
  let v:=(d.table.getD (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Terminal.address s b a) (-1)).toNat
  (⟨(v/2)%_,Nat.mod_lt _ (by decide)⟩,v.testBit 0)

def reached (d : Book) (q : Bool) (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) : Prop :=
  let V:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.view s
  let v:=DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Alignment.spin b a
  (∃ t∈d.arcs,(v t.start,v t.finish)∈V.edges) ∨
  (∃ j∈d.empty,v j∈V.ears) ∨
    let p:=key d s b a
    let row:=Shifted.Sector.Special.item p.1
    row.ear.entry.word=word q ∧ Shifted.Sector.location row s b a p.2
instance (d : Book) (q : Bool) (s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape) (b : Bool) (a : S) : Decidable (reached d q s b a) := by
  unfold reached;infer_instance

noncomputable section
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
variable {n : Nat} {d : Fin n→Point} {m : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {v o : S→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S}
attribute [local irreducible] DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.reach DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.faces in
set_option maxHeartbeats 650000 in
theorem rules (q : Bool) (plan : Book) (cert : valid plan q) (Z : Placed W (g (word q)) b a)
    (fees : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Charges (g (word q)) Z.z r) (areas : AreaWallet (g (word q)) Z.z r)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (tiles : Tiles (g (word q))) {s : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape}
    (C : SignedCore.Cut.Chart (Z.z∘inn) s r)
    (empty : ∀ j,DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.EmptyEar.common (g (word q)) j → ¬DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.present s (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Ear.addr C j))
    (known : reached plan q s C.back C.start) : False := by
  unfold reached at known
  rw [DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Screen.view_eq] at known
  rcases known with ⟨t,ht,edge⟩|⟨j,hj,ear⟩|hit
  · obtain ⟨p,l,r'⟩:=cert.1 t ht
    have e : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.edge s C.back C.start t.start t.finish := (Finset.mem_filter.mp edge).2
    have ruled : DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.forbidden (g (word q)) (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.pass (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Direct.short (g (word q))) 1) t.start t.finish :=
      ⟨t.left,t.right,p,Or.inl ⟨l,r'⟩⟩
    exact DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreArc.sound Z M.covering.1 cap C t.start t.finish ruled e
  · exact empty j (cert.2 j hj) (Finset.mem_filter.mp ear).2
  · let p:=key plan s C.back C.start
    let t:=Shifted.Sector.Special.item p.1
    change t.ear.entry.word=word q ∧ Shifted.Sector.location t s C.back C.start p.2 at hit
    have ex := Shifted.Sector.excludes (W:=W) (b:=b) (a:=a) t (Shifted.Sector.Special.paid p.1)
    rw [hit.1] at ex
    exact ex Z fees areas M cap tiles C p.2 hit.2

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Last
