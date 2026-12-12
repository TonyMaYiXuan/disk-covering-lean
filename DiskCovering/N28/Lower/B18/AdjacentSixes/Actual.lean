module

public import DiskCovering.N28.Lower.B18.K8.Core
public import DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation
public import DiskCovering.N28.Lower.Classification.AnnularRodRows
meta import DiskCovering.N28.Lower.B18.K8.Core
meta import DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation

@[expose] public section

namespace DiskCovering.N28.Lower.B18.AdjacentSixes.Actual
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.Energy.Area.BandWords Geometry.Basic.OrthogonalPhase Classification.AnnularReading
open Geometry.CentralPatch.CentralBarrier K8.EightShell.Core
open scoped Classical BigOperators
noncomputable section

def shellCode (i : Fin 8):=36+i.val
def g (u v i : Fin 8):Nat:=if i=u ∨ i=v then 3 else 2
def part (i : Fin 8):=decide (i.val<4)
def triple (i : Fin 8):List Nat:=[shellCode i,shellCode (i+1),if part i then 44 else 45]
def inner:= (List.finRange 8).map triple ++ [[36,44,45],[40,45,44]]
def rods (u v : Fin 8) (a c : Site) : Prop:=
  (a.val<18 ∧ (c.val=18+a.val ∨ c.val=18+(a.val+1)%18)) ∨
    (46≤a.val ∧ ∃ f∈((Classification.AnnularRodRows.faces 18 (g u v)++inner)[a.val-46]?).toList,c.val∈f)
instance (u v : Fin 8) (a c : Site) : Decidable (rods u v a c):=by unfold rods; infer_instance

def test (u v : Fin 8) : Charge → Bool
  | .rod a c _ l => decide (l=1 ∧ rods u v a c)
  | .diagonal a _ => decide (a.val<18)
  | .lowerArea arcs _ _ | .winding arcs _ => decide (arcs=cycle 0 18)
  | .upperArea arcs _ c => decide ((arcs=cycle 18 18 ∧ c=36*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap) ∨
      (arcs=cycle 36 8 ∧ c=10*DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap))
  | _ => false

theorem checked : ∀ B∈blocks,∀ row∈B.2.rows,∀ u v : Fin 8,
    row.key=DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation.pairKey u.val v.val → row.charges.all (test u v)=true :=by native_decide

def orig (b : Bool) (t j : Fin 8):=if b then t-j else j-t
def edge (b : Bool) (t j : Fin 8):=orig b t (if b then j+1 else j)
def imageMark (b : Bool) (t i : Fin 8) :=if b then t-i else t+i
theorem rules : ∀ b t,Function.Bijective (orig b t) ∧
    (∀ j,if b then orig b t (j+1)+1=orig b t j else orig b t j+1=orig b t (j+1)) ∧
    (∀ i j,orig b t j=i ↔ j=imageMark b t i) ∧
    ((t=0 ∨ t=4) → (∀ j,part (edge b t j)=(if part j then part (edge b t 0) else !(part (edge b t 0)))) ∧
      (∀ j : Fin 8,j=0 ∨ j=4 → orig b t j=0 ∨ orig b t j=4)) :=by decide +kernel

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

private def index (h8 : A.rim.size=8) (a t : Fin 8) (b : Bool) (i : Fin 8) :=
  Fin.cast h8.symm (a+orig b t i)

private theorem step (h8 : A.rim.size=8) (i : Fin 8) :
    Fin.cast h8.symm (i+1)=finRotate A.rim.size (Fin.cast h8.symm i) :=by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (i.val+1)%8=(i.val+1)%A.rim.size
  rw [h8]

def read (h8 : A.rim.size=8) (a t : Fin 8) (b : Bool) : Reading 8 A.rim.size b where
  map:=((Equiv.ofBijective (orig b t) (rules b t).1).trans (Equiv.addLeft a)).trans (finCongr h8.symm)
  step i:=by
    have st:=(rules b t).2.1 i
    change if b then finRotate _ (index A h8 a t b (finRotate _ i))=index A h8 a t b i
      else index A h8 a t b (finRotate _ i)=finRotate _ (index A h8 a t b i)
    unfold index
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at st ⊢
    · rw [←step A h8, finRotate_apply, ←st, add_assoc]
    · rw [←step A h8, finRotate_apply, add_assoc, st]

structure Layout (b : Bool) (u v : Fin 8) where
  shell : Reading 8 A.rim.size b
  owners : Reading 18 C.count b
  annular : Faces A shell owners
  word : ∀ i,A.advance (shell.map i)=g u v i
  deep : Bool → Fin 28
  sides : ∀ i : Fin 8,∃ f : VoronoiFace d, f.val={A.rim.vertex (shell.map i),
    A.rim.vertex (shell.map (i+1)),deep (part i)}
  ports : ∀ i : Fin 8,i=0 ∨ i=4 → ∃ f : VoronoiFace d,
    f.val={A.rim.vertex (shell.map i),deep true,deep false}

private theorem arg (o : Move) (i : Fin 8) : (imageMark o.flip (Fin.ofNat 8 o.turn) i).val=DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation.atMark o i :=by
  unfold imageMark DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation.atMark
  cases o.flip <;> simp [Fin.val_add,Fin.val_sub,Fin.ofNat]; omega

theorem chart (h18 : C.count=18) (h8 : A.rim.size=8) (ho : IsEmpty (OwnerFace d))
    (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ) :
    ∃ b u v, Nonempty (Layout A b u v) ∧ DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation.pairKey u.val v.val∈DiskCovering.N28.Lower.B18.AdjacentSixes.Domain.sourceKeys :=by
  obtain ⟨Q,types⟩:=A.saturated (by omega)
  have hd : (deepSites d).card=2 :=by rcases types with h|h <;> omega
  obtain ⟨x,y,ne,hd⟩:=Finset.card_eq_two.mp hd
  have hx : x∈deepSites d:=by rw [hd]; simp
  have hy : y∈deepSites d:=by rw [hd]; simp
  obtain ⟨T⟩:=K8.EightShell.Core.split A h18 h8 ho hu hn hp hx hy ne
  obtain ⟨zero,_,three,_⟩:=K8.EightShell.Price.original A h18 h8 ho hu hn hp
  have fans:=(K8.EightShell.counts A h18 h8 ho hu hn).1
  let rotate : Fin 8 ≃ Fin A.rim.size:=(Equiv.addLeft T.start).trans (finCongr h8.symm)
  let marks:=Finset.univ.filter (fun i : Fin 8=> A.advance (rotate i)=3)
  have countMarks : marks.card=2 :=by
    rw [←three,K8.EightShell.count,Finset.card_filter,Finset.card_filter]
    exact rotate.sum_comp (fun i : Fin A.rim.size => if A.advance i = 3 then (1 : Nat) else 0)
  obtain ⟨l,r,lr,eq⟩:=Finset.card_eq_two.mp countMarks
  have word (i : Fin 8) : A.advance (rotate i)=g l r i :=by
    have mem : A.advance (rotate i)=3 ↔ i=l ∨ i=r :=by
      have eq' : i∈marks ↔ i=l ∨ i=r :=by rw [eq]; simp
      simpa [marks] using eq'
    have not1 : A.advance (rotate i)≠1 :=by
      intro h
      have n : 0<K8.EightShell.count A 1:=Finset.card_pos.mpr ⟨rotate i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
      omega
    have H:=fans (rotate i)
    unfold g; split <;> omega
  let o:=DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation.move l r
  let t:=Fin.ofNat 8 o.turn
  let u:=imageMark o.flip t l
  let v:=imageMark o.flip t r
  obtain ⟨shift,key⟩:=DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation.original_pairs l r lr
  have ht : t=0 ∨ t=4:=by rcases shift with h|h <;> simp [t,o,h]
  let S:=read A h8 T.start t o.flip
  obtain ⟨O,faces⟩:=actual_faces A S h18 (by decide) Q ho
  let deep (par : Bool):=if (if par then part (edge o.flip t 0) else !(part (edge o.flip t 0))) then x else y
  have law:=(rules o.flip t).2.2.2 ht
  have eqEdge (i : Fin 8): (edge o.flip t i=orig o.flip t i ∧ edge o.flip t i+1=orig o.flip t (i+1)) ∨
      (edge o.flip t i=orig o.flip t (i+1) ∧ edge o.flip t i+1=orig o.flip t i) :=by
    have R:=(rules o.flip t).2.1 i
    cases h : o.flip <;> simp [edge,h] at R ⊢ <;> aesop
  refine ⟨o.flip,u,v,⟨⟨S,O,faces,?_,deep,?_,?_⟩⟩,?_⟩
  case refine_4 =>
    change DiskCovering.N28.Lower.B18.AdjacentSixes.Orientation.pairKey (imageMark o.flip (Fin.ofNat 8 o.turn) l).val
      (imageMark o.flip (Fin.ofNat 8 o.turn) r).val ∈ DiskCovering.N28.Lower.B18.AdjacentSixes.Domain.sourceKeys
    rw [arg,arg]
    exact key
  · intro i
    change A.advance (rotate (orig o.flip t i))=_
    rw [word]; simp only [g,(rules o.flip t).2.2.1 l i,(rules o.flip t).2.2.1 r i]; rfl
  · intro i
    let k:=edge o.flip t i
    let f:=face A h8 (T.start+k)
    have div:=T.side k
    refine ⟨f,?_⟩
    have colour : (if k.val<4 then x else y)=deep (part i) :=by
      rw [show (if k.val<4 then x else y)=(if part k then x else y) by simp [part]]
      rw [show part k = _ from law.1 i]
    change f.val={site A h8 (T.start+orig o.flip t i),site A h8 (T.start+orig o.flip t (i+1)),_}
    rw [div,colour,add_assoc]
    rcases eqEdge i with ⟨p,q⟩|⟨p,q⟩ <;> change k=_ at p <;> change k+1=_ at q <;>
      rw [q,p]; simp [Finset.insert_comm]
  · intro i hi
    have port : ∃ f : VoronoiFace d,f.val={site A h8 (T.start+orig o.flip t i),x,y} :=by
      rcases law.2 i hi with h|h
      · simpa [h] using T.port0
      · simpa [h] using T.port4
    obtain ⟨f,h⟩:=port
    refine ⟨f,?_⟩
    rw [h]
    change _={site A h8 (T.start+orig o.flip t i),deep true,deep false}
    cases e : part (edge o.flip t 0) <;> simp [deep,e,Finset.pair_comm]

end
end DiskCovering.N28.Lower.B18.AdjacentSixes.Actual
