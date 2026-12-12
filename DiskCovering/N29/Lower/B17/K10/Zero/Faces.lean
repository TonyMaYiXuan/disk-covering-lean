module

public import DiskCovering.N29.Lower.B17.K10.BoxExit
meta import DiskCovering.N29.Lower.B17.K10.BoxExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (intervalSteps next_position paidRun ringStart total_steps)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame}
def originSlot (start : Central.Classification.SeventeenCentral.Annular.ShellSlot) (flip : Bool) (pose : Central.Classification.SeventeenCentral.Catalog.Pose) :=
  if flip then start-pose.1 else pose.1-start
def backwards (flip : Bool) (pose : Central.Classification.SeventeenCentral.Catalog.Pose) := decide (flip≠pose.2.1)
def ordered (start : Central.Classification.SeventeenCentral.Annular.ShellSlot) (flip : Bool) (pose : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :=
  if backwards flip pose then originSlot start flip pose-j else originSlot start flip pose+j
def sector (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) := ordered (Central.Classification.SeventeenCentral.Annular.side S F V.start) V.flip p j
def width (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) := Central.Classification.SeventeenCentral.Annular.run V (sector V p j)
def cut (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Nat) := ∑ k∈Finset.range j,width V p (k:Central.Classification.SeventeenCentral.Annular.ShellSlot)
def cuts (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) := List.ofFn (fun j : Fin 11=>(cut V p j.val:Int))
def sourceOrigin (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) :=
  ringStart V (sector V p 0+(if backwards V.flip p then 1 else 0))
def place (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Slot) :=
  sourceOrigin V p+(if backwards V.flip p then -j else j)

theorem align : (∀ a b p j,Central.Classification.SeventeenCentral.Annular.spin a b (ordered a b p j).val=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p j) ∧
    (∀ a b p,Function.Injective (ordered a b p)) ∧
    (∀ a b p j,ordered a b p (j+1)=if backwards b p then ordered a b p j-1 else ordered a b p j+1) := by native_decide

theorem correct_sector (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    Central.Classification.SeventeenCentral.Annular.cell V (sector V p j)=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p j:=align.1 _ _ _ _

theorem transparent (V : Central.Classification.SeventeenCentral.Annular.Course S F) (zero : S=∅) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    Central.Classification.SeventeenCentral.Annular.run V j=paidRun V j := by
  have bound (i : Nat) : Central.Classification.SeventeenCentral.Annular.cuts V i ≤ 17 := by
    unfold Central.Classification.SeventeenCentral.Annular.cuts Central.Classification.SeventeenCentral.Annular.beforeCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 17)
  let l : Fin 18:=⟨Central.Classification.SeventeenCentral.Annular.cuts V j.val,by have h:=bound j.val;omega⟩
  let u : Fin 18:=⟨Central.Classification.SeventeenCentral.Annular.cuts V (j.val+1),by have h:=bound (j.val+1);omega⟩
  have pure : ∀ l u:Fin 18,(Finset.univ.filter (fun k : Slot=>l.val≤k.val ∧ k.val<u.val)).card=u.val-l.val:=by native_decide
  have eq := (Central.Classification.SeventeenCentral.Annular.bounds V).2.2 j
  have remove : intervalSteps S V.start l.val u.val=Finset.univ.filter (fun k : Slot=>l.val≤k.val ∧ k.val<u.val):=by
    ext x;simp [zero,intervalSteps,K11.Classification.SeventeenEleven.Ear.Many.kept]
  change Central.Classification.SeventeenCentral.Annular.run V j=(intervalSteps S V.start l.val u.val).card
  rw [remove,pure];dsimp [l,u];omega

theorem step (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (k : Nat) :
    cut V p (k+1)=cut V p k+width V p (k:Central.Classification.SeventeenCentral.Annular.ShellSlot):=Finset.sum_range_succ _ _
theorem at_cut (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (k : Fin 11) : (cuts V p).getD k.val 0=cut V p k.val := by
  simp only [cuts, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left k.isLt, Option.getD_some]

theorem full_turn (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (zero : S=∅) :
    cut V p 0=0 ∧ cut V p 10=17 := by
  refine ⟨by simp [cut],?_⟩
  let f:=sector V p
  have inj : Function.Injective f:=align.2.1 _ _ _
  let perm:=Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have reindex:=perm.sum_comp (Central.Classification.SeventeenCentral.Annular.run V)
  change (∑ i : Central.Classification.SeventeenCentral.Annular.ShellSlot,width V p i)=∑ i,Central.Classification.SeventeenCentral.Annular.run V i at reindex
  have sum:=total_steps V
  have count : S.card=0:=Finset.card_eq_zero.mpr zero
  rw [count,Nat.add_zero] at sum
  rw [cut,←Fin.sum_univ_eq_sum_range (fun i : Nat=>width V p (i:Central.Classification.SeventeenCentral.Annular.ShellSlot)) 10]
  simp only [Fin.cast_val_eq_self]
  rw [reindex]
  simpa only [funext (transparent V zero)] using sum

theorem boundary (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (k : Nat) :
    place V p (cut V p k:Slot)=ringStart V (sector V p (k:Central.Classification.SeventeenCentral.Annular.ShellSlot)+(if backwards V.flip p then 1 else 0)) := by
  induction k with
  | zero=>simp [cut,place,sourceOrigin]
  | succ k ih=>
    let j : Central.Classification.SeventeenCentral.Annular.ShellSlot:=k
    have next : sector V p ((k+1:Nat):Central.Classification.SeventeenCentral.Annular.ShellSlot)=if backwards V.flip p then sector V p j-1 else sector V p j+1:=by
      rw [Nat.cast_succ];exact align.2.2 _ _ _ _
    by_cases b : backwards V.flip p=true
    · simp only [place,b,ite_true] at ih ⊢
      rw [step,Nat.cast_add,neg_add,next,ite_eq_left b,sub_add_cancel];dsimp only [width]
      rw [next_position] at ih
      change sourceOrigin V p+ (-(cut V p k:Slot) + -(Central.Classification.SeventeenCentral.Annular.run V (sector V p j):Slot))=ringStart V (sector V p j)
      rw [←add_assoc,ih];abel
    · have f : backwards V.flip p=false:=Bool.eq_false_of_not_eq_true b
      simp only [place,f,Bool.false_eq_true,ite_false,add_zero] at ih ⊢
      rw [step,Nat.cast_add,next,ite_eq_right b,next_position];dsimp only [width]
      rw [←ih];abel

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Classification (Listed PhysicalDiagram Rim StrictArcFamily TurnBox positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (inner)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (next_position original ringStart rotated_arcs shift_listed)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix
open scoped Classical Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}
def offset (z : Slot) (b : Bool) :=if b then z-2 else z
def indexAt (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) :=
  (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.indexing (offset (sourceOrigin C.cumulative p) (backwards C.cumulative.flip p)) p (backwards C.cumulative.flip p)).trans C.labels.centers
theorem owner_at_pose (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Slot) : indexAt C p (Central.Classification.SeventeenCentral.Annular.o j)=ownerAt D hb (place C.cumulative p j):=by
  have finite : ∀ a p b j,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.indexing (offset a b) p b (Central.Classification.SeventeenCentral.Annular.o j)=Central.Classification.SeventeenCentral.Annular.o (a+(if b then -j else j)):=by native_decide
  change C.labels.centers (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.indexing _ p _ (Central.Classification.SeventeenCentral.Annular.o j))=_
  rw [finite];exact C.labels.owner_at _
theorem center_at_pose (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (k : Fin 12) :
    indexAt C p (Central.Classification.SeventeenCentral.Annular.inner k)=Central.Classification.SeventeenCentral.Catalog.sites C.labels p k:=by
  change C.labels.centers (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.indexing _ p _ (Central.Classification.SeventeenCentral.Annular.inner k))=_
  rw [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.laws.1];exact C.labels.inner_at _
theorem shell_at_pose (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    indexAt C p (Central.Classification.SeventeenCentral.Annular.sh t)=C.patch.vertices (finCongr C.size.symm (Central.Classification.SeventeenCentral.Annular.cell C.cumulative (sector C.cumulative p t))) := by
  rw [correct_sector];change indexAt C p (Central.Classification.SeventeenCentral.Annular.inner (Fin.castAdd 2 t))=_
  rw [center_at_pose];change C.labels.core (Central.Classification.SeventeenCentral.Catalog.permute _ _)=_
  rw [(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.inverse p 0 t).2.2.2]
  exact C.labels.shell_at (finCongr C.size.symm (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p t))

theorem arcs_at_pose (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) :
    let b:=backwards C.cumulative.flip p
    ∃ t : TurnBox 17,Listed (positiveOwners (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.border b D.labels.2) (rimOrder (indexAt C p)) ∧
      StrictArcFamily (rimOrder (indexAt C p)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d) t := by
  let V:=C.cumulative;let a:=sourceOrigin V p;let b:=backwards V.flip p
  have original : Central.Classification.SeventeenCentral.Network.rim C.labels=ownerAt D hb:=funext C.labels.owner_at
  have old:=C.arcs;have listed:=C.listed;rw [original] at old listed
  have owner : rimOrder (indexAt C p)=fun j=>ownerAt D hb (place V p j):=by
    funext j;change indexAt C p (site j.val)=_
    rw [(by decide : ∀ j : Slot,site j.val=Central.Classification.SeventeenCentral.Annular.o j) j];exact owner_at_pose C p j
  change ∃ t : TurnBox 17,
      Listed (positiveOwners (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.border b D.labels.2)
        (rimOrder (indexAt C p)) ∧
      StrictArcFamily (rimOrder (indexAt C p)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d) t
  rw [owner]
  cases dir : b with
  | false =>
    obtain ⟨t, family, _⟩ := rotated_arcs old a
    have sync : (fun j : Slot => ownerAt D hb (a + j)) = (fun j => ownerAt D hb (place V p j)) := by
      funext j
      simp only [place, show backwards V.flip p = false from dir, Bool.false_eq_true, ite_false, a]
    rw [← sync]
    exact ⟨t, shift_listed listed a, family⟩
  | true =>
    obtain ⟨t, family, _⟩ := rotated_arcs old (a + 1)
    have sync : (fun j : Slot => ownerAt D hb (a + 1 + j)) ∘ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.rev =
        (fun j => ownerAt D hb (place V p j)) := by
      funext j
      change ownerAt D hb (a + 1 + DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.rev j) = _
      simp only [place, show backwards V.flip p = true from dir, ite_true]
      exact congrArg (ownerAt D hb) ((by decide : ∀ a j : Slot, a + 1 + DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.rev j = a + -j) a j)
    rw [← sync]
    exact ⟨DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.reverseTurns t, DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.order (shift_listed listed (a + 1)), DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.Mirror.arcs family⟩

def index (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) :=indexAt C C.pose
theorem at_owner (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (j : Slot) : index C (Central.Classification.SeventeenCentral.Annular.o j)=ownerAt D hb (place C.cumulative C.pose j):=owner_at_pose C C.pose j
theorem at_center (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (k : Fin 12) :
    index C (Central.Classification.SeventeenCentral.Annular.inner k)=Central.Classification.SeventeenCentral.Catalog.sites C.labels C.pose k:=center_at_pose C C.pose k
theorem at_shell (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    index C (Central.Classification.SeventeenCentral.Annular.sh t)=C.patch.vertices (finCongr C.size.symm (Central.Classification.SeventeenCentral.Annular.cell C.cumulative (sector C.cumulative C.pose t))) :=shell_at_pose C C.pose t
theorem ordered_arcs (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) :
    let b:=backwards C.cumulative.flip C.pose
    ∃ t : TurnBox 17,Listed (positiveOwners (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.border b D.labels.2) (rimOrder (index C)) ∧
      StrictArcFamily (rimOrder (index C)) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.centers b d) t :=arcs_at_pose C C.pose

variable {S : Finset Slot} {F : Central.Classification.SeventeenCentral.Annular.Frame}

def edge (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Slot) :=
  if backwards V.flip p then place V p (j+1) else place V p j
theorem old_endpoints (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Slot) :
    {edge V p j,edge V p j+1}=({place V p j,place V p (j+1)}:Finset Slot):=by
  have finite : ∀ (a j : Slot) (b : Bool),
      let g:=fun q : Slot=>a+(if b then -q else q)
      let k:=if b then g (j+1) else g j
      ({k,k+1}:Finset Slot)={g j,g (j+1)}:=by native_decide
  exact finite _ _ _

theorem old_interval (V : Central.Classification.SeventeenCentral.Annular.Course S F) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Slot) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot)
    (lo : cut V p t.val≤j.val) (hi : j.val<cut V p (t.val+1)) :
    ∃ k : Nat,k<Central.Classification.SeventeenCentral.Annular.run V (sector V p t) ∧ edge V p j=ringStart V (sector V p t)+(k:Slot):=by
  let s:=sector V p t;let w:=Central.Classification.SeventeenCentral.Annular.run V s;let l:=cut V p t.val;let x:=j.val-l
  have cast : (t.val : Central.Classification.SeventeenCentral.Annular.ShellSlot) = t := Fin.cast_val_eq_self _
  have price : cut V p (t.val + 1) = l + w := by
    rw [step, cast]
    rfl
  have shift : j.val=l+x:=by dsimp [l,x];omega
  have cap : x<w:=by omega
  have base := boundary V p t.val
  rw [cast] at base
  have start : j=(l:Slot)+(x:Slot):=by
    have e:=congrArg (fun k : Nat=>(k:Slot)) shift;simpa only [Fin.cast_val_eq_self,Nat.cast_add] using e
  cases rev : backwards V.flip p with
  | false=>
    simp only [place,rev,Bool.false_eq_true,ite_false,add_zero] at base
    refine ⟨x,cap,?_⟩;rw [edge,ite_eq_right (by simp [rev]),place,ite_eq_right (by simp [rev]),start]
    change sourceOrigin V p+((l:Slot)+(x:Slot))=ringStart V s+(x:Slot)
    rw [←add_assoc,base]
  | true=>
    simp only [place,rev,ite_true,next_position] at base
    let k:=w-1-x
    have total : w=x+1+k:=by dsimp [k];omega
    have z:=congrArg (fun v : Nat=>(v:Slot)) total
    push_cast at z
    have less : k < w := by
      dsimp only [k]
      omega
    refine ⟨k, less, ?_⟩
    rw [edge,ite_eq_left rev,place,ite_eq_left rev,start]
    change sourceOrigin V p+ -(((l:Slot)+(x:Slot))+1)=ringStart V s+(k:Slot)
    change sourceOrigin V p+ -(l:Slot)=ringStart V s+(w:Slot) at base
    rw [show sourceOrigin V p+ -(((l:Slot)+(x:Slot))+1)=(sourceOrigin V p+ -(l:Slot))-(x:Slot)-1 by abel,base,z];abel

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource

namespace DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (outside)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength (next_position ringStart)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear B17Unit22.SwitchMatrix
open scoped Classical Fin.NatCast
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem outer_at_pose (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (pose : Central.Classification.SeventeenCentral.Catalog.Pose) (zero : origins D hb=∅) (j : Slot) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot)
    (lo : cut C.cumulative pose t.val≤j.val) (hi : j.val<cut C.cumulative pose (t.val+1)) :
    ({indexAt C pose (Central.Classification.SeventeenCentral.Annular.o j),indexAt C pose (Central.Classification.SeventeenCentral.Annular.o (j+1)),indexAt C pose (Central.Classification.SeventeenCentral.Annular.sh t)}:Finset (Fin n))∈D.labels.1 := by
  let V:=C.cumulative;let p:=pose;let s:=sector V p t;let q:=edge V p j
  obtain ⟨k,ku,id⟩:=old_interval V p j t lo hi
  let l:=Central.Classification.SeventeenCentral.Annular.cuts V s.val
  have bound : Central.Classification.SeventeenCentral.Annular.cuts V (s.val + 1) ≤ 17 := by
    unfold Central.Classification.SeventeenCentral.Annular.cuts Central.Classification.SeventeenCentral.Annular.beforeCount
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 17)
  have step : Central.Classification.SeventeenCentral.Annular.cuts V (s.val + 1) = l + Central.Classification.SeventeenCentral.Annular.run V s := (Central.Classification.SeventeenCentral.Annular.bounds V).2.2 s
  change k < Central.Classification.SeventeenCentral.Annular.run V s at ku
  have upper : l + k < Central.Classification.SeventeenCentral.Annular.cuts V (s.val + 1) := by omega
  have take : l + k < 17 := upper.trans_le bound
  let i : Slot:=⟨l+k,take⟩
  have so : q=V.start+i:=by
    rw [show q=_ from id];change (V.start+(l:Slot))+(k:Slot)=V.start+i
    have add : i=(l:Slot)+(k:Slot):=by
      apply Fin.ext;change l+k=(l%17+k%17)%17;omega
    rw [add];abel
  have live : q∈K11.Classification.SeventeenEleven.Ear.Many.kept (origins D hb):=by simp [K11.Classification.SeventeenEleven.Ear.Many.kept,zero]
  have part := C.same_fan s i (show l ≤ l + k by omega) upper
  have pos : C.frame.side q=Central.Classification.SeventeenCentral.Annular.cell V s:=by
    rw [so];simpa only [Central.Classification.SeventeenCentral.Annular.side,Central.Classification.SeventeenCentral.Annular.source,zero,Finset.notMem_empty,ite_false] using part
  have shell : C.ears.w q=indexAt C pose (Central.Classification.SeventeenCentral.Annular.sh t):=by rw [shell_at_pose,←C.bound.fan q live,pos]
  have endpoints:=old_endpoints V p j
  have old : K11.Classification.SeventeenEleven.Ear.Many.ends (origins D hb) q={q,q+1}:=by
    rw [zero];exact (by decide : ∀ u : Slot,K11.Classification.SeventeenEleven.Ear.Many.ends ∅ u={u,u+1}) q
  have genuine:=C.ears.actual q live
  rw [old,show ({q,q+1}:Finset Slot)=_ from endpoints,shell] at genuine
  simp only [Finset.image_insert, Finset.image_singleton] at genuine
  rw [owner_at_pose C pose j, owner_at_pose C pose (j + 1)]
  convert genuine using 1
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem original_outer (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (zero : origins D hb=∅) (j : Slot) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot)
    (lo : cut C.cumulative C.pose t.val≤j.val) (hi : j.val<cut C.cumulative C.pose (t.val+1)) :
    ({index C (Central.Classification.SeventeenCentral.Annular.o j),index C (Central.Classification.SeventeenCentral.Annular.o (j+1)),index C (Central.Classification.SeventeenCentral.Annular.sh t)}:Finset (Fin n))∈D.labels.1 :=outer_at_pose C C.pose zero j t lo hi

def prevSeam (a : Central.Classification.SeventeenCentral.Annular.ShellSlot) (b : Bool) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (j : Central.Classification.SeventeenCentral.Annular.ShellSlot) :=
  ordered a b p j-(if backwards b p then 1 else 0)
theorem seam_at_pose (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (pose : Central.Classification.SeventeenCentral.Catalog.Pose) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    ({indexAt C pose (Central.Classification.SeventeenCentral.Annular.sh t),indexAt C pose (Central.Classification.SeventeenCentral.Annular.sh (t+1)),ownerAt D hb (place C.cumulative pose (cut C.cumulative pose (t.val+1):Slot))}:Finset (Fin n))∈D.labels.1 := by
  let V:=C.cumulative;let p:=pose;let a:=Central.Classification.SeventeenCentral.Annular.side (origins D hb) C.frame V.start
  let j:=prevSeam a V.flip p t;let h:=Central.Classification.SeventeenCentral.Annular.seamID V j
  have order : ∀ a b p t,
      let j:=prevSeam a b p t;let h:=Central.Classification.SeventeenCentral.Annular.link a b j.val
      ((DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p t=h ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p (t+1)=h+1) ∨
       (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p t=h+1 ∧ DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.MarkedAddress.act p (t+1)=h)) ∧
      ordered a b p (t+1)+(if backwards b p then 1 else 0)=j+1 := by native_decide
  have shapes:=order a V.flip p t
  have endPos : place V p (cut V p (t.val+1):Slot)=C.frame.port h:=by
    have src:=boundary V p (t.val+1)
    have pos : (((t.val+1:Nat):Central.Classification.SeventeenCentral.Annular.ShellSlot))=t+1 := by
      push_cast
      rfl
    rw [pos,show sector V p (t+1)+(if backwards V.flip p then 1 else 0)=j+1 from shapes.2] at src
    rw [src,C.same_port j,next_position,(Central.Classification.SeventeenCentral.Annular.bounds V).2.2 j,Nat.cast_add]
    unfold ringStart;abel
  let v:=fun s : Central.Classification.SeventeenCentral.Annular.ShellSlot=>C.patch.vertices (finCongr C.size.symm s)
  have rot : finRotate C.patch.size (finCongr C.size.symm h)=finCongr C.size.symm (h+1):=by
    have u : ∀ (m : Nat) (e : m=10) (q : Central.Classification.SeventeenCentral.Annular.ShellSlot),finRotate m (finCongr e.symm q)=finCongr e.symm (q+1):=by
      intro m eq;subst m;decide
    exact u C.patch.size C.size h
  have old : ({v h,v (h+1),ownerAt D hb (C.frame.port h)}:Finset (Fin n))∈D.labels.1:=by
    simpa only [v,rot,C.bound.link] using C.patch.outside (finCongr C.size.symm h)
  rw [shell_at_pose,shell_at_pose,correct_sector,correct_sector,endPos]
  rcases shapes.1 with ⟨left,right⟩|⟨left,right⟩
  · rw [left,right];exact old
  · rw [left,right,Finset.insert_comm];exact old
theorem true_seam (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (t : Central.Classification.SeventeenCentral.Annular.ShellSlot) :
    ({index C (Central.Classification.SeventeenCentral.Annular.sh t),index C (Central.Classification.SeventeenCentral.Annular.sh (t+1)),ownerAt D hb (place C.cumulative C.pose (cut C.cumulative C.pose (t.val+1):Slot))}:Finset (Fin n))∈D.labels.1 :=seam_at_pose C C.pose t

end
end DiskCovering.N29.Lower.B17.K10.Zero.Classification.SeventeenTen.FanLength.ZeroSource
