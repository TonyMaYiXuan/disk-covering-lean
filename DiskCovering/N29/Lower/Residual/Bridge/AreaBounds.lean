module

public import DiskCovering.N29.Lower.Residual.Bridge.CentralSites
public import DiskCovering.N29.Lower.Residual.Nine.ShellFlux
public import DiskCovering.N29.Lower.B15.K9

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
open DiskCovering.N29.Lower.Residual.Receiver (outer route)
open Geometry.Basic (cross length_nonneg)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows Nine.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows.Patches
open scoped Classical BigOperators Fin.NatCast
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}

def ownerLabel (R : Physical D x g) (f : Bool) (i : Slot) := R.label (oldSite g f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i))
def centerSite (R : Physical D x g) (f : Bool) (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site) := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite g f i)))
def outerPoly (R : Physical D x g) (f : Bool) := ∑ i:Slot,flow (centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)) (centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (i+1)))
def centralPoly (R : Physical D x g) (f : Bool) := flux9 (fun j => centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j)))

private theorem axis (R : Physical D x g) (f : Bool) (i : Slot) : ownerLabel R f i=R.label (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (oldOwner g f i)) := by
  simp [ownerLabel,oldSite,(by decide : ∀ i,slotCode (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)=.inr i)]

theorem owner_identity (R : Physical D x g) (f : Bool) : outerPoly R f=∑ ij∈D.labels.2,cross (d ij.1) (d ij.2)/2 := by
  obtain ⟨b,u,lab⟩ := R.rim
  let actual := ownerAt D b
  let cost := fun i : Slot => cross (d (actual i)) (d (actual (i+1)))
  let perm := fun i : Slot => u+oldOwner g f i-(if f then 1 else 0)
  have bij : Function.Bijective perm := by
    cases f
    · let e : Slot≃Slot := Equiv.addLeft u
      have eq : perm=e := by
        funext i
        change u+i-0=u+i
        rw [sub_zero]
      rw [eq]
      exact e.bijective
    · let e : Slot≃Slot := (Equiv.neg Slot).trans (Equiv.addLeft (u+pivot g-1))
      have eq : perm=e := by
        funext i
        change u+(pivot g-i)-1=(u+pivot g-1)+(-i)
        abel
      rw [eq]
      exact e.bijective
  let e := Equiv.ofBijective perm bij
  have step (i : Slot) : (if f then u+oldOwner g f (i+1) else u+oldOwner g f i)=e i ∧
      (if f then u+oldOwner g f i else u+oldOwner g f (i+1))=e i+1 := by
    change _=u+oldOwner g f i-(if f then 1 else 0) ∧ _=u+oldOwner g f i-(if f then 1 else 0)+1
    cases f <;> simp [oldOwner] <;> abel
  have oriented (i : Slot) : 2*flow (centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer i)) (centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer (i+1)))=cost (e i) := by
    have p (j : Slot) : centerSite R f (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j)=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (actual (u+oldOwner g f j))) :=
      congrArg (fun t => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d t)) ((axis R f j).trans (lab _))
    rw [p,p]
    dsimp only [cost]
    have eq := step i
    cases f <;> simp only [Bool.false_eq_true,ite_true,ite_false] at eq <;> rw [←eq.2,←eq.1] <;>
      dsimp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,DiskCovering.N29.Lower.Residual.Receiver.mirror,Geometry.Circle.mirror,flow,cross] <;> ring
  let pairs := fun i : Slot => (actual i,actual (i+1))
  have same : Finset.univ.image pairs=D.labels.2 := (rim17 D b).2.2.symm
  have injective : Function.Injective pairs := fun i j eq => (rim17 D b).1 (congrArg Prod.fst eq)
  have total : 2*outerPoly R f=∑ i,cost i := by
    rw [outerPoly,Finset.mul_sum];simp only [oriented];exact e.sum_comp cost
  rw [←same,Finset.sum_image injective.injOn,←Finset.sum_div]
  change outerPoly R f=(∑ i,cost i)/2
  linarith only [total]

theorem charge_owner (R : Physical D x g) (f : Bool) (hn : n=29) : outerPoly R f≤(39*(13/10:ℝ))*r^2 := by
  obtain ⟨hb,_,_⟩ := R.rim
  have bound := D.incidences.recurs.owner_area_bound
  have card : D.labels.1.card=39 := by have t := D.incidences.face_count;omega
  rw [card] at bound
  rw [owner_identity,←Finset.sum_div]
  linarith only [bound]

theorem supports (R : Physical D x g) (f : Bool) (ok : «matches» g f=true) (j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S) :
    ∃ a∈positiveOwners d,({inside R f j,inside R f (j+1),a}:Finset (Fin n))∈D.labels.1 := by
  let w := sourceFor g f
  let z : Run := ((j.val+2:ℕ):Run)
  let k : Slot := ((startAt w z+w z:ℕ):Slot)
  let t : Finset DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.Site := {DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk z),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner (walk (z+1)),DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer k}
  have m : t∈centers w := by
    unfold centers
    apply Finset.mem_union_right
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have route := ok
  unfold «matches» at route
  have original := R.triangles _ ((of_decide_eq_true route) t m)
  obtain ⟨hb,u,rim⟩ := R.rim
  have own : ownerLabel R f k∈positiveOwners d := by rw [axis,rim,←(rim17 D hb).2.1];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have steps' : walk z=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j ∧ walk (z+1)=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (j+1) :=
    (by decide : ∀ j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S,let z : Run := ((j.val+2:ℕ):Run);walk z=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell j ∧ walk (z+1)=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.shell (j+1)) j
  exact ⟨ownerLabel R f k,own,by simpa only [t,Finset.image_insert,Finset.image_singleton,steps'.1,steps'.2,inside,ownerLabel] using original⟩

theorem cycle_indices (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S→Fin n) (inj : Function.Injective y) (mem : ∀ j,y j∈Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
    (around : ∀ j,∃ o∈positiveOwners d,({y j,y (j+1),o}:Finset (Fin n))∈D.labels.1) :
    ∃ e : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S≃DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S,(∀ j,y j=patchSite P hs (e j)) ∧ (∀ i,closeStep (e i) (e (i+1))) := by
  let w := patchSite P hs
  have wi : Function.Injective w := P.vertices.injective.comp (finCongr hs.symm).injective
  have yc (j) : ∃ i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S,y j=w i := by
    have member : y j∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := mem j
    rw [←P.vertex_set] at member
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp member
    exact ⟨finCongr hs k,by simpa [w,patchSite] using eq.symm⟩
  choose h same using yc
  have hi : Function.Injective h := fun i j eq => inj ((same i).trans ((congrArg w eq).trans (same j).symm))
  let e := Equiv.ofBijective h ⟨hi,Finite.surjective_of_injective hi⟩
  have edge (j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S) : closeStep (e j) (e (j+1)) := by
    obtain ⟨o,own,face⟩ := around j
    have yq (j) : y j∈Q := (Finset.mem_filter.mp (mem j)).1
    have oq := Finset.disjoint_right.mp A.nonowners own
    obtain ⟨k,id⟩ := only_shell_support D A P (inj.ne ((by decide : ∀ j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S,j≠j+1) j)) (yq j) (yq (j+1))
      face (by simp) (by simp) (fun sub => oq (sub (by simp)))
    let a := finCongr hs k
    have rot : P.vertices k=w a := by simp [w,a,patchSite]
    have rot' : P.vertices (finRotate _ k)=w (a+1) := by
      have cast : finCongr hs.symm a=k := (finCongr hs).symm_apply_apply k
      change P.vertices (finRotate P.size k)=P.vertices (finCongr hs.symm (a+1))
      rw [←DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.rotate_cast hs,cast]
    have no := Finset.disjoint_right.mp A.nonowners (P.genuine_owner k)
    have clear (j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S) : y j≠P.supporter k := fun eq => no (eq ▸ yq j)
    have only (s : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S) (inT : y s∈({y j,y (j+1),o}:Finset (Fin n))) : h s=a ∨ h s=a+1 := by
      rw [id] at inT
      simp only [Finset.mem_insert,Finset.mem_singleton,rot,rot',clear s,or_false] at inT
      exact inT.imp (fun eq => wi ((same s).symm.trans eq)) (fun eq => wi ((same s).symm.trans eq))
    have different := hi.ne ((by decide : ∀ j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S,j≠j+1) j)
    exact (by decide : ∀ (i j a : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S),i≠j → (i=a ∨ i=a+1) → (j=a ∨ j=a+1) → closeStep i j)
      _ _ a different (only _ (by simp)) (only _ (by simp))
  exact ⟨e,same,edge⟩

private theorem match_cycle (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (y : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S→Fin n) (inj : Function.Injective y) (mem : ∀ j,y j∈Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)
    (around : ∀ j,∃ o∈positiveOwners d,({y j,y (j+1),o}:Finset (Fin n))∈D.labels.1) :
    |flux9 (fun j => d (y j))|=|flux9 (fun j => d (patchSite P hs j))| := by
  obtain ⟨e,same,edge⟩ := cycle_indices A P hs y inj mem around
  have sites : (fun j => d (y j))=(fun j => d (patchSite P hs j))∘e := funext (fun j => congrArg d (same j))
  rw [sites];exact flux_relabel _ edge _

theorem charge_shell (R : Physical D x g) (T : Remaining D Q hb x) (f : Bool) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (_M : CappedMinimum 29 n r d) (_W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (hn : n=29)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) : centralPoly R f≤(11*(13/10:ℝ))*r^2 := by
  have sz : (Classification.Eighteen.shell Q (positiveOwners d) D.labels.1).card=9 := P.size_eq.symm.trans hs
  obtain ⟨v,o,a,L,G,area,pos,_⟩ := original_nine_positive A hu (by have size := T.eleven;omega) (by omega) sz
    (fun _ _ _ => True) (by intros;trivial)
  have lab := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.shell_labels R T f
  have raw := match_cycle A P hs (inside R f) lab.1 lab.2 (supports R f ok)
  have inc (j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S) : ({v j,v (j+1),o j}:Finset (Fin n))∈D.labels.1 := by
    simpa only [(by decide : ∀ j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S,finRotate 9 j=j+1)] using L.2.2.2 j
  have gp := match_cycle A P hs v L.1 (fun j => L.2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    (fun j => ⟨o j,L.2.2.1 j,inc j⟩)
  have sign (j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S) : 0≤cross (d (v j)) (d (v (j+1))) := by
    rw [←(by decide : ∀ j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S,finRotate 9 j=j+1) j,G.2.1]
    exact mul_nonneg (mul_nonneg (length_nonneg _) (length_nonneg _)) (Real.sin_nonneg_of_nonneg_of_le_pi (pos j) (a j).property.2)
  have nn : 0≤flux9 (fun j => d (v j)) := Finset.sum_nonneg (fun j _ => div_nonneg (sign j) (by norm_num))
  have orient (p q : Point) : flow (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f p) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f q)=
      (if f then -1 else 1:ℝ)*flow p q := by cases f <;> dsimp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,DiskCovering.N29.Lower.Residual.Receiver.mirror,Geometry.Circle.mirror,flow,cross] <;> ring
  have real : centralPoly R f=(if f then -1 else 1:ℝ)*flux9 (fun j => d (inside R f j)) := by
    simp only [centralPoly,flux9,centerSite,inside,orient,←Finset.mul_sum]
  have identity : |centralPoly R f|=flux9 (fun j => d (v j)) := by
    rw [real,abs_mul,show |(if f then -1 else 1:ℝ)|=1 by cases f <;> norm_num,one_mul,raw,←gp,abs_of_nonneg nn]
  have top := (le_abs_self (centralPoly R f)).trans_eq identity
  change (∑ i,cross (d (v i)) (d (v (finRotate 9 i))))≤((2*Q.card-9-2:ℕ):ℝ)*(26/10)*r^2 at area
  rw [T.eleven] at area
  simp only [flux9,flow,←Finset.sum_div] at top
  simp only [(by decide : ∀ j : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.S,finRotate 9 j=j+1)] at area
  norm_num at area
  linarith only [top,area]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea
