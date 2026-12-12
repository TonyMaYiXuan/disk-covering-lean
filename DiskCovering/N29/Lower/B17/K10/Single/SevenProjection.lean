module

public import DiskCovering.N29.Lower.B17.K10.Single.SevenCircle
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenCircle
public import DiskCovering.N29.Lower.B17.K10.Single.SevenOrdinary
meta import DiskCovering.N29.Lower.B17.K10.Single.SevenOrdinary

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen (outside)
open Geometry.Basic (sqNorm)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

def Contact (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (j:Slot) :=
  let u:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (j-1);let v:=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j
  let s:=indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.sh j)
  ({u,v,s}:Finset (Fin n))∈D.labels.1 ∧ ∃ x:Point,sqNorm x=(q:ℝ)^2 ∧
    ∀ k∈({u,v}:Finset (Fin n)),sqDist x (scaled d k)≤1 ∧ ∀ t,sqDist x (scaled d k)≤sqDist x (scaled d t)

theorem contact (C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative)
    (M:CappedMinimum 29 n r d) (cap:r≤(Root.cap:ℝ)) (j:Slot)
    (one:width C.cumulative C.pose j=1) (outside:sector C.cumulative C.pose j≠E.marked) : Contact C j := by
  let g:=cut C.cumulative C.pose
  have next : g (j.val+1)=g j.val+1:=by dsimp only [g];rw [step,Fin.cast_val_eq_self,one]
  have mono : Monotone g:=by
    apply monotone_nat_of_le_succ;intro i;change cut _ _ i≤cut _ _ (i+1);rw [step];omega
  have top:g (j.val+1)≤17:=(mono (by omega : j.val+1≤10)).trans_eq (raw_turn C E)
  have bound : g j.val<17:=by omega
  let i:Fin 17:=⟨g j.val,bound⟩
  have cast : (g j.val:Fin 17)=i:=Fin.ext (Nat.mod_eq_of_lt bound)
  have start : (g ((j-1).val+1):Fin 17)=i:=by
    by_cases z:j=0
    · subst j;change (g 10:Fin 17)=_;rw [show g 10=17 from raw_turn C E,←cast]
      have init:g 0=0:=by simp [g,cut]
      rw [show (0:Slot).val=0 by decide,init];decide
    · rw [(by decide : ∀ k:Slot,k≠0→(k-1).val+1=k.val) j z,cast]
  have finish:(g (j.val+1):Fin 17)=i+1:=by rw [next,Nat.cast_add,cast,Nat.cast_one]
  have left : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose (j-1)=indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o i):=by
    unfold Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner;change indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o (g ((j-1).val+1):Fin 17))=_;rw [start]
  have right : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose j=indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o (i+1)):=by
    unfold Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner;change indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o (g (j.val+1):Fin 17))=_;rw [finish]
  have hit:=face_of_step C E C.pose i j outside (le_refl _) (by change g j.val<g (j.val+1);omega)
  let k:=edge C.cumulative C.pose i
  obtain ⟨x,norm,small,equal,nearest⟩:=switch (D:=D) (hb:=hb) M cap k
  have paid (h:Fin 17) (member:h∈({k,k+1}:Finset (Fin 17))) :
      sqDist x (scaled d (ownerAt D hb h))≤1 ∧ ∀ t,sqDist x (scaled d (ownerAt D hb h))≤sqDist x (scaled d t) := by
    rcases Finset.mem_insert.mp member with id|endpt
    · subst h;exact ⟨small,nearest⟩
    · have id:h=tip k:=Finset.mem_singleton.mp endpt
      rw [id,←equal];exact ⟨small,nearest⟩
  have endpoints:=old_endpoints C.cumulative C.pose i
  change ({k,k+1}:Finset (Fin 17))=_ at endpoints
  rw [endpoints] at paid
  unfold Contact;rw [left,right]
  refine ⟨hit,x,norm,?_⟩
  intro site listed
  simp only [owner_at_pose,Finset.mem_insert,Finset.mem_singleton] at listed
  rcases listed with rfl|rfl
  · exact paid _ (Finset.mem_insert_self _ _)
  · exact paid _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (cross dot length)
open Geometry.Rod (orient)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Zero.Classification.SeventeenTen.FanLength.ZeroSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.ShellCluster Geometry.Basic.OrthogonalPhase
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.SecondFrontier DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n:Nat} {d:Fin n→Point} {m:Fin n→Rim} {r:ℝ} {D:PhysicalDiagram d m r}
variable {S:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}
variable {C:Central.Classification.SeventeenCentral.Annular.Coordinates D S hb cv}

theorem direct (key:C.key=470) (j:Slot) : ∃ f,DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.deepSide C j f:=by
  have source : ∀ j:Slot,∃ f:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Core,(Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex j,Zero.Classification.SeventeenTen.FanLength.ZeroSource.RingArea.vertex (j+1))∈edges (corner 470 f) ∧
      (10∈verts (corner 470 f) ∨ 11∈verts (corner 470 f)) :=by native_decide
  simpa [DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.deepSide,key] using source j

theorem point_area (A:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (W:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding A.frame C) (M:CappedMinimum 29 n r d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (key:C.key=470) :
    (177711/10000:ℝ)≤(∑ i:Slot,cross (A.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode i)) (A.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode (i+1))))/2:=by
  choose f hit using direct (C:=C) key
  choose addr matchAt same using fun j=>DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.anchor A W j (f j) (hit j)
  have inj:Function.Injective addr:=by
    intro i j eq
    have w:=congrArg (fun k=>(W.row.walk.get k).a) eq
    exact (matchAt i).1.symm.trans (w.trans (matchAt j).1)
  have size:10=W.row.walk.length:=by
    have a:=Fintype.card_le_of_injective addr inj;have b:=W.size.2;simp only [Fintype.card_fin] at a;omega
  let e:=Equiv.ofBijective addr ((Fintype.bijective_iff_injective_and_card addr).mpr ⟨inj,by simpa using size⟩)
  have unique : Function.Injective (fun j:Fin W.row.walk.length=>(W.row.walk.get j).a):=by
    intro i j eq
    have z : (W.row.walk.map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Step.a).get ⟨i.val,by simp⟩=(W.row.walk.map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Step.a).get ⟨j.val,by simp⟩:=by simpa using eq
    exact Fin.ext (congrArg (fun k : Fin (W.row.walk.map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Step.a).length => k.val) ((List.nodup_iff_injective_get.mp W.simple) z))
  have next (i:Slot):addr (i+1)=finRotate W.row.walk.length (addr i):=by
    apply unique
    change (W.row.walk.get (addr (i+1))).a=(W.row.walk.get (finRotate W.row.walk.length (addr i))).a
    exact (matchAt (i+1)).1.trans ((W.next (addr i)).symm.trans (matchAt i).2.1).symm
  let g:=fun j=>cross (W.point j) (W.point (finRotate W.row.walk.length j))
  have orient:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.handedness W M cap coarse A.direction (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.chain_area A)
  have terms (i:Slot):cross (A.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode i)) (A.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode (i+1)))=W.sign*g (addr i):=by
    rw [same,same,next,orient]
    cases A.direction <;> simp [g,Geometry.Basic.OrthogonalPhase.reflected,orientation,reflect_cross]
  have bill:=winding_area W M cap
  rw [Finset.sum_congr rfl (fun i _=>terms i),←Finset.mul_sum,show (∑ i:Slot,g (addr i))=∑ j,g j from e.sum_comp g]
  exact bill

theorem polygon (A:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (W:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding A.frame C) (M:CappedMinimum 29 n r d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (key:C.key=470) (b:Bool) :
    (177711/10000:ℝ)≤(∑ i:Slot,cross (crossing A b i) (crossing A b (i+1)))/2:=by
  let z:=fun i=>A.V (DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.crossNode i)
  let g:=fun i:Slot=>cross (z i) (z (i+1))
  have h:=point_area A W M coarse cap key
  change _≤(∑ i,g i)/2 at h
  by_cases rev:b=true
  · subst b
    let f:=fun i:Slot=>sideAt A.swap true (i+1)
    have bi:Function.Bijective f:=(by decide : ∀ a:Bool,Function.Bijective (fun i:Slot=>sideAt a true (i+1))) _
    have term (i:Slot):cross (crossing A true i) (crossing A true (i+1))=g (f i):=by
      have id : sideAt A.swap true i=f i+1:=(by decide : ∀ a i,sideAt a true i=sideAt a true (i+1)+1) _ _
      change cross (reflect (z (sideAt A.swap true i))) (reflect (z (f i)))=_
      rw [reflect_cross,id];dsimp [g,cross];ring
    rw [Finset.sum_congr rfl (fun i _=>term i),show (∑ i:Slot,g (f i))=∑ i,g i from Equiv.sum_comp (Equiv.ofBijective f bi) g];exact h
  · have no:b=false:=by cases b <;> simp_all
    subst b
    let f:=sideAt A.swap false
    have bi:Function.Bijective f:=(by decide : ∀ a:Bool,Function.Bijective (sideAt a false)) _
    have each (i:Slot):cross (crossing A false i) (crossing A false (i+1))=g (f i):=by
      change cross (z (f i)) (z (f (i+1)))=_
      rw [show f (i+1)=f i+1 from (by decide : ∀ a i,sideAt a false (i+1)=sideAt a false i+1) _ _]
    rw [Finset.sum_congr rfl (fun i _=>each i),show (∑ i:Slot,g (f i))=∑ i,g i from Equiv.sum_comp (Equiv.ofBijective f bi) g];exact h

theorem arc (A:DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.Drawn C) (W:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.SecondCircle.Atlas.Winding A.frame C) (M:CappedMinimum 29 n r d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) (key:C.key=470) (b:Bool) (j:Slot) (h:Fin 5) :
    (let p:=SinglePair.Arc.bank.get h
     let k:=j+((SinglePair.Arc.step h).val:Slot);
     -(p.cosine:ℝ)*dot (crossing A b j) (crossing A b k)-(p.sine:ℝ)*cross (crossing A b j) (crossing A b k)≤
      ((q-2:ℚ):ℝ)^2*(p.intercept:ℝ)) := by
  let k:=j+((SinglePair.Arc.step h).val:Slot)
  obtain ⟨f,first⟩:=direct (C:=C) key (sideAt A.swap b j)
  obtain ⟨g,last⟩:=direct (C:=C) key (sideAt A.swap b k)
  cases b with
  | false=>
    have at':sideAt A.swap false k=sideAt A.swap false j+((SinglePair.Arc.step h).val:Slot):=
      (by decide : ∀ s:Bool,∀ i t:Slot,sideAt s false (i+t)=sideAt s false i+t) _ _ _
    exact SinglePair.Arc.original A W M coarse cap first last h at'
  | true=>
    have at':sideAt A.swap true j=sideAt A.swap true k+((SinglePair.Arc.step h).val:Slot):=
      (by decide : ∀ s:Bool,∀ i t:Slot,sideAt s true i=sideAt s true (i+t)+t) _ _ _
    have cost:=SinglePair.Arc.original A W M coarse cap last first h at'
    simp only [crossing,Geometry.Basic.OrthogonalPhase.reflected,eq_self,ite_true,reflect_dot,reflect_cross]
    dsimp only [k] at cost
    convert cost using 1
    dsimp [cross,dot]
    ring

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven
