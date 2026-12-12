module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFaceSign

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Rings.RingMesh Leaves.K9.LeafNineTariff
open scoped Fin.NatCast
variable {k : ℕ} [NeZero k]

def code (r : Rate) : Code k:=⟨fun j=>(r.widths.getD j.val 0:Fin 4),none⟩

def rim (w : Code k) (j : Fin k) : Triangle :=
  (34+j.val,34+(j+1).val,17+(walked w (j.val+1)).val)

def mixed (w : Code k) (j : Fin k) (i : ℕ) : Triangle :=
  (34+j.val,17+(location w j i).val,17+(location w j (i+1)).val)

def corners (t : Triangle) := [t.1,t.2.1,t.2.2]
def names (t : Triangle) : Finset ℕ:={t.1,t.2.1,t.2.2}

def chartOK (k : ℕ) [NeZero k] (r : Rate) : Prop :=
  let w:Code k:=code r
  34+k+(shape k r).faces.length≤88 ∧
  rimRows k r=(List.finRange k).map (rim w) ∧
  (∀t∈ownerRows k r,∃j : Fin k,∃i : Fin 3,i.val<widthAt w j ∧ t=mixed w j i.val) ∧
  (∀t∈r.caps,t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ t.2.2<k ∧
    ((t.2.1:Fin k)=t.1+1 ∨ (t.2.2:Fin k)=t.2.1+1 ∨ (t.1:Fin k)=t.2.2+1)) ∧
  (r.caps.map names).Nodup
instance (k : ℕ) [NeZero k] (r : Rate) : Decidable (chartOK k r):=by unfold chartOK;infer_instance

open DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hb : M.diagram.B=17) (p : Motion k)
local notation "D" => M.diagram

def addr (v : ℕ) := if v<34 then owner M P hk hb p (v-17:ℕ) else Model.ZeroFaceSign.vertex M P hk p (v-34:ℕ)
theorem ownName (i : Fin 17) : addr M P hk hb p (17+i.val)=owner M P hk hb p i:=by
  have hi:=i.isLt;simp [addr,show 17+i.val<34 by omega]
theorem rimName (i : Fin k) : addr M P hk hb p (34+i.val)=Model.ZeroFaceSign.vertex M P hk p i:=by simp [addr]

def capSites (t : Triangle) : Finset (Fin M.diagram.m):=
  {Model.ZeroFaceSign.vertex M P hk p (t.1:Fin k),Model.ZeroFaceSign.vertex M P hk p (t.2.1:Fin k),
    Model.ZeroFaceSign.vertex M P hk p (t.2.2:Fin k)}
def RawCaps (r : Rate) := ∀t∈r.caps,∃f∈DiskCovering.N30.Lower.B17.Leaf.core M,f.val=capSites M P hk p t

theorem rim_labels (w : Code k) (net : Mesh M P hk hb p w) (j : Fin k) :
    (Model.ZeroFaceSign.rimFace M P hk p j).val=(names (rim w j)).image (addr M P hk hb p):=by
  have ends:=congrArg (Finset.image (fun i : Fin k=>P.vertex (i.cast hk.symm))) (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.across p j)
  have add:=congrArg (fun T : Finset (Fin M.diagram.m)=>T∪{Model.ZeroFaceSign.apex M P hk p j}) ends.symm
  simp only [rim,names,Finset.image_insert,Finset.image_singleton,ownName,rimName,net.support]
  rw [Model.ZeroFaceSign.rimFace,P.outside_vertices]
  simpa only [Model.ZeroFaceSign.vertex,Model.ZeroFaceSign.apex,receiver,rim_step M P hk,Finset.image_insert,
    Finset.image_singleton,Finset.insert_union,Finset.singleton_union] using add

theorem cap_labels {t : Triangle} (big : t.1<t.2.1 ∧ t.2.1<t.2.2 ∧ t.2.2<k) :
    (names (capRow k t)).image (addr M P hk hb p)=capSites M P hk p t:=by
  have a:t.1<k:=by omega
  have b:t.2.1<k:=by omega
  simp only [names,capRow,shell,Finset.image_insert,Finset.image_singleton,capSites]
  have id (i : ℕ) (hi : i<k) : addr M P hk hb p (34+i%k)=Model.ZeroFaceSign.vertex M P hk p (i:Fin k):=by
    simpa only [Fin.val_natCast] using rimName M P hk hb p (i:Fin k)
  rw [id _ a,id _ b,id _ big.2.2]

variable {r : Rate} (net : Mesh M P hk hb p (code r))

include net in
theorem cells (ok : chartOK k r) (real : RawCaps M P hk p r) {t : Triangle}
    (hit : t∈(shape k r).faces) :
    (∀v∈corners t,17≤v ∧ v<34+k) ∧ ∃f : M.diagram.Face,f.val=(names t).image (addr M P hk hb p):=by
  obtain ⟨_,rims,bands,caps,_⟩:=ok
  change t∈rimRows k r++ownerRows k r++r.caps.map (capRow k) at hit
  have room (j : Fin 17) : 17≤17+j.val ∧ 17+j.val<34+k:=by have h:=j.isLt;omega
  have sh (j : Fin k) : 17≤34+j.val ∧ 34+j.val<34+k:=by have h:=j.isLt;omega
  rcases List.mem_append.mp hit with both|cm
  · rcases List.mem_append.mp both with a|b
    · rw [rims] at a;obtain ⟨j,_,rfl⟩:=List.mem_map.mp a
      refine ⟨?_,_,rim_labels M P hk hb p _ net j⟩
      simp [corners,rim,sh,room]
    · obtain ⟨j,i,lt,rfl⟩:=bands _ b
      obtain ⟨f,eq,_⟩:=net.exterior j i.val lt
      refine ⟨?_,f,?_⟩
      · simp [corners,mixed,sh,room]
      · simpa only [names,mixed,Finset.image_insert,Finset.image_singleton,rimName,ownName,Model.ZeroFaceSign.vertex] using eq
  · obtain ⟨c,hc,rfl⟩:=List.mem_map.mp cm
    obtain ⟨f,_,eq⟩:=real c hc
    obtain ⟨ab,bc,ck,_⟩:=caps c hc
    refine ⟨?_,f,eq.trans (cap_labels M P hk hb p ⟨ab,bc,ck⟩).symm⟩
    have small (n : ℕ) : 17≤shell k n ∧ shell k n<34+k:=by
      have h:=Nat.mod_lt n (NeZero.pos k);unfold shell;omega
    simp [capRow,corners,small]

def chart (ok : chartOK k r) (real : RawCaps M P hk p r) : Leaves.K9.LeafNineMount.Chart D hb (shape k r) where
  start:=entry M P hk hb p 0
  back:=p.back
  first:=by change 34≤34+k;omega
  last:=ok.1
  site:=addr M P hk hb p
  owner j:=ownName M P hk hb p j
  face i:=if h:i<(shape k r).faces.length then
      ((cells M P hk hb p net ok real (List.getElem_mem h)).2).choose else P.outsideFace (receiver hk p 0)
  corners t i used v vm:=by
    obtain ⟨hi,eq⟩:=List.mem_zipIdx' used
    have orig:=cells M P hk hb p net ok real (List.getElem_mem hi)
    have same:(shape k r).faces[i]=t:=eq.symm
    subst t
    obtain ⟨lo,up⟩:=orig.1 v vm
    refine ⟨lo,up,?_⟩
    simp only [dite_eq_left hi,orig.2.choose_spec]
    apply Finset.mem_image_of_mem
    simpa only [names,corners,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using vm

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
