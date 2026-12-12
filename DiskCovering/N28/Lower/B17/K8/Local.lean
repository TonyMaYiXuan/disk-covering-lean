module

public import DiskCovering.N28.Lower.B17.K8.Colors
public import DiskCovering.N28.Lower.B17.OneTriple
meta import DiskCovering.N28.Lower.B17.K8.Colors
meta import DiskCovering.N28.Lower.B17.OneTriple

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightLocal
open Root (upperRadius)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Classification.AnnularReading
open DiskCovering.N28.Lower.B17.K8.EightPatch DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords
open DiskCovering.N28.Lower.Energy.Area.Annulus.Weak (siteAt cycle)
open DiskCovering.N28.Lower.B17.K8.EightChords (site)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section

def perm (b : Fin 8) : Bool → Equiv.Perm (Fin 8)
  | false=>Equiv.addLeft b
  | true=>⟨fun j=>b-j,fun j=>b-j,sub_sub_cancel b,sub_sub_cancel b⟩

def count (dds : Bool):Nat:=if dds then 3 else 1
def steps (dds : Bool):Nat:=if dds then 3 else 2
def bound (dds : Bool):Nat:=if dds then 43 else 42
def key (dds : Bool) (i : Fin 8):Nat:=256*(ascii (if dds then "dss" else "ear"))+48+i.val

def allowed (dss : Bool) (a : Fin 8):Prop:=if dss then a=0 ∨ a=1 ∨ a=2 ∨ a=6
    else a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=7
instance (dss : Bool) (a : Fin 8):Decidable (allowed dss a):=by unfold allowed; infer_instance
private theorem covers_ear : ∀ b j : Fin 8,∃ (rev : Bool) (a : Fin 8),allowed false a ∧
    ∀ t∈([a,a+1,a+2]:List (Fin 8)),perm b rev t∈([j,j+1,j+2]:List (Fin 8)) :=by decide +kernel
private theorem covers_sweep : ∀ b j : Fin 8,∃ (rev : Bool) (a : Fin 8),allowed true a ∧
    ∀ t : Fin 3,∃ k : Fin 3,∀ v∈([a+t.val,a+t.val+1]:List (Fin 8)),
      perm b rev v=j+k.val ∨ perm b rev v=j+k.val+1 :=by decide +kernel
theorem catalog : ∀ (dss : Bool) (a : Fin 8),allowed dss a → key dss a∈DiskCovering.N28.Lower.B17.OneTriple.keyGroups.flatten :=by native_decide

variable {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)

def reading (h8 : A.rim.size=8) (b : Fin 8) (rev : Bool) : Reading 8 A.rim.size rev where
  map := (perm b rev).trans (finCongr h8.symm)
  step i := by
    cases rev
    · change Fin.cast h8.symm (b+finRotate 8 i)=finRotate _ (Fin.cast h8.symm (b+i))
      rw [DiskCovering.N28.Lower.B17.K8.EightChords.next A h8,finRotate_apply]; congr 1; abel
    · change finRotate _ (Fin.cast h8.symm (b-finRotate 8 i))=Fin.cast h8.symm (b-i)
      rw [DiskCovering.N28.Lower.B17.K8.EightChords.next A h8,finRotate_apply]; congr 1; abel

def goalDigit (i : Fin 8):Nat:=if i=0 then 3 else 2

inductive V | shell (i : Fin 8) | deep deriving DecidableEq
def V.id : V → Nat | .shell i=>34+i.val | .deep=>42

def triangle (dss : Bool) (a : Fin 8) (i : Fin (count dss)) : List V:=
  if dss then [.shell (a+i.val),.shell (a+i.val+1),.deep] else [.shell a,.shell (a+1),.shell (a+2)]

def label {rev} (S : Reading 8 A.rim.size rev) (v : Fin 28) : V → Fin 28
  | .deep=>v | .shell i=>A.rim.vertex (S.map i)

structure Local {rev : Bool} (S : Reading 8 A.rim.size rev) (dss : Bool) (a : Fin 8) where
  z : Fin 28
  group : Fin (count dss) → VoronoiFace d
  read : ∀ i,∀ t∈triangle dss a i,label A S z t∈(group i).val

private theorem ear_chart (h8 : A.rim.size=8) (b j : Fin 8) (raw : Ear A h8 j) :
    ∃ rev a,allowed false a ∧ Nonempty (Local A (reading A h8 b rev) false a) :=by
  obtain ⟨rev,a,ok,coords⟩:=covers_ear b j
  obtain ⟨f,verts⟩:=raw
  refine ⟨rev,a,ok,⟨⟨A.root.val,fun _=>f,?_⟩⟩⟩
  intro i t ht
  have original (v : Fin 8) (h:v∈[a,a+1,a+2]) : label A (reading A h8 b rev) A.root.val (.shell v)∈f.val :=by
    have e:=coords v h
    change site A h8 (perm b rev v)∈f.val
    rw [verts]
    rcases (by simpa using e : perm b rev v=j ∨ perm b rev v=j+1 ∨ perm b rev v=j+2) with e|e|e <;> rw [e] <;> simp
  rcases (by simpa [triangle] using ht : t=V.shell a ∨ t=V.shell (a+1) ∨ t=V.shell (a+2)) with rfl|rfl|rfl <;>
    apply original <;> simp

private theorem sweep_chart (h8 : A.rim.size=8) (b j : Fin 8) (raw : Sweep A h8 j) :
    ∃ rev a,allowed true a ∧ Nonempty (Local A (reading A h8 b rev) true a) :=by
  obtain ⟨rev,a,ok,coords⟩:=covers_sweep b j
  obtain ⟨z,_,verts⟩:=raw
  choose id edge using coords
  refine ⟨rev,a,ok,⟨⟨z,fun i=>row A h8 (j+(id i).val),?_⟩⟩⟩
  intro i t ht
  rw [verts]
  have original (v : Fin 8) (h:v∈[a+i.val,a+i.val+1]) :
      label A (reading A h8 b rev) z (.shell v)∈({site A h8 (j+(id i).val),site A h8 (j+(id i).val+1),z}:Finset _) :=by
    change site A h8 (perm b rev v)∈_
    rcases edge i v h with e|e <;> rw [e] <;> simp
  rcases (by simpa [triangle] using ht : t=V.shell (a+i.val) ∨ t=V.shell (a+i.val+1) ∨ t=.deep) with rfl|rfl|rfl
  · exact original _ (by simp)
  · exact original _ (by simp)
  · simp [label]

theorem chart (h17 : C.count=17) (h8 : A.rim.size=8) (Q : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (hp : PrivateWitnesses d σ) :
    ∃ (rev : Bool) (S : Reading 8 A.rim.size rev) (dss : Bool) (a : Fin 8),
      allowed dss a ∧ (∀i,A.advance (S.map i)=goalDigit i) ∧ Nonempty (Local A S dss a) :=by
  obtain ⟨n₁,_,n₃,five⟩:=DiskCovering.N28.Lower.B17.K8.EightJoint.original A h17 h8 Q ho hu hn hp
  obtain ⟨slot,H⟩:=Finset.card_eq_one.mp n₃
  let b:=Fin.cast h8 slot
  have raw (i : Fin 8):A.advance (Fin.cast h8.symm i)=(if i=b then 3 else 2) :=by
    have n:=DiskCovering.N28.Lower.B17.K8.EightAnnulus.ranges A h17 h8 Q ho hu hn (Fin.cast h8.symm i)
    have e : A.advance (Fin.cast h8.symm i)=3 ↔ i=b :=by
      have mem : Fin.cast h8.symm i∈Finset.univ.filter (fun j=>A.advance j=3) ↔ Fin.cast h8.symm i=slot :=by rw [H]; simp
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at mem
      exact mem.trans ⟨fun e=>Fin.ext (congrArg (fun j : Fin A.rim.size => j.val) e),
        fun e=>Fin.ext (congrArg (fun j : Fin 8 => j.val) e)⟩
    have ne : A.advance (Fin.cast h8.symm i)≠1:=by
      intro yes
      have pos:=Finset.card_pos.mpr (show (Finset.univ.filter (fun j=>A.advance j=1)).Nonempty from
        ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩⟩)
      change (Finset.univ.filter (fun j=>A.advance j=1)).card=0 at n₁
      omega
    split_ifs with he; exact e.mpr he; have :=e.not.mpr he; omega
  have read (rev) (i : Fin 8) : A.advance ((reading A h8 b rev).map i)=goalDigit i :=by
    rw [show (reading A h8 b rev).map i=Fin.cast h8.symm (perm b rev i) from rfl,raw]
    have eval : ∀ (b i : Fin 8) (r : Bool),perm b r i=b ↔ i=0 :=by decide
    simp only [eval,goalDigit]
  rcases local_faces A h17 h8 Q hu hn hp five with ⟨j,e⟩|⟨j,s⟩
  · obtain ⟨v,a,ok,H⟩:=ear_chart A h8 b j e
    exact ⟨v,reading A h8 b v,false,a,ok,read v,H⟩
  · obtain ⟨v,a,ok,H⟩:=sweep_chart A h8 b j s
    exact ⟨v,reading A h8 b v,true,a,ok,read v,H⟩

end
end DiskCovering.N28.Lower.B17.K8.EightLocal
