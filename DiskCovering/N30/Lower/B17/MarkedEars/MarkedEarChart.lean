module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal
public import DiskCovering.N30.Lower.B17.Ears.EarOrigin

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart
open DiskCovering.Geometry.Basic (length)
open Leaves.K9.LeafNineTariff hiding Price
open DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows Leaves.K9.LeafNineMount Unmarked.ZeroLocal Rings.RingMesh
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
variable {k : Nat} [NeZero k]

def ear (w : Code k) (j : Fin k) (a : Fin 3) : Triangle :=
  let u:=location w j a.val
  (17+u.val,17+(u+1).val,17+(u+2).val)

def genuine (r : Price) : Prop :=
  let w:Code k:=r.word
  34+k+(r.mesh k).faces.length≤88 ∧
  r.rims k=(List.finRange k).map (Unmarked.ZeroLocal.rim w) ∧
  (∀t∈r.outside k,(∃j : Fin k,∃i : Fin 3,i.val<widthAt w j ∧
    Unmarked.ZeroLocal.names t=Unmarked.ZeroLocal.names (Unmarked.ZeroLocal.mixed w j i.val)) ∨
    (∃j : Fin k,∃a : Fin 3,w.ear=some (j,a) ∧ Unmarked.ZeroLocal.names t=Unmarked.ZeroLocal.names (ear w j a)))
instance (r : Price) : Decidable (genuine (k:=k) r):=by unfold genuine;infer_instance

noncomputable section
open scoped Classical BigOperators
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hb : M.diagram.B=17) (p : Motion k) (r : Price)
local notation "D" => M.diagram
local notation "name" => Unmarked.ZeroLocal.addr M P hk hb p

def trueTip : Prop:=∀t∈r.tipFaces k,∃f∈DiskCovering.N30.Lower.B17.Leaf.core M,f.val=(Unmarked.ZeroLocal.names t).image name

theorem mixed (w : Code k) (net : Mesh M P hk hb p w) (j : Fin k) (i : Nat) (lt:i<widthAt w j) :
    ∃f : M.diagram.Face,f.val=(Unmarked.ZeroLocal.names (Unmarked.ZeroLocal.mixed w j i)).image name:=by
  obtain ⟨f,eq,_⟩:=net.exterior j i lt
  refine ⟨f,?_⟩
  simpa only [Unmarked.ZeroLocal.names,Unmarked.ZeroLocal.mixed,Finset.image_insert,Finset.image_singleton,rimName,ownName,Unmarked.Model.ZeroFaceSign.vertex] using eq

theorem pure (w : Code k) (net : Mesh M P hk hb p w) (j : Fin k) (i : Fin 3) (atEar:w.ear=some (j,i)) :
    ∃f∈layer D (Q D) 0,f.val=(Unmarked.ZeroLocal.names (ear w j i)).image name:=by
  obtain ⟨f,eq,pure⟩:=net.ear j i atEar
  refine ⟨f,pure,?_⟩
  simpa only [Unmarked.ZeroLocal.names,ear,Finset.image_insert,Finset.image_singleton,ownName] using eq

theorem cells (net : Mesh M P hk hb p r.word) (valid : genuine (k:=k) r) (tip : trueTip M P hk hb p r)
    {t : Triangle} (inRows:t∈(r.mesh k).faces) :
    (∀v∈corners t,17≤v ∧ v<34+k) ∧ ∃f : M.diagram.Face,f.val=(names t).image name:=by
  have sh (i : Fin k) : 17≤34+i.val ∧ 34+i.val<34+k:=by have hi:=i.isLt;omega
  have own (i : Fin 17) : 17≤17+i.val ∧ 17+i.val<34+k:=by have hi:=i.isLt;omega
  have sh' (i : Nat) : 17≤DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k i ∧ DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell k i<34+k:=by
    unfold DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.shell;have h:=Nat.mod_lt i (NeZero.pos k);omega
  change t∈r.rims k++r.outside k++r.tipFaces k at inRows
  rcases List.mem_append.mp inRows with out|tipped
  · rcases List.mem_append.mp out with rim|ex
    · rw [valid.2.1] at rim
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp rim
      exact ⟨by simp [corners,Unmarked.ZeroLocal.rim,sh,own],_,Unmarked.ZeroLocal.rim_labels M P hk hb p _ net j⟩
    let room (s : Triangle):=∀v∈names s,17≤v ∧ v<34+k
    have cast {a : Triangle} (range : room a) (equal : names t=names a) :
        ∀v∈corners t,17≤v ∧ v<34+k:=by
      intro v h
      apply range v
      rw [←equal]
      simpa only [names,corners,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using h
    rcases valid.2.2 _ ex with ⟨j,i,lt,e⟩|⟨j,i,tag,e⟩
    · obtain ⟨f,eq⟩:=mixed M P hk hb p _ net j i.val lt
      exact ⟨cast (by simp [room,names,Unmarked.ZeroLocal.mixed,sh,own]) e,f,eq.trans (congrArg (Finset.image name) e.symm)⟩
    · obtain ⟨f,_,eq⟩:=pure M P hk hb p _ net j i tag
      exact ⟨cast (by simp [room,names,ear,own]) e,f,eq.trans (congrArg (Finset.image name) e.symm)⟩
  obtain ⟨f,_,eq⟩:=tip _ tipped
  refine ⟨?_,f,eq⟩
  unfold MarkedEarRows.Price.tipFaces at tipped
  split at tipped
  · simp at tipped
  · have e:=List.mem_singleton.mp tipped;subst t;simp [corners,sh']

def chart (net : Mesh M P hk hb p r.word) (valid : genuine (k:=k) r) (tip : trueTip M P hk hb p r) :
    Chart D hb (r.mesh k) where
  start:=entry M P hk hb p 0
  back:=p.back
  first:=by change 34≤34+k;omega
  last:=valid.1
  site:=name
  owner i:=Unmarked.ZeroLocal.ownName M P hk hb p i
  face i:=if h:i<(r.mesh k).faces.length then
    ((cells M P hk hb p r net valid tip (List.getElem_mem h)).2).choose else P.outsideFace (receiver hk p 0)
  corners t i mem v hv:=by
    obtain ⟨hi,eq⟩:=List.mem_zipIdx' mem
    have atFace:=cells M P hk hb p r net valid tip (List.getElem_mem hi)
    have same:(r.mesh k).faces[i]=t:=eq.symm
    subst t
    obtain ⟨lo,up⟩:=atFace.1 v hv
    refine ⟨lo,up,?_⟩
    simp only [dite_eq_left hi,atFace.2.choose_spec]
    apply Finset.mem_image_of_mem
    simpa only [names,corners,List.mem_cons,List.not_mem_nil,or_false,Finset.mem_insert,Finset.mem_singleton] using hv

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart
