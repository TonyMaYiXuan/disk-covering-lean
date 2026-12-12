module

public import DiskCovering.N29.Lower.Residual.Nine.EarLocalKeys
public import DiskCovering.N29.Lower.Residual.Nine.EarPatchChord
public import DiskCovering.N29.Lower.Residual.Twelve.PatchForm

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
open DiskCovering.N29.Lower.Residual.Receiver (edges)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

def baseLabel (K : Canonical B) (x : Fin n) (v : Vertex) := v.elim x K.s
def triangle (K : Canonical B) (x : Fin n) (t : Trip) : Finset (Fin n) :=
  {baseLabel K x t.1,baseLabel K x t.2.1,baseLabel K x t.2.2}
structure Data (K : Canonical B) where
  key : Key
  valid : key∈active
  shapeOK : shape key=true
  center : Fin n
  away : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan key=true → center∉Finset.univ.image P.vertices
  edges : ∀ e∈extraEdges key,sqDist (d (baseLabel K center e.1)) (d (baseLabel K center e.2))≤(2*r)^2
  faces : ∀ j : Fin (extraFaces key).length,triangle K center ((extraFaces key).get j)∈onBlock D.labels.1 Q

theorem from_slots (K : Canonical B) (H : PatchSlots P K.s) : Nonempty (Data K) := by
  rcases H with ⟨k,w,h,le⟩|⟨x,deep,t,markedMask,sub⟩
  · let p:=di k
    obtain ⟨flag,idx,ok⟩:=catalog.1 k
    refine ⟨⟨p,Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),ok,K.o 0,
      by simp [p,flag],?_,?_⟩⟩
    · intro e he
      simp only [p,extraEdges,flag,Bool.false_eq_true,ite_false,idx,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> apply le <;> simp
    · intro j
      have list : extraFaces p=[(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh k,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh (k+1),DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh (k+2))] := by
        simp only [p,extraFaces,flag,Bool.false_eq_true,ite_false,idx]
      have hit : (extraFaces p).get j∈[(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh k,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh (k+1),DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh (k+2))] := by
        rw [←list]
        exact List.get_mem _ _
      rw [List.mem_singleton.mp hit]
      change {K.s k,K.s (k+1),K.s (k+2)}∈onBlock D.labels.1 Q
      simpa only [Finset.image_insert,Finset.image_singleton] using h.1
  · let p:=fa t
    obtain ⟨flag,marks,ok⟩:=catalog.2.1 t markedMask
    obtain ⟨rail,faces⟩:=sub t (Finset.Subset.refl _)
    refine ⟨⟨p,Finset.mem_union_right _ (Finset.mem_image_of_mem _ markedMask),ok,x,
      fun _=>(Finset.mem_sdiff.mp deep).2,?_,?_⟩⟩
    · intro e he
      simp only [p,extraEdges,flag,ite_true,List.mem_map] at he
      obtain ⟨j,hj,rfl⟩:=he
      apply rail j
      simpa only [marks] using of_decide_eq_true (List.mem_filter.mp hj).2
    · intro j
      have list : extraFaces p=(List.filter (fun a => decide (a+1∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask p)) (marked p)).map
          (fun a => (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.deep,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh a,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh (a+1))) := by simp only [p,extraFaces,flag,ite_true]
      have hit : (extraFaces p).get j∈(List.filter (fun a => decide (a+1∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask p)) (marked p)).map
          (fun a => (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.deep,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh a,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh (a+1))) := by
        rw [←list]
        exact List.get_mem _ _
      obtain ⟨a,ha,e⟩ := List.mem_map.mp hit
      rw [←e]
      have pair:=List.mem_filter.mp ha
      have first : a∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask (fa t) := of_decide_eq_true (List.mem_filter.mp pair.1).2
      have last : a+1∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask (fa t) := of_decide_eq_true pair.2
      rw [marks] at first last
      obtain ⟨w,H⟩ := faces a first last
      exact H.1


end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
