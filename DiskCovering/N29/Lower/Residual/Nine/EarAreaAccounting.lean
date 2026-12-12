module

public import DiskCovering.N29.Lower.Residual.Nine.EarAreaComplex

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action port rows)
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open Geometry.Basic (cross vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section

abbrev Pair := Site×Site
def edges (t : Triple) : List Pair := [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]
def outerRim := List.ofFn (fun i : Slot => (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (i+1),DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i))
def innerRim := List.ofFn (fun j : S => (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V j,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (j+1)))
def chains (t : TList) := (List.ofFn (fun j : Face => edges (t.get j))).flatten++innerRim++outerRim
def tailSlot (i : S) : Face := ⟨17+i.val,by omega⟩
def inner (w : Slot→ℕ) := (List.finRange 17).flatMap (fun i => (List.range (w i-1)).map (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.ss w i))
def accounting (w : Slot→ℕ) : Prop :=
  let t:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w
  shape w t ∧ (chains t).Perm ((chains t).map Prod.swap) ∧
    (List.ofFn (fun j : S => t.get (tailSlot j))).Perm (inner w)
instance (w) : Decidable (accounting w) := by unfold accounting;infer_instance

private theorem reverse_zero (l : List Pair) (F : Pair→ℝ) (rev : ∀ p,F p.swap= -F p)
    (equal : l.Perm (l.map Prod.swap)) : (l.map F).sum=0 := by
  have same := (equal.map F).sum_eq
  have neg : ((l.map Prod.swap).map F).sum= -(l.map F).sum := by
    clear same equal
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,rev,ih];ring
  linarith only [same,neg]

private theorem flatten_sum {α β : Type*} (l : List α) (edges : α→List β) (cost : β→ℝ) :
    (((l.map edges).flatten).map cost).sum=(l.map (fun i => ((edges i).map cost).sum)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.flatten_cons,List.map_append,List.sum_append,List.sum_cons,ih]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {marking : Fin n→Rim} {A : PhysicalDiagram d marking r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {P : ShellPatch (positiveOwners d) Q A.labels.1}
variable {hs : P.size=9} {B : Placed A Q hb P hs}

def cost (K : Canonical B) (p : Pair) := flow (point K (K.label p.1)) (point K (K.label p.2))
def volume (K : Canonical B) (t : Triple) := ((edges t).map (cost K)).sum

private theorem opposite (K : Canonical B) (p : Pair) : cost K p.swap= -cost K p := by
  dsimp [cost,flow,cross];ring

theorem actual_volume (K : Canonical B) (T : Orientation A.labels) (t : TList) (good : shape K.w t) (j : Face) :
    raw T d (f K t j)=volume K (t.get j) := by
  have dir:=oriented K T t good j 0
  let x:=site K t j 0
  let y:=site K t j 1
  let z:=site K t j 2
  have eq : f K t j={x,y,z} := rotated K t j 0
  have inj:= (label_inj K).comp (good.2.2.1 j)
  have r:=raw_dir (d:=d) T (inj.ne (by decide : (0:Fin 3)≠1)) (inj.ne (by decide : (0:Fin 3)≠2))
    (inj.ne (by decide : (1:Fin 3)≠2)) (eq ▸ dir)
  change raw T d ({x,y,z}:Finset (Fin n)) = _ at r
  rw [eq,r]
  change (if K.action.1 then -(orient (d x) (d y) (d z)) else orient (d x) (d y) (d z))/2=
    flow (point K x) (point K y)+ (flow (point K y) (point K z)+(flow (point K z) (point K x)+0))
  cases rev : K.action.1 <;> simp only [point,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,rev,ite_true,ite_false,Bool.false_eq_true] <;>
    dsimp [flow,orient,cross,vsub,DiskCovering.N29.Lower.Residual.Receiver.mirror,Geometry.Circle.mirror] <;> ring

theorem shell_stokes (K : Canonical B) (T : Orientation A.labels) (good : accounting K.w) :
    (∑ j : Face,raw T d (f K (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w) j))+shell K=owner K := by
  let t:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w
  have zero:=reverse_zero (chains t) (cost K) (opposite K) good.2.1
  have os : (outerRim.map (cost K)).sum= -owner K := by
    simp only [outerRim,List.map_ofFn,List.sum_ofFn,Function.comp_apply,cost,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atOwner,owner]
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _;dsimp [flow,cross];ring
  have ss : (innerRim.map (cost K)).sum=shell K := by
    simp only [innerRim,List.map_ofFn,List.sum_ofFn,Function.comp_apply,cost,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atShell,shell]
  have rows : (((List.ofFn (fun j : Face => edges (t.get j))).flatten).map (cost K)).sum=
      ∑ j : Face,raw T d (f K t j) := by
    have H:=flatten_sum (List.finRange 26) (fun j => edges (t.get j)) (cost K)
    simp only [List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn] at H
    rw [H];apply Finset.sum_congr rfl;intro j _;exact (actual_volume K T t good.1 j).symm
  simp only [chains,List.map_append,List.sum_append,rows,os,ss] at zero
  linarith only [zero]

theorem port_stokes (K : Canonical B) (T : Orientation A.labels) (good : accounting K.w) :
    strip K=∑ j : S,raw T d (f K (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w) (tailSlot j)) := by
  let t:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w
  have perm:=((good.2.2).map (volume K)).sum_eq
  simp only [List.map_ofFn,Function.comp_apply,List.sum_ofFn] at perm
  have port (i : Slot) : (((List.range (K.w i-1)).map (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.ss K.w i)).map (volume K)).sum=
      ∑ j∈Finset.range (K.w i-1),let k : S:=((cursor K.w i.val+j:ℕ):S)
        orient (point K (K.s (k+1))) (point K (K.s k)) (point K (K.o i))/2 := by
    have individual (j : ℕ) :
        volume K (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.ss K.w i j)=
         let k : S := ((cursor K.w i.val+j:ℕ):S)
         orient (point K (K.s (k+1))) (point K (K.s k)) (point K (K.o i))/2 := by
      simp only [volume,edges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.ss,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atOwner,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atShell]
      dsimp [flow,orient,cross,vsub];ring
    have sum_range (m : ℕ) : (((List.range m).map (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.ss K.w i)).map (volume K)).sum=
        ∑ j∈Finset.range m,volume K (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.ss K.w i j) := by
      induction m with
      | zero => simp
      | succ m ih => simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
          Finset.sum_range_succ,ih]
    rw [sum_range];exact Finset.sum_congr rfl (fun j _ => individual j)
  have all := flatten_sum (List.finRange 17) (fun i => (List.range (K.w i-1)).map (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.ss K.w i)) (volume K)
  change ((inner K.w).map (volume K)).sum=_ at all
  simp only [List.finRange,List.map_ofFn,Function.comp_def,List.sum_ofFn,port] at all
  have stripEq : strip K = ((inner K.w).map (volume K)).sum := by
    rw [all]
    simp only [strip,Nat.cast_add]
  rw [stripEq,←perm]
  exact Finset.sum_congr rfl (fun j _ => (actual_volume K T t good.1 _).symm)

theorem rim_stokes (K : Canonical B) (T : Orientation A.labels) : owner K=∑ f∈A.labels.1,raw T d f := by
  rw [raw_stokes,(rim17 A hb).2.2,Finset.sum_image]
  · let g:=fun i => cross (d (ownerAt A hb i)) (d (ownerAt A hb (nextOwner i)))/2
    have one (i : Slot) : flow (point K (K.o i)) (point K (K.o (i+1)))=g (side K.action i) := by
      dsimp only [flow,point]
      rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.sign]
      have eq:=(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.rim_id K.action).2 i
      cases b : K.action.1 <;> simp [edgeDir,b] at eq ⊢ <;> simp only [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.o,g,eq.1,eq.2]
    simp only [owner,one]
    exact Equiv.sum_comp (Equiv.ofBijective _ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.rim_id K.action).1) g
  · intro i _ j _ eq;exact (rim17 A hb).1 (congrArg Prod.fst eq)

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex
