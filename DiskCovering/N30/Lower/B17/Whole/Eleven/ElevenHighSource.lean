module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenDegrees
public import DiskCovering.N30.Lower.B17.FourDeep.Anchor
public import DiskCovering.N30.Lower.Classification.UnifiedKernels.OriginalTerms

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenHigh
open Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length sqNorm)
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open scoped BigOperators Fin.NatCast

def split (i : Fin 13) : Vertex :=
  if h:i.val<11 then .inl ⟨i.val,h⟩ else .inr ⟨i.val-11,by omega⟩
def shellId (i : Rim) : Fin 30 := ⟨17+i.val,by omega⟩
def innerId (i : Fin 13) : Fin 30 := ⟨17+i.val,by omega⟩
def ownerId (i : Fin 17) : Fin 30 := ⟨i.val,by omega⟩

def regular (m : Fin 1038) : Bool :=
  let g:=base m
  decide (g.inner (.inr 0)=6 ∧ g.inner (.inr 1)=6 ∧
    (∀i : Rim,g.inner (.inl i)≤5 ∧ g.word i≤3) ∧ (∑i : Rim,g.word i)=17)

def «prefix» (g : Graph) (n : ℕ) : Fin 17 := ((∑k∈Finset.range n,g.word (k:Rim):ℕ):Fin 17)

inductive FaceRow where
  | outer (i : Rim) (offset : ℕ)
  | rim (i : Rim)
  | core (i j k : Fin 13)
  deriving Inhabited, DecidableEq

def FaceRow.good (g : Graph) : FaceRow→Bool
  | .outer i k => decide (k<g.word i)
  | .rim _ => true
  | .core i j k => decide (i<j ∧ j<k ∧ ({split i,split j,split k}:Finset Vertex)∈triangles g)

def FaceRow.corners (g : Graph) (r : FaceRow) : Fin 3→Fin 30 := match r with
  | .outer i k => ![shellId i,ownerId («prefix» g i.val+(k:Fin 17)),ownerId («prefix» g i.val+(k:Fin 17)+1)]
  | .rim i => ![shellId i,shellId (i+1),ownerId («prefix» g (i.val+1))]
  | .core i j k => ![innerId i,innerId j,innerId k]

def rows (g : Graph) : List FaceRow :=
  let shell:=List.finRange 11
  let names:=List.finRange 13
  let core:=names.flatMap fun a=>names.flatMap fun b=>names.filterMap fun c=>
    if a<b ∧ b<c then
      let t:=FaceRow.core a b c
      if g.adj (split a) (split b) && g.adj (split a) (split c) && g.adj (split b) (split c)
      then some t else none
    else none
  (shell.flatMap fun i=>(List.range (g.word i)).map (FaceRow.outer i)) ++ shell.map FaceRow.rim ++ core

def row (m : Fin 1038) (i : Fin 41) := (rows (base m)).getD i.val (.rim 0)
def pinNode (j : Fin 17) : Fin 88 := ⟨71+j.val,by omega⟩
def centerNode (j : Fin 30) : Fin 88 := ⟨70-j.val,by omega⟩
def faceNode (j : Fin 41) : Fin 88 := ⟨40-j.val,by omega⟩

structure Packet where
  model : Fin 1038
  rodGrid : ℕ
  rod : Array ℕ
  pinGrid : ℕ
  pin : Array ℤ

def rodPrice (p : Packet) (n : ℕ) : ℚ := (p.rod.getD n 0:ℚ)/p.rodGrid
def pinPrice (p : Packet) (j : Fin 17) : ℚ := (p.pin.getD j.val 0:ℚ)/p.pinGrid
def pinRows (p : Packet) : List (Classification.UnifiedKernels.HermitianBudget.Row 88) :=
  (List.finRange 17).flatMap fun i=>[Classification.UnifiedKernels.HermitianBudget.rodRow (pinNode i) (centerNode (ownerId i)) (rodPrice p (2*i.val)) 1,
    Classification.UnifiedKernels.HermitianBudget.rodRow (pinNode i) (centerNode (ownerId (i+1))) (rodPrice p (2*i.val+1)) 1]
def faceRows (p : Packet) : List (Classification.UnifiedKernels.HermitianBudget.Row 88) :=
  (List.finRange 41).flatMap fun i=>(List.finRange 3).map fun j=>
    Classification.UnifiedKernels.HermitianBudget.rodRow (faceNode i) (centerNode ((row p.model i).corners (base p.model) j))
      (rodPrice p (34+3*i.val+j.val)) 1
def unitRows (p : Packet) : List (Classification.UnifiedKernels.HermitianBudget.Row 88) :=
  (List.finRange 17).map fun i=>Classification.UnifiedKernels.HermitianBudget.pinRow (pinNode i) (pinPrice p i)
def system (p : Packet) := pinRows p ++ faceRows p ++ unitRows p
def objective := Classification.UnifiedKernels.OriginalTerms.polygon (n:=88) 0 ((List.finRange 17).map fun i=>(pinNode i,pinNode (i+1)))

def accept (p : Packet) : Bool :=
  decide (0<p.rodGrid ∧ p.rodGrid≤1024 ∧ 0<p.pinGrid ∧ p.rod.size=157 ∧ p.pin.size=17 ∧
    (rows (base p.model)).length=41 ∧ ∀i : Fin 41,(row p.model i).good (base p.model)=true) &&
  Classification.UnifiedKernels.HermitianBudget.check upperRadiusQ DiskCovering.N30.Lower.B17.FourDeep.anchorFloor (system p) objective

theorem row_good (p : Packet) (ok : accept p=true) (j : Fin 41) :
    (row p.model j).good (base p.model)=true := by
  unfold accept at ok
  have info:=of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  exact info.2.2.2.2.2.2 j

theorem local_sound (p : Packet) (ok : accept p=true) (z : Fin 88→Point)
    (pins : ∀i,sqNorm (z (pinNode i))=1)
    (before : ∀i,sqDist (z (pinNode i)) (z (centerNode (ownerId i)))≤(upperRadiusQ:ℝ)^2)
    (after : ∀i,sqDist (z (pinNode i)) (z (centerNode (ownerId (i+1))))≤(upperRadiusQ:ℝ)^2)
    (faces : ∀i j,sqDist (z (faceNode i)) (z (centerNode ((row p.model i).corners (base p.model) j)))≤(upperRadiusQ:ℝ)^2)
    (floor : (DiskCovering.N30.Lower.B17.FourDeep.anchorFloor:ℝ)≤(1/2)*∑i : Fin 17,cross (z (pinNode i)) (z (pinNode (i+1)))) : False := by
  apply Classification.UnifiedKernels.HermitianBudget.sound upperRadiusQ DiskCovering.N30.Lower.B17.FourDeep.anchorFloor _ _ (Bool.and_eq_true_iff.mp ok).2 z
  · intro r hr
    have rod (a b : Fin 88) (q : ℚ) (h : sqDist (z a) (z b)≤(upperRadiusQ:ℝ)^2) :
        Classification.UnifiedKernels.HermitianBudget.Realizes upperRadiusQ z (Classification.UnifiedKernels.HermitianBudget.rodRow a b q 1) := by
      simpa [Classification.UnifiedKernels.HermitianBudget.rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,Classification.UnifiedKernels.HermitianBudget.Realizes,
        Energy.Schur.Exact.HermitianSchur.eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using h
    simp only [system,List.mem_append] at hr
    rcases hr with (hp|hf)|hu
    · obtain ⟨i,_,hr⟩:=List.mem_flatMap.mp hp
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
      rcases hr with rfl|rfl
      · exact rod _ _ _ (before i)
      · exact rod _ _ _ (after i)
    · obtain ⟨i,_,hr⟩:=List.mem_flatMap.mp hf
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hr
      exact rod _ _ _ (faces i j)
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp hu
      exact Classification.UnifiedKernels.HermitianBudget.pin_at_unit _ _ _ _ (pins i)
  · rw [objective,Classification.UnifiedKernels.OriginalTerms.eval_polygon]
    simpa only [List.map_map,Function.comp_apply,Rat.cast_zero,zero_div,zero_mul,mul_zero,add_zero,
      ←List.ofFn_eq_map,List.map_ofFn,List.sum_ofFn,div_eq_mul_inv,one_mul,←Finset.mul_sum,←Finset.sum_mul,mul_comm] using floor

end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenHigh
