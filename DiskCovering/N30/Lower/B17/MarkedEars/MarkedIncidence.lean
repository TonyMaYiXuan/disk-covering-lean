module

public import DiskCovering.N30.Lower.B17.DeepGeometry.DeepEarCeiling
public import DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterCuts
public import DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterStars
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroFluxExit
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroFluxExit
meta import DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterCuts
meta import DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterStars

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedIncidence
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenGraph Unmarked.Model.ZeroCutWords
open scoped BigOperators

def zeroSlots (m:Fin 664):List Rim:=(List.finRange 11).filter (fun j=>Unmarked.ZeroFlux.priced (Unmarked.Eleven.ZeroElevenBase.native m) j true)
/-- Cache each model's zero slots on first use. Reading one model does not
evaluate the other 663 models' price checks. -/
def zeroIndex : Vector (Thunk (List Rim)) 664 :=
  Vector.ofFn fun m => Thunk.mk fun _ => zeroSlots m

theorem zeroIndex_get (m : Fin 664) : (zeroIndex.get m).get = zeroSlots m := by
  change ((Vector.ofFn fun i : Fin 664 => Thunk.mk fun _ => zeroSlots i)[m.val]).get = zeroSlots m
  rw [Vector.getElem_ofFn]
  rfl

/-- If two shells are strictly inside a double cap, the tip has two central
neighbours and its neighbour has three. These shells share a true original edge. -/
def privatePair (m:Fin 664) (s:Rim):Bool:=
  let B:=base (Unmarked.Eleven.ZeroElevenBase.native m)
  let i:Vertex:=.inl (s+1);let j:Vertex:=.inl (s+2)
  B.adj i j && decide ((B.inner i=2 ∧ B.inner j=3) ∨ (B.inner i=3 ∧ B.inner j=2))

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
private theorem all_pairs:∀m:Fin 664,(chords (Unmarked.ZeroTaxAtlas.eleven m)).all
    (fun (s,q)=>!q || privatePair m s)=true:=by native_decide

theorem two_private (m:Fin 664) (w:Whole.Eleven.ElevenWord.Code) (degs:Whole.Eleven.ElevenWord.DegreeRules (Unmarked.Eleven.ZeroElevenBase.native m) w)
    (s:Rim) (chord:(s,true)∈chords (Unmarked.ZeroTaxAtlas.eleven m)):2≤Whole.Eleven.ElevenWord.widthAt w (s+1)+Whole.Eleven.ElevenWord.widthAt w (s+2):=by
  have real:=List.all_eq_true.mp (all_pairs m) (s,true) chord
  change privatePair m s=true at real
  obtain ⟨ij,types⟩:=Bool.and_eq_true_iff.mp real
  let i:Vertex:=.inl (s+1);let j:Vertex:=.inl (s+2)
  let B:=base (Unmarked.Eleven.ZeroElevenBase.native m)
  have a:4≤B.inner i+Whole.Eleven.ElevenWord.widthAt w (s+1)+1:=degs.lower i
  have b:4≤B.inner j+Whole.Eleven.ElevenWord.widthAt w (s+2)+1:=degs.lower j
  have different:=degs.isolated i j
  by_contra! small
  have ties:B.inner i+Whole.Eleven.ElevenWord.widthAt w (s+1)+1=4 ∧ B.inner j+Whole.Eleven.ElevenWord.widthAt w (s+2)+1=4:=by
    rcases (of_decide_eq_true types) with ⟨x,y⟩|⟨x,y⟩ <;> change B.inner i=_ at x <;>
      change B.inner j=_ at y <;> constructor <;> omega
  exact different ties.1 ties.2 ij

def feasible (m:Fin 664) (v:Whole.Eleven.ElevenWord.Code):Bool:=
  let w:=Unmarked.Eleven.ZeroElevenBase.word v; let M:=Unmarked.Eleven.ZeroElevenBase.native m
  let zeros := (zeroIndex.get m).get
  decide (Unmarked.Eleven.ZeroElevenBase.admissible m w) &&
  (List.finRange 13).all (fun i=>decide (Whole.Eleven.ElevenWord.degree M v (Unmarked.ZeroTaxOriginal.decode i)≤10)) &&
  (List.finRange 2).all (fun i=>decide (Whole.Eleven.ElevenWord.degree M v (.inr i)≤8)) &&
  !zeros.any (fun i=>decide (Whole.Eleven.ElevenWord.advance v i=0)) &&
  (chords (Unmarked.ZeroTaxAtlas.eleven m)).all (fun (s,q)=>!q || decide (2≤Whole.Eleven.ElevenWord.widthAt v (s+1)+Whole.Eleven.ElevenWord.widthAt v (s+2)))

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root)) (hk:P.size=11)
variable (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D"=>M.diagram

theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1)
    (shape:Classification.OriginalShape.Shape M P) (low:∃x∈Q D,(neighbors M.diagram.center x).card≤5) (lim:p.model.val<664) (placed:Placed (g M P hk two) p)
    (w:Whole.Eleven.ElevenWord.Code) (H:Whole.Eleven.ElevenWord.Synchronized M P hk p whole w):feasible ⟨p.model.val,lim⟩ w=true:=by
  let m:Fin 664:=⟨p.model.val,lim⟩
  have id:Unmarked.Eleven.ZeroElevenBase.native m=p.model:=Fin.ext rfl
  have rules:=Whole.Eleven.ElevenWord.degree_rules M P hk two p whole hm hb placed w H
  have d:=Whole.Eleven.ElevenWord.physical_degree M P hk two p whole hm hb placed w H
  have names:Finset.univ.image (label M P hk two)=Q D:=all_sites M P hk two hm hb
  obtain ⟨x,mem,l⟩:=low
  obtain ⟨j,_,eq⟩:=Finset.mem_image.mp (names.symm ▸ mem)
  let k:=p.vertices.symm j
  have nameEq:name M P hk two p k=x:=by
    change label M P hk two (p.vertices (p.vertices.symm j))=x
    rw [p.vertices.apply_symm_apply,eq]
  have atLow:Whole.Eleven.ElevenWord.degree p.model w k≤5:=by rw [d,nameEq];exact l
  have possible:Unmarked.Eleven.ZeroElevenBase.admissible m (Unmarked.Eleven.ZeroElevenBase.word w):=by
    change (∀v,4≤Whole.Eleven.ElevenWord.degree (Unmarked.Eleven.ZeroElevenBase.native m) w v) ∧ _;rw [id]
    exact ⟨rules.lower,⟨k,atLow⟩,rules.isolated⟩
  simp only [feasible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟨⟨possible,?_⟩,?_⟩,?_⟩,?_⟩
  · intro i _
    exact id.symm ▸ Curvature.CurvatureExit.degrees M P hk two p whole hm hb one w H lim placed i
  · intro j _
    rw [id,d]
    exact DeepGeometry.DeepEarCeiling.eight M P hm hb whole shape (Or.inr hk) one (Whole.Eleven.ElevenGraph.low_mem M two (p.deepEquiv j))
  · cases E:(zeroIndex.get m).get.any (fun i=>decide (Whole.Eleven.ElevenWord.advance w i=0)) with
    | false=>rfl
    | true=>
      obtain ⟨i,mem,z⟩:=List.any_eq_true.mp E
      rw [zeroIndex_get] at mem
      simp only [zeroSlots,List.mem_filter] at mem
      have n:=Unmarked.ZeroFlux.no_zero M P hk two hm hb whole p placed w H true one i (of_decide_eq_true z)
      rw [←id] at n
      exact False.elim (Bool.noConfusion (mem.2.symm.trans n))
  · rintro ⟨s,b⟩ mem
    cases b
    · rfl
    · exact decide_eq_true (two_private m w (id.symm ▸ rules) s mem)

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedIncidence
