module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
public import DiskCovering.N30.Lower.B18.Caps.Quad.Exit
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCuts
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling B18.Planar.B18Actual Fin.NatCast

def width (c : Chord) : Rim := ↑(2+c.val/10)
def first (c : Chord) : Rim := ↑(c.val%10)
def skipped (c : Chord) (j : Rim) : Prop :=
  0<(j-first c).val ∧ (j-first c).val<(width c).val

instance (c : Chord) (j : Rim) : Decidable (skipped c j) := by unfold skipped; infer_instance

def restricted (c : Chord) (j : Rim) (t : Vertex) : Bool :=
  decide (skipped c j) && match t with
    | .inr _ =>true
    | .inl b =>decide (b≠first c ∧ b≠first c+width c ∧ ¬skipped c b)

private theorem rules : ∀c : Chord, (width c=2 ∨ width c=3) ∧
    ends c=(first c,first c+width c) ∧ B18.K10.B18Actual.TenCuts.ProperChord (width c) ∧
    ¬(width c= -2 ∨ width c= -3) := by decide +kernel

noncomputable section
open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (deepSites M.diagram.center).card=3)
variable (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "G" => raw M P hk three
local notation "S" => shell M P hk

include hm hb whole in
/-- On the short side of every actual shell chord, the one or two private shell
sites have no deep neighbor and cannot meet a shell site beyond the two ends. -/
theorem separates {c : Chord} (hc : c∈((raw M P hk three).chords)) (j : Rim) (t : Vertex)
    (forbidden : restricted c j t=true) : ((raw M P hk three).adj) (.inl j) t=false := by
  let p:=first c
  let k:=width c
  have endsEq:=(rules c).2.1
  have bond : VoronoiAdjacent M.diagram.center (S p) (S (p+k)):=by
    have h:=(Finset.mem_filter.mp hc).2
    change VoronoiAdjacent M.diagram.center (S (ends c).1) (S (ends c).2) at h
    simpa only [endsEq] using h
  have link : VoronoiAdjacent M.diagram.center (B18.K10.B18Actual.TenCuts.vertex M P hk p 0) (B18.K10.B18Actual.TenCuts.vertex M P hk p k):=by
    simpa only [B18.K10.B18Actual.TenCuts.vertex,add_zero] using bond
  have mix:=Classification.ShortCaps.mixed_span_seventeen D hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨W,base,short,none⟩:=B18.K10.B18Actual.TenCuts.actual_chord M P hk p (Or.inl rfl) hm (Or.inl hb)
    mix whole k (rules c).2.2.1 link
  have cut:=(short.resolve_right fun bad=>(rules c).2.2.2 bad.1).2
  have position (b : Rim) : B18.K10.B18Actual.TenCuts.vertex M P hk p (b-p)=S b:=by
    have pos:p+(b-p)=b:=by abel
    simp only [B18.K10.B18Actual.TenCuts.vertex,pos]
  have whereAt (b : Rim) : S b∈Classification.ThreeEdge.insideSites D W.C ↔ skipped c b:=by
    have h:=Finset.ext_iff.mp cut (b-p)
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and,position,B18.K10.B18Actual.TenCuts.middle,skipped,p,k] using h
  have left:=(Bool.and_eq_true_iff.mp forbidden).1
  have inner:=(whereAt j).mpr (of_decide_eq_true left)
  apply Bool.eq_false_iff.mpr
  intro e
  have real:=(physical_edges M P hk three hm hb whole (.inl j) t).mp e
  cases t with
  | inr d =>
    have i:B18.K10.B18Actual.TenCuts.vertex M P hk p (j-p)∈Classification.ThreeEdge.insideSites D W.C:=(position j).symm ▸ inner
    exact none (j-p) i (deep M three d) (low_mem M three d) ((position j).symm ▸ real)
  | inl b =>
    obtain ⟨b0,bk,out⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp forbidden).2
    have inject : Function.Injective S:=fun _ _ h=>Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val (P.vertex.injective h))
    have away : S b∉W.base.val:=by
      rw [base]
      change S b∉({B18.K10.B18Actual.TenCuts.vertex M P hk p 0,B18.K10.B18Actual.TenCuts.vertex M P hk p k}:Finset _)
      simp only [B18.K10.B18Actual.TenCuts.vertex,add_zero,Finset.mem_insert,Finset.mem_singleton,inject.eq_iff]
      exact not_or.mpr ⟨b0,bk⟩
    exact out ((whereAt b).mp (B18.K10.B18Actual.TenCuts.neighbor_inside W inner (owned M P hk three (.inl b)) away real))

include hm hb whole in
theorem forbids_four (a b c e : Vertex) (ab : ((raw M P hk three).adj) a b=true) (ac : ((raw M P hk three).adj) a c=true)
    (ae : ((raw M P hk three).adj) a e=true) (bc : ((raw M P hk three).adj) b c=true) (be : ((raw M P hk three).adj) b e=true) : ((raw M P hk three).adj) c e=false := by
  have real:=physical_edges M P hk three hm hb whole
  apply Bool.eq_false_iff.mpr
  exact fun ce=>DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoFourClique.not_four_adjacent M.diagram.normalizedCover M.diagram.prepared.private_points
    ((real _ _).mp ab) ((real _ _).mp ac) ((real _ _).mp ae) ((real _ _).mp bc)
    ((real _ _).mp be) ((real _ _).mp ce)

end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCuts
