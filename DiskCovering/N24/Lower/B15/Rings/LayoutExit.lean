module

public import DiskCovering.N24.Lower.B15.Rings.LayoutLookup
public import DiskCovering.N24.Lower.B15.Rings.Shadows.Catalog

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Layout
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length sqNorm)
open DiskCovering.N24.Lower.B15.Rings.Footprints DiskCovering.N24.Lower.B15.Rings.OriginalMesh DiskCovering.N24.Lower.B15.Rings.ActualClock LayoutData.Layout.Data

def Scheduled (r : LayoutRow) : Prop :=
  guardCount r.profile=6 ∨
  (r.core.val∈([16,17,18,19,20,23,25]:List ℕ) ∧ (guardCount r.profile=7 ∨ guardCount r.profile=8)) ∨
  (r.core.val∈([26,31,32,33,35]:List ℕ) ∧ guardCount r.profile=8) ∨
  ∃ (a : Fin 16) (i : ℕ),Circle.CoreCatalogue.pattern r.core a=Circle.CoreCatalogue.pattern r.core 0 ∧
    stride[i]?=some (r.core.val*390625+strideWord a r.profile)

private theorem early_sound (r : LayoutRow) (check : early stride r=true) : Scheduled r := by
  unfold early at check
  split at check
  · exact Or.inl (of_decide_eq_true check)
  split at check
  · exact Or.inr (Or.inl (of_decide_eq_true check))
  split at check
  · exact Or.inr (Or.inr (Or.inl (of_decide_eq_true check)))
  · obtain ⟨p,q⟩:=Bool.and_eq_true_iff.mp check
    exact Or.inr (Or.inr (Or.inr ⟨_,_,of_decide_eq_true p,of_decide_eq_true q⟩))

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15}

def ActualPhase : Prop := ∃ j : Fin 2463,
  (((DiskCovering.N24.Lower.B15.Rings.Targets.index j).kind=2 ∧ (DiskCovering.N24.Lower.B15.Rings.Targets.index j).index<36) ∨
    ((DiskCovering.N24.Lower.B15.Rings.Targets.index j).kind=3 ∧ (DiskCovering.N24.Lower.B15.Rings.Targets.index j).index<54)) ∧
  ∃ Q : Placed D hb (DiskCovering.N24.Lower.B15.Rings.Targets.index j).faces,sqNorm (D.center (Q.site 23))≤D.rho^2

theorem source_exit (r : LayoutRow) (valid : check outlets stride r=true)
    (W : Fans) (P : Placed D hb (codes r.core W))
    (hR : R≤comparisonRadius) (below : D.rho<radius) (deep : sqNorm (D.center (P.site 23))≤D.rho^2)
    (source : Source P W)
    (earRead : (∑ j : Fin 8,earDigit r.profile j.val)≤1 →
      ∃ ear∈placements r.profile,W=strip r.profile ear) :
    Scheduled r ∨ ActualPhase (D:=D) (hb:=hb) := by
  by_cases earlyGate : 0<r.head
  · left
    apply early_sound
    simpa only [check,ite_eq_left earlyGate] using valid
  simp only [check,ite_eq_right earlyGate] at valid
  obtain ⟨size,each⟩:=Bool.and_eq_true_iff.mp valid
  obtain ⟨leOne,_,counts⟩:=of_decide_eq_true size
  obtain ⟨ear,em,Wmatch⟩:=earRead leOne
  obtain ⟨j,bound,atEar⟩:=List.mem_iff_getElem.mp em
  have idBound : j<r.declarations.length := counts ▸ bound
  let k:=r.declarations[j]
  have inPair : (ear,k)∈(placements r.profile).zip r.declarations := by
    apply List.mem_iff_getElem.mpr
    refine ⟨j,by simpa using lt_min bound idBound,?_⟩
    simp [atEar,k,List.getElem_zip]
  have recognized:=List.all_eq_true.mp each (ear,k) inPair
  cases found:outlets[k]? with
  | none => simp [found] at recognized
  | some x =>
    change (outlets[k]?).any (outletOK (codes r.core (strip r.profile ear)) (strip r.profile ear))=true at recognized
    simp only [found,Option.any_some,←Wmatch,outletOK] at recognized
    split at recognized
    · exact False.elim (impossible P hR W source x.a x.b recognized)
    · split at recognized
      · rename_i small
        let i : Fin 2463:=⟨_,small⟩
        obtain ⟨Q,hQ⟩:=transported P x.move recognized
        have real : sqNorm (D.center (Q.site 23))≤D.rho^2 := by
          rw [hQ]
          simpa only [Function.comp_apply,origin_fixed] using deep
        exact Or.inr ⟨i,DiskCovering.N24.Lower.B15.Rings.Targets.residual i Q (D.rho_lt.le.trans hR) below real,Q,real⟩
      · contradiction

theorem real_separate (C : DiskCovering.N24.Lower.B14.CentralGeometry D) (H : ActualLayer D C)
    (L : Circle.CoreLabels.Labels D C) (g : DiskCovering.N24.Lower.B15.Circle.Core) (a : DiskCovering.N24.Lower.B15.Circle.Action)
    (P : Placed D hb (codes g (DiskCovering.N24.Lower.B15.Rings.ActualClock.row D C H a)))
    (eq : P.site=site D C H hb a L) : separate g (DiskCovering.N24.Lower.B15.Rings.ActualClock.row D C H a) P := by
  intro s j same
  have own:=P.owner j
  rw [←same] at own
  rw [eq,show shell s=sh (Fin.castAdd 1 s) from rfl,inner_site] at own
  have interior : L.site (Circle.CoreCatalogue.act a (Fin.castAdd 1 s)) ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center :=
    DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock_subset C.root (Circle.CoreIncidence.site_mem D C L _)
  exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp interior) (by rw [own];exact D.boundary.owner_boundary _)

end
end DiskCovering.N24.Lower.B15.Rings.Layout
