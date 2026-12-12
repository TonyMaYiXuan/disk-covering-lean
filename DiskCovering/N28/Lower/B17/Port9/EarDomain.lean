module

public import DiskCovering.N28.Lower.B17.RimEar
public import DiskCovering.N28.Lower.B17.Port9
meta import DiskCovering.N28.Lower.B17.RimEar
meta import DiskCovering.N28.Lower.B17.Port9

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Port9.EarDomain
open Root (upperRadius)

open Classification.ActualCentral Classification.AnnularReading Classification.AnnularCensus
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization

def shape {ks : List Nat} (B : Block ks) := B.rows.all (DiskCovering.N28.Lower.B17.RimEar.rowCheck 9)
def index := lookupIndex id keyGroups.flatten
def unpriced (w : Nat) (i : Fin 9) := !(present (keys:=keyGroups.flatten) id index (DiskCovering.N28.Lower.B17.RimEar.key w i))

private theorem shape000 : shape DiskCovering.N28.Lower.B17.Port9.Block000.certified=true := by native_decide
private theorem shape001 : shape DiskCovering.N28.Lower.B17.Port9.Block001.certified=true := by native_decide
private theorem shape002 : shape DiskCovering.N28.Lower.B17.Port9.Block002.certified=true := by native_decide
private theorem shape003 : shape DiskCovering.N28.Lower.B17.Port9.Block003.certified=true := by native_decide
private theorem shape004 : shape DiskCovering.N28.Lower.B17.Port9.Block004.certified=true := by native_decide
private theorem shape005 : shape DiskCovering.N28.Lower.B17.Port9.Block005.certified=true := by native_decide
private theorem shape006 : shape DiskCovering.N28.Lower.B17.Port9.Block006.certified=true := by native_decide
private theorem shape007 : shape DiskCovering.N28.Lower.B17.Port9.Block007.certified=true := by native_decide
private theorem shape008 : shape DiskCovering.N28.Lower.B17.Port9.Block008.certified=true := by native_decide
private theorem shape009 : shape DiskCovering.N28.Lower.B17.Port9.Block009.certified=true := by native_decide
private theorem shape010 : shape DiskCovering.N28.Lower.B17.Port9.Block010.certified=true := by native_decide
private theorem shape011 : shape DiskCovering.N28.Lower.B17.Port9.Block011.certified=true := by native_decide
private theorem shape012 : shape DiskCovering.N28.Lower.B17.Port9.Block012.certified=true := by native_decide
private theorem shape013 : shape DiskCovering.N28.Lower.B17.Port9.Block013.certified=true := by native_decide
private theorem shape014 : shape DiskCovering.N28.Lower.B17.Port9.Block014.certified=true := by native_decide
private theorem shape015 : shape DiskCovering.N28.Lower.B17.Port9.Block015.certified=true := by native_decide
private theorem shape016 : shape DiskCovering.N28.Lower.B17.Port9.Block016.certified=true := by native_decide
private theorem shape017 : shape DiskCovering.N28.Lower.B17.Port9.Block017.certified=true := by native_decide
private theorem shape018 : shape DiskCovering.N28.Lower.B17.Port9.Block018.certified=true := by native_decide

private theorem shapes : blocks.Forall (fun p => shape p.2=true) := by
  simp only [blocks,List.forall_cons]
  exact ⟨shape000, shape001, shape002, shape003, shape004, shape005, shape006, shape007, shape008, shape009, shape010, shape011, shape012, shape013, shape014, shape015, shape016, shape017, shape018, True.intro⟩

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

/-- In the same oriented reading as the 95 residual words, every original
three-consecutive-shell face lies at an unpriced location. -/
theorem physical (hb : C.count=17) (hk : A.rim.size=9) (hQ : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (span : ∀ i,A.advance i≤3) : ∃ (rev : Bool) (S : Reading 9 A.rim.size rev),
    appendDigits "" (word A S)∈K9.Shell.NineShell.Census.residual ∧
    ∀ t,DiskCovering.N28.Lower.B17.RimEar.HasEar A S t → unpriced (appendDigits "" (word A S)) t=true := by
  obtain ⟨rev,S,hm⟩ := K9.Shell.NineShell.Census.remaining A hb hk hQ ho hn hu span
  refine ⟨rev,S,hm,fun t ht => ?_⟩
  unfold unpriced
  cases hit : present (keys:=keyGroups.flatten) id index (DiskCovering.N28.Lower.B17.RimEar.key (appendDigits "" (word A S)) t) with
  | false => rfl
  | true =>
    obtain ⟨B,hB,r,hr,he,_⟩ := at_key _ (present_mem id index hit)
    exact False.elim (DiskCovering.N28.Lower.B17.RimEar.excluded A S (by decide) hb hQ ho hn hu.le span t ht B.2 r hr
      (List.all_eq_true.mp (List.forall_iff_forall_mem.mp shapes B hB) r hr) he)

end
end DiskCovering.N28.Lower.B17.Port9.EarDomain
