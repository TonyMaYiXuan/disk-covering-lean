module

public import DiskCovering.N28.Lower.B17.RimEar
public import DiskCovering.N28.Lower.B17.Port10
meta import DiskCovering.N28.Lower.B17.RimEar
meta import DiskCovering.N28.Lower.B17.Port10

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Port10.EarDomain
open Root (upperRadius)

open Classification.ActualCentral Classification.AnnularReading Classification.AnnularCensus
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.BandWords Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization

def shape {ks : List Nat} (B : Block ks) := B.rows.all (DiskCovering.N28.Lower.B17.RimEar.rowCheck 10)
def index := lookupIndex id keyGroups.flatten
def unpriced (w : Nat) (i : Fin 10) := !(present (keys:=keyGroups.flatten) id index (DiskCovering.N28.Lower.B17.RimEar.key w i))

private theorem shape000 : shape DiskCovering.N28.Lower.B17.Port10.Block000.certified=true := by native_decide
private theorem shape001 : shape DiskCovering.N28.Lower.B17.Port10.Block001.certified=true := by native_decide
private theorem shape002 : shape DiskCovering.N28.Lower.B17.Port10.Block002.certified=true := by native_decide
private theorem shape003 : shape DiskCovering.N28.Lower.B17.Port10.Block003.certified=true := by native_decide
private theorem shape004 : shape DiskCovering.N28.Lower.B17.Port10.Block004.certified=true := by native_decide
private theorem shape005 : shape DiskCovering.N28.Lower.B17.Port10.Block005.certified=true := by native_decide
private theorem shape006 : shape DiskCovering.N28.Lower.B17.Port10.Block006.certified=true := by native_decide
private theorem shape007 : shape DiskCovering.N28.Lower.B17.Port10.Block007.certified=true := by native_decide
private theorem shape008 : shape DiskCovering.N28.Lower.B17.Port10.Block008.certified=true := by native_decide
private theorem shape009 : shape DiskCovering.N28.Lower.B17.Port10.Block009.certified=true := by native_decide
private theorem shape010 : shape DiskCovering.N28.Lower.B17.Port10.Block010.certified=true := by native_decide
private theorem shape011 : shape DiskCovering.N28.Lower.B17.Port10.Block011.certified=true := by native_decide
private theorem shape012 : shape DiskCovering.N28.Lower.B17.Port10.Block012.certified=true := by native_decide
private theorem shape013 : shape DiskCovering.N28.Lower.B17.Port10.Block013.certified=true := by native_decide
private theorem shape014 : shape DiskCovering.N28.Lower.B17.Port10.Block014.certified=true := by native_decide
private theorem shape015 : shape DiskCovering.N28.Lower.B17.Port10.Block015.certified=true := by native_decide
private theorem shape016 : shape DiskCovering.N28.Lower.B17.Port10.Block016.certified=true := by native_decide
private theorem shape017 : shape DiskCovering.N28.Lower.B17.Port10.Block017.certified=true := by native_decide
private theorem shape018 : shape DiskCovering.N28.Lower.B17.Port10.Block018.certified=true := by native_decide
private theorem shape019 : shape DiskCovering.N28.Lower.B17.Port10.Block019.certified=true := by native_decide
private theorem shape020 : shape DiskCovering.N28.Lower.B17.Port10.Block020.certified=true := by native_decide
private theorem shape021 : shape DiskCovering.N28.Lower.B17.Port10.Block021.certified=true := by native_decide
private theorem shape022 : shape DiskCovering.N28.Lower.B17.Port10.Block022.certified=true := by native_decide
private theorem shape023 : shape DiskCovering.N28.Lower.B17.Port10.Block023.certified=true := by native_decide
private theorem shape024 : shape DiskCovering.N28.Lower.B17.Port10.Block024.certified=true := by native_decide
private theorem shape025 : shape DiskCovering.N28.Lower.B17.Port10.Block025.certified=true := by native_decide
private theorem shape026 : shape DiskCovering.N28.Lower.B17.Port10.Block026.certified=true := by native_decide
private theorem shape027 : shape DiskCovering.N28.Lower.B17.Port10.Block027.certified=true := by native_decide
private theorem shape028 : shape DiskCovering.N28.Lower.B17.Port10.Block028.certified=true := by native_decide
private theorem shape029 : shape DiskCovering.N28.Lower.B17.Port10.Block029.certified=true := by native_decide
private theorem shape030 : shape DiskCovering.N28.Lower.B17.Port10.Block030.certified=true := by native_decide
private theorem shape031 : shape DiskCovering.N28.Lower.B17.Port10.Block031.certified=true := by native_decide
private theorem shape032 : shape DiskCovering.N28.Lower.B17.Port10.Block032.certified=true := by native_decide
private theorem shape033 : shape DiskCovering.N28.Lower.B17.Port10.Block033.certified=true := by native_decide
private theorem shape034 : shape DiskCovering.N28.Lower.B17.Port10.Block034.certified=true := by native_decide
private theorem shape035 : shape DiskCovering.N28.Lower.B17.Port10.Block035.certified=true := by native_decide
private theorem shape036 : shape DiskCovering.N28.Lower.B17.Port10.Block036.certified=true := by native_decide
private theorem shape037 : shape DiskCovering.N28.Lower.B17.Port10.Block037.certified=true := by native_decide
private theorem shape038 : shape DiskCovering.N28.Lower.B17.Port10.Block038.certified=true := by native_decide
private theorem shape039 : shape DiskCovering.N28.Lower.B17.Port10.Block039.certified=true := by native_decide
private theorem shape040 : shape DiskCovering.N28.Lower.B17.Port10.Block040.certified=true := by native_decide
private theorem shape041 : shape DiskCovering.N28.Lower.B17.Port10.Block041.certified=true := by native_decide
private theorem shape042 : shape DiskCovering.N28.Lower.B17.Port10.Block042.certified=true := by native_decide
private theorem shape043 : shape DiskCovering.N28.Lower.B17.Port10.Block043.certified=true := by native_decide
private theorem shape044 : shape DiskCovering.N28.Lower.B17.Port10.Block044.certified=true := by native_decide
private theorem shape045 : shape DiskCovering.N28.Lower.B17.Port10.Block045.certified=true := by native_decide
private theorem shape046 : shape DiskCovering.N28.Lower.B17.Port10.Block046.certified=true := by native_decide
private theorem shape047 : shape DiskCovering.N28.Lower.B17.Port10.Block047.certified=true := by native_decide
private theorem shape048 : shape DiskCovering.N28.Lower.B17.Port10.Block048.certified=true := by native_decide
private theorem shape049 : shape DiskCovering.N28.Lower.B17.Port10.Block049.certified=true := by native_decide
private theorem shape050 : shape DiskCovering.N28.Lower.B17.Port10.Block050.certified=true := by native_decide
private theorem shape051 : shape DiskCovering.N28.Lower.B17.Port10.Block051.certified=true := by native_decide
private theorem shape052 : shape DiskCovering.N28.Lower.B17.Port10.Block052.certified=true := by native_decide
private theorem shape053 : shape DiskCovering.N28.Lower.B17.Port10.Block053.certified=true := by native_decide
private theorem shape054 : shape DiskCovering.N28.Lower.B17.Port10.Block054.certified=true := by native_decide

private theorem shapes : blocks.Forall (fun p => shape p.2=true) := by
  simp only [blocks,List.forall_cons]
  exact ⟨shape000, shape001, shape002, shape003, shape004, shape005, shape006, shape007, shape008, shape009, shape010, shape011, shape012, shape013, shape014, shape015, shape016, shape017, shape018, shape019, shape020, shape021, shape022, shape023, shape024, shape025, shape026, shape027, shape028, shape029, shape030, shape031, shape032, shape033, shape034, shape035, shape036, shape037, shape038, shape039, shape040, shape041, shape042, shape043, shape044, shape045, shape046, shape047, shape048, shape049, shape050, shape051, shape052, shape053, shape054, True.intro⟩

noncomputable section
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

/-- In the same oriented reading as the 711 residual words, every original
three-consecutive-shell face lies at an unpriced location. -/
theorem physical (hb : C.count=17) (hk : A.rim.size=10) (hQ : originalBlock A.root=interiorSites d)
    (ho : IsEmpty (OwnerFace d)) (hn : NormalizedCover d upperRadius) (hu : σ<upperRadius)
    (span : ∀ i,A.advance i≤3) : ∃ (rev : Bool) (S : Reading 10 A.rim.size rev),
    appendDigits "" (word A S)∈K10.Shell.TenShell.Census.residual ∧
    ∀ t,DiskCovering.N28.Lower.B17.RimEar.HasEar A S t → unpriced (appendDigits "" (word A S)) t=true := by
  obtain ⟨rev,S,hm⟩ := K10.Shell.TenShell.Census.remaining A hb hk hQ ho hn hu span
  refine ⟨rev,S,hm,fun t ht => ?_⟩
  unfold unpriced
  cases hit : present (keys:=keyGroups.flatten) id index (DiskCovering.N28.Lower.B17.RimEar.key (appendDigits "" (word A S)) t) with
  | false => rfl
  | true =>
    obtain ⟨B,hB,r,hr,he,_⟩ := at_key _ (present_mem id index hit)
    exact False.elim (DiskCovering.N28.Lower.B17.RimEar.excluded A S (by decide) hb hQ ho hn hu.le span t ht B.2 r hr
      (List.all_eq_true.mp (List.forall_iff_forall_mem.mp shapes B hB) r hr) he)

end
end DiskCovering.N28.Lower.B17.Port10.EarDomain
