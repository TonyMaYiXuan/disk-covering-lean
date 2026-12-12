module

public import DiskCovering.N30.Lower.B17.PreparedCases.B17Profile.Six
public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.TipExit
public import DiskCovering.N30.Lower.Classification.ThreeFan.Prices.Exit
public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Ledger

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B17Profile.Classification.SeventeenProfile
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (NineGraph NineTriangle TenShellGeometry TenShellPorts annulus chordCapacity flux layer nine_graph nine_triangle normalizedChord physical sector ten_ports ten_shell_geometry two_iff_rim)
open DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile (NineDeepTriangle nine_deep_triangle)
open DiskCovering.N30.Lower.Classification.B17Profile.Marked.SeventeenProfile (NineSixOnly nine_six_only)
open DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile (NineEarFree nine_ear_free)
open DiskCovering.N30.Lower.Classification (StrictModel)
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped Classical BigOperators
noncomputable section

def Shapes {ρ : ℝ} (M : StrictModel ρ) : Prop :=
    originalBlock M.root=interiorSites M.diagram.center ∧ (originalBlock M.root).card=12 ∧
    ∃ P : Data M.diagram.center (originalBlock M.root),
      ((P.size=9 ∧ (deepSites M.diagram.center).card=3) ∨
       (P.size=10 ∧ (deepSites M.diagram.center).card=2)) ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card+P.size=22 ∧
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges M.diagram.center (originalBlock M.root)).card+P.size=33 ∧
      (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1 ∧
      ∀ z∈deepSites M.diagram.center,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center z).card≤8

theorem nine_impossible {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17)
    (P : Data M.diagram.center (originalBlock M.root)) (h : P.size=9) : False := by
  obtain ⟨K⟩:=DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile.canonical M P h hm hb
  obtain ⟨S⟩:=Six.metric K hm hb
  exact DiskCovering.N30.Lower.Classification.ThreeFan.Prices.excluded S

theorem no_competitor {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17) : False := by
  obtain ⟨_,_,P,h,_⟩:=physical M hm hb
  rcases h with ⟨nine,_⟩|⟨ten,_⟩
  · exact nine_impossible M hm hb P nine
  · exact DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.impossible M P hm hb ten

structure OriginalData {ρ : ℝ} (M : StrictModel ρ) : Prop where
  shapes : Shapes M
  ten_only : ∀ P : Data M.diagram.center (originalBlock M.root),P.size=10
  original_degrees : DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile.Alternatives M
  two_deep : TenShellGeometry M
  receipt_cap : ∀ (P : Data M.diagram.center (originalBlock M.root)),P.size=10 → ∀ i,(DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.receipts M P i).card≤3
  three_six : NineTriangle M
  ten_ports : TenShellPorts M
  large_tip : ∀ P : Data M.diagram.center (originalBlock M.root),P.size=10 →
    ∃ j∈DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P,3≤(DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.receipts M P j).card
  tip_data : ∀ (P : Data M.diagram.center (originalBlock M.root)),P.size=10 → DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.TwoTips M P
  nine_shell_faces : NineEarFree M
  three_degrees : NineGraph M
  three_deep : NineDeepTriangle M
  nine_six : NineSixOnly M
  nine_fans : ∀ (P : Data M.diagram.center (originalBlock M.root)) (h : P.size=9),Nonempty (DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile.Regular M P h)
  nine_metric : ∀ (P : Data M.diagram.center (originalBlock M.root)),P.size=9 → Nonempty DiskCovering.N30.Lower.Classification.ThreeFan.Metric
  angle_sum : ∀ _P : Data M.diagram.center (originalBlock M.root),
    let Q:=originalBlock M.root
    (∑ f∈layer M.diagram Q 1,sector M.diagram Q f)-
      (∑ f∈layer M.diagram Q 2,sector M.diagram (Finset.univ\Q) f)=2*Real.pi
  annulus_price : ∀ (P : Data M.diagram.center (originalBlock M.root)) {U : ℝ}, 0<U → M.diagram.rho≤U →
    let Q:=originalBlock M.root
    let D:=M.diagram
    (∑ f∈layer D Q 1,B16.StarFaceGeometry.area f U)+(∑ f∈layer D Q 2,B16.StarFaceGeometry.area f U) ≤
      (∑ f∈layer D Q 1,chordCapacity (1/2) (normalizedChord D U Q f))+(P.size:ℝ)*(8224/10000)-Real.pi
  ring_price : (DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile.slope:ℝ)*(2*Real.pi)-(M.diagram.B:ℝ)*(DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile.offset:ℝ) ≤
    DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux M.diagram/(2*upperRadius^2)-(∑ i,chordCapacity (1/2) (DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile.chord M.diagram i))
  rim_faces : ∀ (P : Data M.diagram.center (originalBlock M.root)) (f : M.diagram.Face),
    (f.val∩originalBlock M.root).card=2 ↔ ∃ i : Fin P.size,f=P.outsideFace i

theorem installed {ρ : ℝ} (M : StrictModel ρ) (hm : M.diagram.m=29) (hb : M.diagram.B=17) :
    OriginalData M := by
  have H:=physical M hm hb
  have ten (P : Data M.diagram.center (originalBlock M.root)) : P.size=10:=by
    obtain ⟨T,h,_⟩:=H.2.2
    have eq:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
    rcases h with ⟨t,_⟩|⟨t,_⟩
    · exact (nine_impossible M hm hb P (eq ▸ t)).elim
    · exact eq ▸ t
  exact ⟨H,ten,DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile.classified M hm hb,ten_shell_geometry M hm hb,(fun P s i=>DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.receipts_le_three M P hm hb s i),nine_triangle M hm hb,DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.ten_ports M hm hb,(fun P s=>DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.large_tip M P hm hb s),(fun P s=>DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.two_tips M P hm hb s),nine_ear_free M hm hb,nine_graph M hm hb,nine_deep_triangle M hm hb,nine_six_only M hm hb,(fun P h=>DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile.canonical M P h hm hb),(fun P h=>(DiskCovering.N30.Lower.Classification.B17Profile.Six.SeventeenProfile.canonical M P h hm hb).elim (fun K=>Six.metric K hm hb)),fun P => flux M P H.1,fun P _ hU hrU => annulus M hU hrU P H.1,DiskCovering.N30.Lower.Classification.B17Profile.Switch.SeventeenProfile.boundary_price M.diagram (M.diagram.rho_lt.trans radius_lt_upperRadius),fun P f => two_iff_rim M P H.1 f⟩

end
end DiskCovering.N30.Lower.B17.PreparedCases.B17Profile.Classification.SeventeenProfile
