module

public import DiskCovering.N24.Lower.B16.Curvatures
public import DiskCovering.N24.Lower.B16.PhaseGrids.Catalog
public import DiskCovering.N24.Lower.B16.PhaseTransfer
meta import DiskCovering.N24.Lower.B16.Curvatures
meta import DiskCovering.N24.Lower.B16.PhaseGrids.Catalog
meta import DiskCovering.N24.Lower.B16.PhaseTransfer

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PhaseFrameBindings
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B16.PhaseNetwork DiskCovering.N24.Lower.B16.PhaseAffine DiskCovering.N24.Lower.B16.PhaseCurvature DiskCovering.N24.Lower.B16.PhaseTransfer Exact.Certificate.CompactStream

def net : Fin 5 → Net := ![PhaseNets.Block000.net,PhaseNets.Block001.net,PhaseNets.Block002.net,
  PhaseNets.Block003.net,PhaseNets.Block004.net]
def modes : Fin 5 → Modes := ![Curvatures.Block000.modes,Curvatures.Block001.modes,Curvatures.Block002.modes,
  Curvatures.Block003.modes,Curvatures.Block004.modes]
def grid : Fin 5 → DiskCovering.N24.Lower.B16.PhaseGrid.Grid := ![PhaseGrids.Block000.grid,PhaseGrids.Block001.grid,
  PhaseGrids.Block002.grid,PhaseGrids.Block003.grid,PhaseGrids.Block004.grid]

theorem net_ok (i : Fin 5) : DiskCovering.N24.Lower.B16.PhaseNetwork.check (net i)=true := by
  fin_cases i
  exacts [PhaseNets.Block000.accepted,PhaseNets.Block001.accepted,PhaseNets.Block002.accepted,
    PhaseNets.Block003.accepted,PhaseNets.Block004.accepted]

theorem modes_ok (i : Fin 5) : DiskCovering.N24.Lower.B16.PhaseCurvature.check (net i) (modes i)=true := by
  fin_cases i
  exacts [Curvatures.Block000.accepted,Curvatures.Block001.accepted,Curvatures.Block002.accepted,
    Curvatures.Block003.accepted,Curvatures.Block004.accepted]

theorem grid_id : ∀ i,(grid i).word=(net i).word ∧ (grid i).index=(net i).index := by native_decide

theorem id_injective : ∀ i j,(net i).word=(net j).word → (net i).index=(net j).index → i=j := by
  native_decide

structure Witness where
  source : Fin 5
  tangent : Option Frame

def readWitness : Reader Witness := fun c => do
  let (i,c) ← readNat c
  let (tag,c) ← readNat c
  if h : i<5 then
    if tag=0 then return (⟨⟨i,h⟩,none⟩,c)
    if tag≠1 then none else
      let (x,c) ← readMany DiskCovering.N24.Lower.B16.StressPacket.readRat 15 c
      let (s,c) ← readMany DiskCovering.N24.Lower.B16.StressPacket.readRat 17 c
      return (⟨⟨i,h⟩,some ⟨x.toArray,s.toArray⟩⟩,c)
  else none

def witnessCheck (c : Cell) (w : Witness) : Bool :=
  decide (c.word=(net w.source).word ∧ c.source=(net w.source).index) &&
  match w.tangent with
  | none => c.empty
  | some f => !c.empty && DiskCovering.N24.Lower.B16.PhaseTransfer.check (net w.source) (modes w.source) c f

def «matches» : List Cell → List Witness → Bool
  | [],[] => true
  | c::cs,w::ws => witnessCheck c w && «matches» cs ws
  | _,_ => false

theorem append_matches {cs ds : List Cell} {ws vs : List Witness}
    (hc : «matches» cs ws=true) (hd : «matches» ds vs=true) : «matches» (cs++ds) (ws++vs)=true := by
  induction cs generalizing ws with
  | nil => cases ws <;> simp_all [«matches»]
  | cons c cs ih =>
    cases ws with
    | nil => simp [«matches»] at hc
    | cons w ws =>
      obtain ⟨h,t⟩:=Bool.and_eq_true_iff.mp hc
      exact Bool.and_eq_true_iff.mpr ⟨h,ih t⟩

theorem lookup {cs : List Cell} {ws : List Witness} (h : «matches» cs ws=true)
    {c : Cell} (hc : c∈cs) : ∃ w,witnessCheck c w=true := by
  induction cs generalizing ws with
  | nil => simp at hc
  | cons a cs ih =>
    cases ws with
    | nil => simp [«matches»] at h
    | cons w ws =>
      obtain ⟨b,t⟩:=Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hc with rfl|hc
      · exact ⟨w,b⟩
      · exact ih t hc

theorem projected {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) (i : Fin 5) :
    ∃ c∈DiskCovering.N24.Lower.B16.PhaseGrids.rows,c.word=(grid i).word ∧ c.source=(grid i).index ∧
      DiskCovering.N24.Lower.B16.PhaseDomain.Projected c (DiskCovering.N24.Lower.B16.PhaseDomain.x D hb) ∧ DiskCovering.N24.Lower.B16.PhaseAffine.check c=true := by
  fin_cases i
  exacts [PhaseGrids.Block000.actual D hb hu,PhaseGrids.Block001.actual D hb hu,
    PhaseGrids.Block002.actual D hb hu,PhaseGrids.Block003.actual D hb hu,PhaseGrids.Block004.actual D hb hu]

end DiskCovering.N24.Lower.B16.PhaseFrameBindings
