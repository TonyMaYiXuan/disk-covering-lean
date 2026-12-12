module

public import DiskCovering.N24.Lower.B16.DihedralTerminals
public import DiskCovering.N24.Lower.B16.PhaseOriginal
meta import DiskCovering.N24.Lower.B16.DihedralTerminals
meta import DiskCovering.N24.Lower.B16.PhaseOriginal

@[expose] public section

namespace DiskCovering.N24.Lower.B16.DihedralPhase
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (dot)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.B16.PhaseAffine DiskCovering.N24.Lower.B16.PhaseCurvature DiskCovering.N24.Lower.B16.PhaseDomain DiskCovering.N24.Lower.B16.PhaseFrameBindings
open DiskCovering.N24.Lower.B16.CyclicClock
open scoped BigOperators

def vertex (v : DiskCovering.N24.Lower.B16.PhaseNetwork.V) : DiskCovering.N24.Lower.B16.OriginalRodLabels.V :=
  if h : v.val<24 then ⟨v.val,by omega⟩
  else if f : v.val<54 then ⟨40+(v.val-24),by omega⟩
  else ⟨24+(v.val-54),by have:=v.isLt;omega⟩

def edge (i : Fin 5) (k : Fin (net i).rods.size) :=
  (vertex (DiskCovering.N24.Lower.B16.PhaseNetwork.points (net i) k).1,vertex (DiskCovering.N24.Lower.B16.PhaseNetwork.points (net i) k).2)
def rods (i : Fin 5) := List.ofFn (edge i)
theorem legal : ∀ i,(rods i).all DiskCovering.N24.Lower.B16.OriginalRodLabels.legal=true := by native_decide

theorem vertex_pin (i : DiskCovering.N24.Lower.B16.PhaseNetwork.Port) :
    vertex (DiskCovering.N24.Lower.B16.PhaseNetwork.port i)=DiskCovering.N24.Lower.B16.PathExclusion.pin i := by
  apply Fin.ext
  have h : ¬ (54 + i.val < 24) := by omega
  simp [vertex,DiskCovering.N24.Lower.B16.PhaseNetwork.port,DiskCovering.N24.Lower.B16.PathExclusion.pin,h]

noncomputable section
def y (C : Clock) (i : Axis) := C.t (i.val+1)-C.t 0

theorem y_box (C : Clock) (i : Axis) : y C i∈Set.Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (C.mono (Nat.zero_le _) (by have hi := i.isLt; omega)), by
    unfold y
    linarith [C.mono (show i.val + 1 ≤ 16 by have hi := i.isLt; omega) (le_refl 16), C.period]⟩

theorem y_gap (C : Clock) (i : Fin 16) : gap (y C) i.val=C.t (i.val+1)-C.t i.val := by
  have period := C.period
  fin_cases i <;> norm_num [gap,y,entry]
  linarith

theorem y_range (C : Clock) : DiskCovering.N24.Lower.B16.PhaseTaylor.InRange (y C) := by
  apply DiskCovering.N24.Lower.B16.PhaseRange.in_range
  intro i
  rw [y_gap]
  simpa only [cap, Rat.cast_div, Rat.cast_ofNat] using C.gaps i

theorem system (C : Clock) (c : Cell) (hp : Projected c (y C)) : (sys c).Holds (y C) := by
  apply system_of_gaps c _ (y_box C) _ hp
  intro i
  rw [y_gap]
  exact C.gaps i

theorem energy (C : Clock) (s : DiskCovering.N24.Lower.B16.PhaseNetwork.Net) :
    DiskCovering.N24.Lower.B16.PhaseTaylor.E s (y C)=DiskCovering.N24.Lower.B16.PhaseNetwork.boundaryEnergy s C.θ := by
  rw [DiskCovering.N24.Lower.B16.PhaseTaylor.E_boundary]
  have eq (k : DiskCovering.N24.Lower.B16.PhaseNetwork.Port) : DiskCovering.N24.Lower.B16.PhaseTaylor.θ (y C) k=C.θ k-C.t 0 := by
    cases k using Fin.cases <;> simp [y,DiskCovering.N24.Lower.B16.PhaseTaylor.θ,CyclicClock.Clock.θ]
  unfold DiskCovering.N24.Lower.B16.PhaseNetwork.boundaryEnergy
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  simp only [eq,sub_sub_sub_cancel_right]

private theorem grid_valid (i : Fin 5) : DiskCovering.N24.Lower.B16.PhaseGrid.check (grid i) DiskCovering.N24.Lower.B16.PhaseGrids.rows=true := by
  fin_cases i
  exacts [PhaseGrids.Block000.accepted,PhaseGrids.Block001.accepted,PhaseGrids.Block002.accepted,
    PhaseGrids.Block003.accepted,PhaseGrids.Block004.accepted]

theorem phase {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) (i : Fin 5) {s : DiskCovering.N24.Lower.B16.OriginalRodLabels.Port} {rev : Bool}
    (X : DiskCovering.N24.Lower.B16.DihedralTerminals.Match D hb (rods i) s rev) : False := by
  let C := physical D hb hu s rev
  have baseSys : (sys DiskCovering.N24.Lower.B16.PhaseGrid.baseCell).Holds (y C) := by
    apply system C
    intro k
    simp [DiskCovering.N24.Lower.B16.PhaseGrid.baseCell,channel,DiskCovering.Exact.Interval.AffineBound.dot]
  obtain ⟨c,hc,wc,ic,hp⟩ := DiskCovering.N24.Lower.B16.PhaseGrid.cover (grid i) DiskCovering.N24.Lower.B16.PhaseGrids.rows (grid_valid i) _ baseSys
  obtain ⟨w,hw⟩ := DiskCovering.N24.Lower.B16.PhaseFrameBindings.lookup DiskCovering.N24.Lower.B16.PhaseFrames.accepted hc
  obtain ⟨labels,frame⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨nw,ni⟩ := of_decide_eq_true labels
  have ident := id_injective _ _ (nw.symm.trans (wc.trans (grid_id i).1))
    (ni.symm.trans (ic.trans (grid_id i).2))
  have ok := List.all_eq_true.mp DiskCovering.N24.Lower.B16.PhaseGrids.all_accepted c hc
  have cost := DiskCovering.N24.Lower.B16.PhaseAffine.sound c ok (system C c hp) (E:=DiskCovering.N24.Lower.B16.PhaseNetwork.boundaryEnergy (net i) C.θ) (by
    intro h
    cases hf : w.tangent with
    | none => simp [hf,h] at frame
    | some f =>
      have ccheck : DiskCovering.N24.Lower.B16.PhaseTransfer.check (net i) (modes i) c f=true := by
        simpa [hf,h,ident] using frame
      rw [←energy C]
      exact DiskCovering.N24.Lower.B16.PhaseTransfer.sound_at _ _ (modes_ok i) c f ccheck _ (y_range C) (y_box C) hp)
  let z (v : DiskCovering.N24.Lower.B16.PhaseNetwork.V) := X.z (vertex v)
  have P (k) : z (DiskCovering.N24.Lower.B16.PhaseNetwork.port k)=Energy.Graph.BoundaryResponse.circlePoint (C.θ k) := by
    dsimp only [z]
    rw [vertex_pin]
    exact X.pin_turn k
  have edgeBound (k : Fin (net i).rods.size) :
      sqDist (z (DiskCovering.N24.Lower.B16.PhaseNetwork.points (net i) k).1) (z (DiskCovering.N24.Lower.B16.PhaseNetwork.points (net i) k).2)≤D.rho^2 := by
    have m : edge i k∈rods i := List.mem_ofFn.mpr ⟨k,rfl⟩
    exact (X.rod_eq (legal i) _ m).le.trans (X.cost_le _)
  have b := DiskCovering.N24.Lower.B16.PhaseNetwork.sound (net i) (net_ok i) (sq_nonneg D.rho) _ z P edgeBound
  have u : D.rho^2≤(comparisonQ:ℝ)^2 :=
    (sq_le_sq₀ D.radius_nonneg (by norm_num [comparisonQ])).mpr hu
  exact (not_lt_of_ge (b.trans u)) cost

end
end DiskCovering.N24.Lower.B16.DihedralPhase
