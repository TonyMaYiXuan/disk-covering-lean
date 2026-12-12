module

public import DiskCovering.N24.Lower.B16.PathExclusion
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
meta import DiskCovering.N24.Lower.B16.PathExclusion

@[expose] public section

namespace DiskCovering.N24.Lower.B16.PathExclusion
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length_le_of_sq_le sqNorm vsub)
open DiskCovering.N24.Lower.Exact.Kernels.RodWindows DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Exact.Root.IntegerDifferenceClosure
noncomputable section

private theorem cap_check : DiskCovering.Exact.Interval.RationalTrig.checkSinTurn ((9861/125000)/2) (245301652/1000000000) 1 = true := by native_decide

theorem original_gap_cap {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hu : D.rho ≤ comparisonRadius) (i : Fin D.B) : (Energy.Analytic.RadialStrictVoronoiCover.arc D) i ≤ (9861/125000:ℝ) := by
  apply le_of_lt
  apply (Energy.Analytic.RadialStrictVoronoiCover.arc_lt_of_radius_lt_sin D) (by norm_num) _ i
  have h := lt_of_le_of_lt hu (Energy.Analytic.RadialStrictVoronoiCover.radius_lt_sin_of_check cap_check
    (by norm_num [comparisonQ] : comparisonQ < 245301652/1000000000))
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

def port {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16) (i : I) :
    Fin D.B := i.cast hb.symm

def switchTurn {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16) (i : I) :=
  D.boundary.turns (port D hb i).succ

theorem switch_order {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (i j : I) (h : i<j) : switchTurn D hb j-switchTurn D hb i∈Set.Icc (0:ℝ) 1 := by
  have mono := D.boundary.turns_strict.monotone
  have ord : (port D hb i).succ ≤ (port D hb j).succ := by
    apply Fin.le_def.mpr
    change i.val + 1 ≤ j.val + 1
    exact Nat.succ_le_succ (Fin.le_def.mp h.le)
  have left := mono (show (0:Fin (D.B+1)) ≤ (port D hb i).succ from Fin.zero_le _)
  have right := mono (Fin.le_last (port D hb j).succ)
  have p := D.boundary.period
  change D.boundary.turns (Fin.last D.B) = D.boundary.turns 0+1 at p
  exact ⟨sub_nonneg.mpr (mono ord),by dsimp [switchTurn]; linarith⟩

theorem adjacent_switch_arc {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hb : D.B=16) (i j : I) (h : (i.val+1)%16=j.val) :
    switchTurn D hb j-switchTurn D hb i+(if j.val=0 then 1 else 0)=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (port D hb j) := by
  have p := D.boundary.period
  change D.boundary.turns (Fin.last D.B)=D.boundary.turns 0+1 at p
  by_cases hj : j.val=0
  · have hi : i.val=15 := by omega
    have ie : (port D hb i).succ=Fin.last D.B := Fin.ext (by change i.val+1=D.B; omega)
    have je : (port D hb j).castSucc=0 := Fin.ext hj
    simp only [hj,ite_true,switchTurn,Energy.Analytic.RadialStrictVoronoiCover.arc,ie,je,p]
    ring
  · have ij : (port D hb i).succ=(port D hb j).castSucc := Fin.ext (by change i.val+1=j.val; omega)
    simp [hj,switchTurn,Energy.Analytic.RadialStrictVoronoiCover.arc,ij]

theorem switch_base {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) : Bounds (fun i => (unit:ℝ)*switchTurn D hb i) base := by
  have mono := D.boundary.turns_strict.monotone
  have p := D.boundary.period
  change D.boundary.turns (Fin.last D.B)=D.boundary.turns 0+1 at p
  intro i j
  rw [DiskCovering.N24.Lower.Exact.Kernels.RodWindows.read, base, matrixOfFn_get]
  by_cases e : i=j
  · simp [e]
  simp only [e,ite_false]
  by_cases f : (i.val+1)%16=j.val
  · have eq := adjacent_switch_arc D hb i j f
    have cap := original_gap_cap D hu (port D hb j)
    simp only [f,ite_true]
    by_cases w : j.val=0 <;> simp [w,unit] at eq ⊢ <;> linarith
  simp only [f,ite_false]
  by_cases g : (j.val+1)%16=i.val
  · have eq := adjacent_switch_arc D hb j i g
    have lo := (Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) (port D hb i)
    simp only [g,ite_true]
    by_cases w : i.val=0 <;> simp [w,unit] at eq ⊢ <;> linarith
  simp only [g,ite_false]
  rcases lt_or_gt_of_ne e with lt|gt
  · have h := (switch_order D hb i j lt).2
    norm_num [unit,top]; linarith
  · have h := (switch_order D hb j i gt).1
    norm_num [unit,top]; linarith

/-- Every accepted empty-window terminal contradicts its original cover as soon as
the listed label incidences are read on that cover. -/
theorem refutes_original {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=16)
    (hu : D.rho≤comparisonRadius) (r : Row) (hr : r.check=true) (z : DiskCovering.N24.Lower.B16.StressPacket.V → Point)
    (hpin : ∀ i, z (pin i)=D.boundary.switch (port D hb i))
    (hrod : ∀ e∈r.rods, sqDist (z e.1) (z e.2)≤D.rho^2) : False := by
  apply r.sound hr (switchTurn D hb) z (switch_order D hb) (switch_base D hb hu) hpin
  intro e he
  have sq := hrod e he
  change sqNorm (vsub (z e.1) (z e.2)) ≤ D.rho^2 at sq
  exact (length_le_of_sq_le D.radius_nonneg sq).trans hu

end
end DiskCovering.N24.Lower.B16.PathExclusion
