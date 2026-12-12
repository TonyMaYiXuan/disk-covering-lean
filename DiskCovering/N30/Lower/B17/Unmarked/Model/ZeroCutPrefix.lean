module

public import DiskCovering.N30.Lower.B18.Planar.Run
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Physical

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutPrefix
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi
open B15.PositiveCells.ShellFan

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

/-- A true receiving run advances by one or two owners at every port. The
first prefix reaching a requested offset therefore misses it by at most one. -/
theorem «prefix» (s : Fin P.size) (d k : ℕ) (bound : k≤width M P whole s)
    (reach : d≤B18.Planar.B18Actual.RunGeometry.offset M P whole s k) :
    ∃j≤k,B18.Planar.B18Actual.RunGeometry.offset M P whole s j=d ∨ B18.Planar.B18Actual.RunGeometry.offset M P whole s j=d+1:=by
  induction k with
  | zero=>
    have z : B18.Planar.B18Actual.RunGeometry.offset M P whole s 0=0:=by simp [B18.Planar.B18Actual.RunGeometry.offset]
    exact ⟨0,le_rfl,Or.inl (by omega)⟩
  | succ k ih=>
    by_cases passed : d≤B18.Planar.B18Actual.RunGeometry.offset M P whole s k
    · obtain ⟨j,b,hit⟩:=ih (by omega) passed
      exact ⟨j,by omega,hit⟩
    · let j : Fin (width M P whole s):=⟨k,by omega⟩
      have update:=B18.Planar.B18Actual.RunGeometry.next_offset M P whole s j
      have step : jump M P whole s j≤2:=by unfold jump;split <;> decide
      change B18.Planar.B18Actual.RunGeometry.offset M P whole s (k+1)=B18.Planar.B18Actual.RunGeometry.offset M P whole s k+_ at update
      exact ⟨k+1,le_rfl,by omega⟩

/-- Move only the first endpoint of a three-edge path to an actual owner of
its first shell. On seventeen owners the resulting 8/9 split is impossible. -/
theorem excluded (hb : M.diagram.B=17) (span : MixedSpan D) (shell : Fin P.size) (i : Fin M.diagram.B)
    (m : ℕ) (start : B18.Planar.B18Actual.RunGeometry.first M P shell=i) (wide : 9≤m)
    (fits : m-9≤B18.Planar.B18Actual.RunGeometry.steps M P whole shell) (z : Fin M.diagram.m)
    (middle : VoronoiAdjacent M.diagram.center (P.vertex shell) z)
    (right : VoronoiAdjacent M.diagram.center z (O D (path D i m))) : False:=by
  obtain ⟨j,fit,kind⟩:=«prefix» M P whole shell (m-9) (width M P whole shell) le_rfl fits
  let t:=B18.Planar.B18Actual.RunGeometry.offset M P whole shell j
  have cases' : t=m-9 ∨ t=m-9+1:=kind
  have slice : m-t=8 ∨ m-t=9:=by omega
  have index : j<(star M P whole shell).length-2:=by
    have h:=length_three M P whole shell
    unfold width at fit
    omega
  have rod:=B18.Planar.B18Actual.RunGeometry.serial_edge M P whole shell ⟨j,index⟩
  rw [B18.Planar.B18Actual.RunGeometry.serial_at_of_span M P whole span shell j fit,start] at rod
  let a:=path D i t
  have finish : path D a (m-t)=path D i m:=by
    rw [show path D a (m-t)=path D i (t+(m-t)) from path_add M i t (m-t)]
    congr 1
    omega
  let chain : Classification.ThreeEdge.Chain D a (path D a (m-t)) :=
    ⟨P.vertex shell,z,rod.symm,middle,finish.symm ▸ right⟩
  have blocked:=Classification.ThreeEdge.ten_edges D (b:=17-(m-t)) (by omega)
    (M.diagram.rho_lt.trans radius_lt_upperRadius) chain
  omega

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCutPrefix
