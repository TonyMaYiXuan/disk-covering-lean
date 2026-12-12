module

public import DiskCovering.N30.Lower.B18.K10.Ears.Mixed.Faces

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedMount
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath DiskCovering.N30.Lower.B18.TwoEars K9.Shell.Ears.TwoEars.Fan TwoEars.Fan Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanOriginal
open DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedEdges DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedFaces DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedDomain
open scoped Classical BigOperators
noncomputable section

def mount {A B C S : Point} {z θ V e f l r : ℝ} (F : Original A B C S z θ V)
    (L : Leg true A B e l) (R : Leg false B C f r)
    (sum : V-0.45*θ=cross A B/2+cross B C/2-l-r) : Actual A B C S z θ V e f:=by
  refine ⟨F,L.polar,R.polar,L.ax,L.bx,R.bx,L.gap,R.gap,L.footprint,?_,⟨L.rod,R.rod⟩,?_⟩
  · simpa using R.footprint
  · linarith only [sum,L.paid,R.paid]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s
local notation "A" => center M P whole s 0
local notation "B" => center M P whole s 1
local notation "C" => center M P whole s 2
local notation "Z" => site M P s
local notation "E" => gap M P whole s 0
local notation "F" => gap M P whole s 1
local notation "T" => totalAngle M P whole s w
local notation "charge" => total M P whole s

theorem account (two : w=2) :
    charge-0.45*T=cross A B/2+cross B C/2-cost M P whole s 0-cost M P whole s 1:=by
  dsimp only [DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites.total,totalAngle,cost,center]
  rw [two]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,scale_cross]
  ring

/-- Either end can touch the previous ordinary triple. In the second orientation
the radius potential is read at the opposite physical end of the same two faces. -/
theorem physical (hb : M.diagram.B=18) (few : ears D≤1) (cnt : Planar.B18Actual.RunGeometry.steps M P whole s=3) (two : w=2)
    (j0 : Fin w) (j1 : Fin w) (h0 : j0.val=0) (h1 : j1.val=1) (depth : Nat)
    (table : check depth initial=true) :
    (jump M P whole s j0=2 → length A≤3.714 →
      -4.06≤charge-0.45*T-7.85*(E+F)+DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.potential 3 (length C)) ∧
    (jump M P whole s j1=2 → length C≤3.714 →
      -4.06≤charge-0.45*T-7.85*(E+F)+DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.potential 3 (length A)):=by
  obtain ⟨trueFrame⟩:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedSites.physical M P whole s hb few cnt two
  let first:Fin w:=⟨0,by omega⟩
  let second:Fin w:=⟨1,by omega⟩
  have same0:j0=first:=Fin.ext h0
  have same1:j1=second:=Fin.ext h1
  have left:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedFaces.physical M P whole s few 0 first.isLt
  have right:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedFaces.physical M P whole s few 1 second.isLt
  have sum:=account M P whole s two
  have counts : jump M P whole s first+jump M P whole s second=3:=by
    rw [Planar.B18Actual.RunGeometry.sum_steps] at cnt
    let eqv := finCongr two
    have changeOf := Equiv.sum_comp eqv.symm (fun j=>jump M P whole s j)
    rw [←changeOf,Fin.sum_univ_two] at cnt
    exact cnt
  rw [same0,same1]
  constructor
  · intro cut small
    have plain : jump M P whole s second=1:=by omega
    change Leg (decide (jump M P whole s first=2)) _ _ _ _ at left
    change Leg (decide (jump M P whole s second=2)) _ _ _ _ at right
    rw [cut] at left
    rw [plain] at right
    exact DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRoot.original (mount trueFrame left right sum) small depth table
  · intro cut small
    have plain : jump M P whole s first=1:=by omega
    change Leg (decide (jump M P whole s first=2)) _ _ _ _ at left
    change Leg (decide (jump M P whole s second=2)) _ _ _ _ at right
    rw [plain] at left
    rw [cut] at right
    have back: charge-0.45*T=cross (reflect C) (reflect B)/2+cross (reflect B) (reflect A)/2-
        cost M P whole s 1-cost M P whole s 0:=by rw [det,det];linarith only [sum]
    have geo:=mount (reflected trueFrame) right.backwards left.backwards back
    have end' : length (reflect C)≤3.714:=by rw [len_reflect];exact small
    have price:=DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedRoot.original geo end' depth table
    rw [len_reflect,add_comm F E] at price
    exact price

end
end DiskCovering.N30.Lower.B18.K10.Ears.Mixed.B18Actual.TenEarMixedMount
