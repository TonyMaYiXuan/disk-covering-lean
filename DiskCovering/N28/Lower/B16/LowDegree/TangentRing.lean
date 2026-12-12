module

public import DiskCovering.N28.Lower.B16.LowDegree.TangentPatch
public import DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.TangentRing
open Root (upperRadius)
open Geometry.Basic (length)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.ActualCentral DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Annulus.Weak DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.TangentTriangle

abbrev Signature := Site × Site × ℚ × ℚ
def signature (x : Adjustment) : Signature := (x.i,x.j,x.weight,x.allowance)

def expected (k : Nat) (t : Fin 3) (j : Fin k) : Signature :=
  (siteAt (32+j.val),siteAt (32+(j.val+1)%k),-slope t/4,intercept t-triangleCap)

def accepts (w : List Nat) : Charge → Bool
  | .mixedArea arcs _ cap xs => decide (arcs=cycle 32 w.length ∧ cap=(22-(w.length:ℚ))*triangleCap ∧
      ∃ t : Fin 3,xs.map signature=List.ofFn (expected w.length t))
  | _ => false

noncomputable section
open scoped Classical BigOperators
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}

private theorem cost_read {k m : Nat} {rev : Bool} (T : Reading k m rev) (p : Fin m → Point) (t : Fin 3) :
    (∑ j,DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee t (reflected rev (p (T.map j))) (reflected rev (p (T.map (finRotate k j)))))=
    ∑ i,DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee t (p i) (p (finRotate m i)) := by
  have reflect (a b : Point) : DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee t (reflected rev a) (reflected rev b)=DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee t a b := by
    simp only [DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee,reflected_distance]
  simp_rw [reflect]
  cases rev
  · have st (i) : T.map (finRotate k i)=finRotate m (T.map i) := T.step i
    simp_rw [st]
    exact Equiv.sum_comp T.map (fun i => DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee t (p i) (p (finRotate m i)))
  · let E := (finRotate k).trans T.map
    have same (i : Fin k) : DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee t (p (T.map i)) (p (T.map (finRotate k i)))=
        DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee t (p (E i)) (p (finRotate m (E i))) := by
      change _=DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee _ (p (T.map (finRotate k i))) (p (finRotate _ (T.map (finRotate k i))))
      rw [show finRotate _ (T.map (finRotate k i))=T.map i from T.step i]
      simp only [DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee,sqDist_swap (p (T.map i)) (p (T.map (finRotate k i)))]
    simp_rw [same]
    exact Equiv.sum_comp E (fun i => DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee t (p i) (p (finRotate m i)))

theorem physical {w : List Nat} (T : Layout A w) (hn : NormalizedCover d upperRadius)
    {q : Charge} (h : accepts w q=true) : q.Physical T.point := by
  cases q <;> simp only [accepts, Bool.false_eq_true] at h
  case mixedArea arcs μ cap xs =>
    obtain ⟨ha,hc,t,he⟩ := of_decide_eq_true h
    subst arcs cap
    let eval (v : Signature) := max 0 ((v.2.2.1:ℝ)*sqDist (T.point v.1) (T.point v.2.1)-
      (v.2.2.2:ℝ)*(U:ℝ)^2)
    have sum := congrArg (fun l : List Signature => (l.map eval).sum) he
    simp only [List.map_map,List.map_ofFn,List.sum_ofFn,Function.comp_def] at sum
    have term (j : Fin w.length) : eval (expected w.length t j)=
        DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee t (reflected T.reverse (d (A.rim.vertex (T.shell.map j))))
          (reflected T.reverse (d (A.rim.vertex (T.shell.map (finRotate w.length j))))) := by
      unfold eval expected DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.fee
      simp only [←Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j,T.shellSite]
      push_cast
      rfl
    change (xs.map (fun x => x.excess T.point)).sum=∑ j,eval (expected w.length t j) at sum
    simp_rw [term] at sum
    rw [cost_read T.shell (fun q => d (A.rim.vertex q)) t] at sum
    change DiskCovering.N28.Lower.Energy.Area.Network.area _ _+_≤_
    rw [sum,UnmarkedRing.Layout.cycle_points T.point _ T.shellSite,area_read T.shell (fun q => d (A.rim.vertex q))]
    have size : w.length=A.rim.size := by simpa using Fintype.card_congr T.shell.map
    push_cast
    rw [size]
    exact DiskCovering.N28.Lower.B16.LowDegree.TangentPatch.shell_budget A t T.sixteen hn

end
end DiskCovering.N28.Lower.B16.LowDegree.TangentRing
