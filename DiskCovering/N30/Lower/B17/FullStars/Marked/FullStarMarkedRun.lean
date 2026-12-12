module

public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedFace
public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedTurn

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRun
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry
open B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan B18.K9.Shell.Ears.NinePath.Ring
open scoped Classical BigOperators
noncomputable section

/-- At every internal owner the two true SOO discrepancies cancel. In a zero-width run the sum is empty. -/
theorem cancel (n:ℕ) (l r:Fin n→ℝ)
    (each:∀(j:Fin n) (h:j.val+1<n),r j+l ⟨j.val+1,h⟩=0):
    (∑j:Fin n,((if 0<j.val then l j else 0)+(if j.val+1<n then r j else 0)))=0:=by
  cases n with
  | zero=>simp
  | succ n=>
    rw [Finset.sum_add_distrib,Fin.sum_univ_succ (fun j:Fin (n+1)=>if 0<j.val then l j else 0),
      Fin.sum_univ_castSucc (fun j:Fin (n+1)=>if j.val+1<n+1 then r j else 0)]
    have L (j:Fin n):0<j.succ.val:=by simp
    have R (j:Fin n):j.castSucc.val+1<n+1:=by have:=j.isLt;simp only [Fin.val_castSucc];omega
    have endpt:¬(Fin.last n).val+1<n+1:=by simp
    simp only [Fin.val_zero,lt_irrefl,ite_false,zero_add,L,R,ite_true,endpt,add_zero,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    have original:=each j.castSucc (R j)
    have hsucc : (⟨j.castSucc.val+1,R j⟩ : Fin (n+1))=j.succ := Fin.ext rfl
    rw [hsucc] at original
    simpa only [add_comm] using original

variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "width₀" => B15.PositiveCells.ShellFan.width M P whole
local notation "L" => left M P whole
local notation "R" => right M P whole
local notation "F" => atom M P whole

def mismatch (s:Fin P.size) (j:Fin (width₀ s)) (rightEnd:Bool):ℝ:=
  let x:=if rightEnd then R s j else L s j
  let y:=if rightEnd then L s j else R s j
  angleAt (O D x) (F s j)-eta D x y

/-- The total marked endpoint-angle correction vanishes within each actual ordered shell fan,
even when that same shell carries the physical two-step outer ear. -/
theorem angles (few:ears D≤1) (s:Fin P.size):
    (∑j:Fin (width₀ s),((if 0<j.val then mismatch M P whole s j false else 0)+
      (if j.val+1<width₀ s then mismatch M P whole s j true else 0)))=0:=by
  apply cancel
  intro j h
  have joined:=DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedTurn.original M P whole few s j.val h
  simp only [mismatch,Bool.false_eq_true,↓reduceIte]
  have hlr : L s ⟨j.val+1,h⟩ = R s j := rfl
  rw [hlr]
  dsimp only at joined
  linarith only [joined]

/-- Only the two end legs of a nonempty run remain. At a width-one shell both end legs
refer to the same original mixed triangle and to different physical owners. -/
theorem boundary_legs {n:ℕ} (l r:Fin (n+1)→ℝ):
    (∑j:Fin (n+1),((if 0<j.val then 0 else l j)+(if j.val+1<n+1 then 0 else r j)))=
      l 0+r (Fin.last n):=by
  rw [Finset.sum_add_distrib,Fin.sum_univ_succ (fun j:Fin (n+1)=>if 0<j.val then 0 else l j),
    Fin.sum_univ_castSucc (fun j:Fin (n+1)=>if j.val+1<n+1 then 0 else r j)]
  have hL (j:Fin n):0<j.succ.val:=by simp
  have hR (j:Fin n):j.castSucc.val+1<n+1:=by have:=j.isLt;simp only [Fin.val_castSucc];omega
  have endpt:¬(Fin.last n).val+1<n+1:=by simp
  simp only [Fin.val_zero,lt_irrefl,ite_false,hL,hR,ite_true,endpt,Finset.sum_const_zero,add_zero,zero_add]

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedRun
