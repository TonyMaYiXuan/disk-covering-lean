module

public import DiskCovering.N30.Lower.B15.PositiveCells.BandPhases

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.N30.Lower.B15.Annulus DiskCovering.N30.Lower.B15.PositiveCells.HighLabels
open Fin.NatCast
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hB : M.diagram.B=15) (b : ℕ) (r : Bool)

def physicalOwner (j : Fin 15) := M.diagram.boundary.owner (Fin.cast hB.symm (travel r (base M P hB b r) j))
def physicalShell (k : ℕ) := P.vertex (shifted M P b r k)
def centerName (x : Site) := if x.val<30 then physicalOwner M P hB b r ((x.val-15:ℕ):Fin 15)
    else physicalShell M P b r (x.val-30)

theorem owner_name (j : ℕ) : centerName M P hB b r (owner j)=physicalOwner M P hB b r (j:Fin 15) := by
  have h : j%15<15:=Nat.mod_lt _ (by decide)
  have val : (owner j).val=15+j%15:=Nat.mod_eq_of_lt (by omega)
  have cast : ((j%15:ℕ):Fin 15)=(j:Fin 15):=Fin.ext (Nat.mod_mod j 15)
  simp [centerName,val,show 15+j%15<30 by omega,cast]

theorem shell_name {j : ℕ} (hj : j≤12) : centerName M P hB b r (shell j)=physicalShell M P b r j := by
  have val : (shell j).val=30+j:=Nat.mod_eq_of_lt (by omega)
  simp [centerName,val]

private theorem inject_owner : Function.Injective (physicalOwner M P hB b r) := by
  intro x y e
  have d:=Fin.cast_injective hB.symm (M.diagram.boundary.owner_injective e)
  change travel r (base M P hB b r) x=travel r (base M P hB b r) y at d
  cases r <;> simpa [travel] using d

private theorem not_same (j : Fin 15) (k : ℕ) : physicalOwner M P hB b r j≠physicalShell M P b r k := by
  intro eq
  have mem := mem_interiorSites.mp (originalBlock_subset M.root
    (Finset.mem_inter.mp (P.vertex_mem (shifted M P b r k))).1)
  change P.vertex (shifted M P b r k)∉unitBoundaryCells M.diagram.center at mem
  dsimp only [physicalOwner,physicalShell] at eq
  exact mem (eq ▸ M.diagram.boundary.owner_boundary _)

theorem named_injective (row : Row) (empty : row.faces=[]) (H : row.word.length≤P.size) :
    Set.InjOn (centerName M P hB b r) {x | centerSlot row x=true} := by
  have range (x : Site) (hx : centerSlot row x=true) : 15≤x.val ∧ x.val<30+row.word.length := by
    have t:=of_decide_eq_true hx
    change _ ∨ row.faces≠[] ∧ _ at t
    rcases t with h | ⟨bad,_⟩
    · exact h
    · exact False.elim (bad empty)
  intro x hx y hy eq
  have X:=range x hx
  have Y:=range y hy
  by_cases a : x.val<30 <;> by_cases c : y.val<30 <;> simp only [centerName,a,c,ite_true,ite_false] at eq
  · have v:=congrArg Fin.val (inject_owner M P hB b r eq)
    simp only [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt (by omega : x.val-15<15),
      Nat.mod_eq_of_lt (by omega : y.val-15<15)] at v
    apply Fin.ext;omega
  · exact False.elim (not_same M P hB b r _ _ eq)
  · exact False.elim (not_same M P hB b r _ _ eq.symm)
  · have v:=shifted_inj M P b r (by omega : x.val-30<P.size) (by omega : y.val-30<P.size) (P.vertex.injective eq)
    apply Fin.ext;omega

def pinShift (r : Bool) (q j : Fin 15) := if r then q-j-1 else q+j
def numbering : Fin 15≃Fin M.diagram.B :=
  let q:=base M P hB b r
  let e : Fin 15≃Fin 15 :=
    ⟨pinShift r q,(fun j=>if r then q-j-1 else j-q),
      by intro j;cases r <;> simp [pinShift]; abel,
      by intro j;cases r <;> simp [pinShift]; abel⟩
  e.trans (finCongr hB.symm)

theorem owner_step (j : Fin M.diagram.B) :
    Fin.cast hB (M.diagram.boundary.next j)=Fin.cast hB j+1 := by
  rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary]
  apply Fin.ext
  rw [Fin.val_cast,finRotate_val,Fin.val_add,Fin.val_one]
  conv_lhs => arg 2; rw [hB]
  rfl

theorem small_next (j : Fin 15) : DiskCovering.N30.Lower.B15.Annulus.next j=j+1 := rfl

theorem pin_order (j : Fin 15) :
    if r then M.diagram.boundary.next (numbering M P hB b r (DiskCovering.N30.Lower.B15.Annulus.next j))=numbering M P hB b r j
    else numbering M P hB b r (DiskCovering.N30.Lower.B15.Annulus.next j)=M.diagram.boundary.next (numbering M P hB b r j) := by
  cases r <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    apply Fin.cast_injective hB
    rw [owner_step,small_next]
    simp [numbering,pinShift]; abel

theorem pin_owners (j : Fin 15) :
    let O:=M.diagram.boundary.owner
    let k:=numbering M P hB b r j
    if r then centerName M P hB b r (right j)=O k ∧ centerName M P hB b r (left j)=O (M.diagram.boundary.next k)
    else centerName M P hB b r (left j)=O k ∧ centerName M P hB b r (right j)=O (M.diagram.boundary.next k) := by
  have n (j : Fin 15) : (j.val:Fin 15)=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
  cases r <;> simp only [right,left,owner_name,n,small_next,Bool.false_eq_true,ite_false,ite_true]
  all_goals
    constructor <;> apply congrArg M.diagram.boundary.owner <;> apply Fin.cast_injective hB <;>
      simp [numbering,pinShift,travel,owner_step]; abel

end
end DiskCovering.N30.Lower.B15.PositiveCells.ShellFan
