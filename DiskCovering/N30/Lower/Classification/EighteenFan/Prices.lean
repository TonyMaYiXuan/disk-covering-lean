module

public import DiskCovering.N30.Lower.Classification.EighteenFan.Force
meta import DiskCovering.N30.Lower.Classification.EighteenFan.Force

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.EighteenFan
open DiskCovering.Geometry.Basic (length vsmul vsub)
open TwoFan.Prices.Radial DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
abbrev N := Fin 25
abbrev E := Fin 36
def node (k : ℕ) : N := ⟨k%25,Nat.mod_lt _ (by decide)⟩
def edge (e : E) : N×N := if e.val<18 then
    (node (e.val/2),node (9+(e.val/2+e.val%2)%9))
  else let j:=(e.val-18)/3
       let b:=(e.val-18)%3
       (node (19+j),node (if b<2 then 9+j+b else 18))
def sixRow : Force.Row 36 := ⟨fx,fy,capRod,multiplicity,touchNumerator,rate⟩

theorem sixAccepted : Force.Accept (n:=16) edge sixRow := by
  constructor <;> native_decide

noncomputable section
theorem paid (g a t : I→ℝ) (cap : ∀ i,g i≤0.794) (sum : ∑ i,g i=2*Real.pi)
    (ap : ∀ i,0≤a i ∧ a i≤0.219806) (all : 0.943532≤∑ i,a i)
    (load_le : ∀ i,load (a i)≤t i) (limit : ∀ i,(L:ℝ)+t i≤6)
    (z : N→Point) (pin : ∀i,z (node i.val)=vsmul ((L:ℝ)+t i) (boundaryPoint (base i+deviation g i)))
    (rods : ∀ e,length (vsub (z (edge e).1) (z (edge e).2))≤1) : False := by
  apply Force.paid (n := 16) edge sixRow sixAccepted g a t cap sum ap all load_le limit z _ rods
  intro i
  have e : Fin.castAdd 16 i=node i.val:=by
    apply Fin.ext;change i.val=i.val%25;exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [e];exact pin i
end
end DiskCovering.N30.Lower.Classification.EighteenFan
