module

public import DiskCovering.N29.Lower.B17.K10.SparseDualExit
meta import DiskCovering.N29.Lower.B17.K10.SparseDualExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim)
open Geometry.Basic (length length_vsub_swap length_vsub_triangle sqNorm vsub)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.B17Unit22
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {src : Central.Classification.SeventeenCentral.Catalog.Root}
variable {T : Placed D src}

/-- In the outer 34-cycle even positions are owners and odd positions are actual rim anchors.
In the 20-cycle even positions are shell centers and odd positions are the corresponding true SSO witnesses. -/
def rimSlot (k : Fin 34) := if k.val%2=0 then 17+k.val/2 else k.val/2
def shellSlot (k : Fin 20) := if k.val%2=0 then 34+k.val/2 else 63+k.val/2
def rc (z : Int) : Fin 34 := ⟨(z%34).toNat,by omega⟩
def sc (z : Int) : Fin 20 := ⟨(z%20).toNat,by omega⟩
def rim (z : Int) := rimSlot (rc z)
def shell (z : Int) := shellSlot (sc z)
theorem rc_step (z : Int) : rc (z+1)=rc z+1:=by apply Fin.ext;change ((z+1)%34).toNat=((z%34).toNat+1)%34;omega
theorem sc_step (z : Int) : sc (z+1)=sc z+1:=by apply Fin.ext;change ((z+1)%20).toNat=((z%20).toNat+1)%20;omega

attribute [local irreducible] Central.Classification.SeventeenCentral.SourceRods.anchors Central.Classification.SeventeenCentral.SourceRods.row in
theorem rim_law (P : Drawn T) (i : Int) : length (vsub (P.points (rim i)) (P.points (rim (i+1))))≤r := by
  have leg : ∀ k : Fin 34,(rimSlot k,rimSlot (k+1))∈Central.Classification.SeventeenCentral.SourceRods.anchors ∨ (rimSlot (k+1),rimSlot k)∈Central.Classification.SeventeenCentral.SourceRods.anchors := by native_decide
  have pay {z : Nat×Nat} (m : z∈Central.Classification.SeventeenCentral.SourceRods.anchors) : length (vsub (P.points z.1) (P.points z.2))≤r := by
    apply P.bounds z
    unfold Central.Classification.SeventeenCentral.SourceRods.rods
    exact Finset.mem_union.mpr (Or.inl m)
  simp only [rim,rc_step]
  rcases leg (rc i) with f|b
  · exact pay (z := (rimSlot (rc i), rimSlot (rc i + 1))) f
  · rw [length_vsub_swap]
    exact pay (z := (rimSlot (rc i + 1), rimSlot (rc i))) b

theorem shell_law (P : Drawn T) (i : Int) : length (vsub (P.points (shell i)) (P.points (shell (i+1))))≤r := by
  let e:=ear src
  have side (s : Central.Classification.SeventeenCentral.Annular.ShellSlot) : length (vsub (P.points (63+s.val)) (P.points (34+s.val)))≤r ∧
      length (vsub (P.points (63+s.val)) (P.points (34+(s+1).val)))≤r := by
    let t:=s-e
    have id : e+t=s:=by dsimp [t];abel
    have row:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.seam_row T.pattern e t T.word
    have first:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.rimId e t) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shell (e+t)) (by rw [row];simp)
    have second:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.face_pay P (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.rimId e t) (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shell (e+t+1)) (by rw [row];simp)
    have base : ∀ a : Central.Classification.SeventeenCentral.Annular.ShellSlot,(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.shell a).val=17+a.val:=by decide
    simp only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.center,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.EightRod.rimId,id,base] at first second
    exact ⟨by simpa only [←Nat.add_assoc] using first,by simpa only [←Nat.add_assoc] using second⟩
  have pair : ∀ k : Fin 20,∃ s : Central.Classification.SeventeenCentral.Annular.ShellSlot,
      (shellSlot k=34+s.val ∧ shellSlot (k+1)=63+s.val) ∨
      (shellSlot k=63+s.val ∧ shellSlot (k+1)=34+(s+1).val):=by native_decide
  simp only [shell,sc_step]
  obtain ⟨s,dir⟩:=pair (sc i)
  rcases dir with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y,length_vsub_swap];exact (side s).1
  · rw [x,y];exact (side s).2

theorem segment {p : Nat→Point} (wheel : Int→Nat) (hr : 0≤r)
    (law : ∀ z : Int,length (vsub (p (wheel z)) (p (wheel (z+1))))≤r)
    (a b : Int) (k : Nat) (left : -(k:Int)≤b-a) (right : b-a≤k) :
    length (vsub (p (wheel a)) (p (wheel b)))≤(k:ℝ)*r := by
  have forwards (z : Int) (m : Nat) :
      length (vsub (p (wheel z)) (p (wheel (z+(m:Int)))))≤(m:ℝ)*r := by
    induction m with
    | zero=>simp [vsub,length,sqNorm]
    | succ m ih=>
      rw [Nat.cast_succ,Nat.cast_succ,←add_assoc]
      have tr:=length_vsub_triangle (p (wheel z)) (p (wheel (z+(m:Int)))) (p (wheel (z+(m:Int)+1)))
      linarith only [ih,law (z+(m:Int)),tr]
  have fwd {u v : Int} (lo : u≤v) (hi : v-u≤k) :
      length (vsub (p (wheel u)) (p (wheel v)))≤(k:ℝ)*r:=by
    let m:=(v-u).toNat
    have id : v=u+(m:Int):=by dsimp [m];omega
    have small : m≤k:=by dsimp [m];omega
    have priced:=forwards u m;rw [←id] at priced
    exact priced.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small) hr)
  by_cases h : a≤b
  · exact fwd h right
  · rw [length_vsub_swap];exact fwd (by omega) (by omega)

theorem rim_even (i : Int) : rim (2*i)=17+(i%17).toNat := by
  change (if ((2*i)%34).toNat%2=0 then 17+((2*i)%34).toNat/2 else ((2*i)%34).toNat/2)=_
  rw [ite_eq_left (by omega)];omega

theorem shell_even (i : Int) : shell (2*i)=34+(i%10).toNat := by
  change (if ((2*i)%20).toNat%2=0 then 34+((2*i)%20).toNat/2 else 63+((2*i)%20).toNat/2)=_
  rw [ite_eq_left (by omega)];omega

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.Box
