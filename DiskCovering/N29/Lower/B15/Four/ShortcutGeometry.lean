module

public import DiskCovering.N29.Lower.B15.Four.ShortcutBook
public import DiskCovering.N29.Lower.B18.MixedCircle
meta import DiskCovering.N29.Lower.B15.Four.ShortcutBook
meta import DiskCovering.N29.Lower.B18.MixedCircle

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (active count)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement face_rods inside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt)
open Geometry.Rod (orient)
open Geometry.Radial (sqDist_swap)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (dist_orient)
open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {v : S→Fin n}

theorem physical_edge (M : CappedMinimum 29 n r d) (E : Source D Q v) {a b : Fin 14}
    (edge : near (Index.Domain.Witness.graph E.id) a b) :
    sqDist (d (E.physical a)) (d (E.physical b))≤(2*r)^2:=by
  obtain ⟨_,t,tm,am,bm⟩:=edge
  have fm:=E.faces ▸ Finset.mem_image_of_mem (fun f : Finset (Fin 14)=>f.image E.physical) tm
  obtain ⟨w,_,legs⟩:=D.face_rods M.covering (Finset.mem_filter.mp fm).1
  exact B18.Classification.Eighteen.Mixed.two_rods M.covering.1 (legs _ (Finset.mem_image_of_mem _ am)).1 (legs _ (Finset.mem_image_of_mem _ bm)).1

theorem physical (M : CappedMinimum 29 n r d) (E : Source D Q v) :
    let c:=ticket E.id
    (c=0 ∧ hard E.id) ∨ (0<c ∧ sqDist (d (E.physical (shellId (start c))))
      (d (E.physical (shellId (start c+stride c))))≤(2*(hops c:ℝ)*r)^2):=by
  let c:=ticket E.id
  have use:=valid E.id
  simp only [Valid,E.active,ite_true] at use
  by_cases z : c=0
  · exact Or.inl ⟨z,by simpa only [c,z,ite_true] using use⟩
  rw [ite_eq_right z] at use
  have real := use
  change 0<c ∧ (if direct c then _ else _) at real
  refine Or.inr ⟨real.1,?_⟩
  change _≤(2*(hops c:ℝ)*r)^2
  by_cases once : direct c=true
  · rw [ite_eq_left once] at real
    have count : hops c=1 := by unfold hops; rw [ite_eq_left once]
    rw [count]
    simpa only [Nat.cast_one,mul_one] using physical_edge M E real.2
  · rw [ite_eq_right once] at real
    have count : hops c=2 := by unfold hops; rw [ite_eq_right once]
    have a:=physical_edge M E real.2.1
    have b:=physical_edge M E real.2.2
    have h:=B18.Classification.Eighteen.Mixed.two_rods (show 0≤2*r by linarith only [M.covering.1]) a b
    rw [count,Nat.cast_ofNat]
    convert h using 1; ring

theorem indexed (M : CappedMinimum 29 n r d) (E : Source D Q v) {idx : Id} (U : Placement (gAt idx) r)
    (t f : Bool) (a : S) (poses : ∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (v (Port.Align.shift t a j)))) :
    let c:=ticket E.id
    (c=0 ∧ hard E.id) ∨ ∃ j : S,0<c ∧ sqDist (U.center (inside j)) (U.center (inside (j+stride c)))≤(2*(hops c:ℝ)*r)^2:=by
  let c:=ticket E.id
  rcases physical M E with h|⟨positive,h⟩
  · exact Or.inl h
  · have pair : ∀ (s t : Bool) (k l i m : S),∃ j : S,
        (Port.Align.shift t l j=Port.Align.shift s k i ∧ Port.Align.shift t l (j+m)=Port.Align.shift s k (i+m)) ∨
        (Port.Align.shift t l j=Port.Align.shift s k (i+m) ∧ Port.Align.shift t l (j+m)=Port.Align.shift s k i):=by native_decide
    obtain ⟨j,z⟩:=pair E.pose.1 t E.start a (start c) (stride c)
    refine Or.inr ⟨j,positive,?_⟩
    simp only [poses,dist_orient]
    simp only [E.shell] at h
    rcases z with z|z
    · rw [z.1,z.2];exact h
    · rw [z.1,z.2,Geometry.Radial.sqDist_swap];exact h

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory.Shortcut
