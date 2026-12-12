module

public import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Turns
public import DiskCovering.N30.Lower.B18.K10.Stars.Geometry
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCorner
open Root (radius upperRadius)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B16.StarFaceGeometry
open scoped Classical
noncomputable section

variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

/-- The deep (or opposite shell) angle is charged at link vertex zero, the common
owner angle at link vertex two. Each of the four actual faces occurs once. -/
def bill (u : Fin 4→Fin D.m) (f : Fin 4→D.Face) (q : ℚ) :=
  area (f 0) upperRadius+area (f 3) upperRadius+(q:ℝ)*(angleAt (u 0) (f 0)+angleAt (u 0) (f 3))+
    (area (f 2) upperRadius+area (f 1) upperRadius-(angleAt (u 2) (f 2)+angleAt (u 2) (f 1))/2)

def turn (s : Fin D.m) (u : Fin 4→Fin D.m) (i : Fin 4) :=
  orient (D.center s) (D.center (u i)) (D.center (u (i+1)))

private theorem step (s : Fin D.m) (u : Fin 4→Fin D.m) (f : Fin 4→D.Face)
    (uniq : Function.Injective u) (away : ∀i,s≠u i) (named : ∀i,(f i).val={s,u i,u (i+1)})
    (i : Fin 4) (pos : 0<turn D s u i) : 0<turn D s u (i+1):=by
  have nodes : ∀i:Fin 4,i+1≠i ∧ i+1≠(i+1)+1 ∧ i≠(i+1)+1:=by decide
  have left := (f i).property
  have right := (f (i+1)).property
  rw [named] at left right
  have head : 0<orient (D.center (u (i+1))) (D.center s) (D.center (u i)):=by
    rw [orient_rotate,orient_rotate];exact pos
  have p1 : ({s, u i, u (i+1)} : Finset (Fin D.m)) = {u (i+1), s, u i} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have p2 : ({s, u (i+1), u ((i+1)+1)} : Finset (Fin D.m)) = {u (i+1), s, u ((i+1)+1)} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have h:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.orient_other_face D.normalizedCover (away (i+1)).symm
    (uniq.ne (nodes i).1) (away i) (uniq.ne (nodes i).2.1) (away ((i+1)+1)) (uniq.ne (nodes i).2.2)
    (p1 ▸ left) (p2 ▸ right) head
  exact h

private theorem forward (s : Fin D.m) (u : Fin 4→Fin D.m) (f : Fin 4→D.Face)
    (uniq : Function.Injective u) (away : ∀i,s≠u i) (named : ∀i,(f i).val={s,u i,u (i+1)})
    (first : 0<turn D s u 0) (q fee : ℚ) {depth : Nat} (paid : K9.Shell.Zero.B18Actual.NineZeroTurns.check q fee depth 0 6.2832=true) :
    bill D u f q≤(fee:ℝ)+1.277634:=by
  let advance:=step D s u f uniq away named
  have h1:=advance 0 first
  have h2:=advance 1 h1
  have h3:=advance 2 h2
  have turns : ∀i,0<turn D s u i:=by intro i;fin_cases i <;> first | exact first | exact h1 | exact h2 | exact h3
  have mid (i : Fin 4) : s∈(f i).val:=by rw [named];simp
  have start (i : Fin 4) : u i∈(f i).val:=by rw [named];simp
  have stop (i : Fin 4) : u (i+1)∈(f i).val:=by rw [named];simp
  have plus (i : Fin 4) : 0<orient (D.center (u i)) (D.center (u (i+1))) (D.center s):=by
    rw [orient_rotate];exact turns i
  have minus (i : Fin 4) : 0<orient (D.center (u (i+1))) (D.center s) (D.center (u i)):=by
    rw [orient_rotate,orient_rotate];exact turns i
  have a:=K9.Shell.Zero.B18Actual.NineZeroTurns.two_faces D (f 0) (f 3) (start 0) (stop 0) (mid 0) (stop 3) (mid 3) (start 3)
    (uniq.ne (by decide : (0:Fin 4)≠1)) (away 0).symm (uniq.ne (by decide : (0:Fin 4)≠3)) (away 1).symm (away 3)
    (plus 0) (minus 3) q fee paid
  have b:=K9.Shell.Zero.B18Actual.NineZeroTurns.two_faces D (f 2) (f 1) (start 2) (stop 2) (mid 2) (stop 1) (mid 1) (start 1)
    (uniq.ne (by decide : (2:Fin 4)≠3)) (away 2).symm (uniq.ne (by decide : (2:Fin 4)≠1)) (away 3).symm (away 1)
    (plus 2) (minus 1) (-0.5) 1.277634 K9.Shell.Zero.B18Actual.NineZeroTurns.outer
  have opposite : orient (D.center (u 3)) (D.center s) (D.center (u 1))=
      -orient (D.center (u 1)) (D.center s) (D.center (u 3)):=by dsimp [orient,vsub,cross];ring
  change _≤(_ : ℝ)+orient (D.center (u 3)) (D.center s) (D.center (u 1))/(2*upperRadius^2) at b
  rw [opposite,neg_div] at b
  change _≤(fee:ℝ)+orient (D.center (u 1)) (D.center s) (D.center (u 3))/(2*upperRadius^2) at a
  norm_num only [Rat.cast_neg,Rat.cast_ofScientific] at b
  dsimp only [bill]
  linarith only [a,b]

/-- Four genuine triangles with the stated vertex sets suffice in either orientation.
The diagonal through the empty receiver has zero net charge after both corner cuts. -/
theorem physical (s : Fin D.m) (u : Fin 4→Fin D.m) (f : Fin 4→D.Face)
    (uniq : Function.Injective u) (away : ∀i,s≠u i) (named : ∀i,(f i).val={s,u i,u (i+1)})
    (q fee : ℚ) {depth:Nat} (paid : K9.Shell.Zero.B18Actual.NineZeroTurns.check q fee depth 0 6.2832=true) :
    bill D u f q≤(fee:ℝ)+1.277634:=by
  have nonzero : turn D s u 3≠0:=D.normalizedCover.no_three_collinear s (u 3) (u 0)
    (away 3) (uniq.ne (by decide)) (away 0)
  rcases lt_or_gt_of_ne nonzero with neg|pos
  · let rev:=fun i:Fin 4=>-i
    let prev:=fun i:Fin 4=>-i-1
    let ur:=fun i:Fin 4=>u (rev i)
    let fr:=fun i:Fin 4=>f (prev i)
    have back (i:Fin 4) : rev (i+1)=prev i ∧ prev i+1=rev i:=by fin_cases i <;> decide
    have restored (i:Fin 4) : (fr i).val={s,ur i,ur (i+1)}:=by
      change (f (prev i)).val={s,u (rev i),u (rev (i+1))}
      rw [named,(back i).1,(back i).2,Finset.pair_comm (u (prev i)) (u (rev i))]
    have first : 0<turn D s ur 0:=by
      change 0<orient (D.center s) (D.center (u 0)) (D.center (u 3))
      rw [orient_swap];exact neg_pos.mpr neg
    have rev_inj:Function.Injective rev:=by decide
    have h:=forward D s ur fr (uniq.comp rev_inj) (fun i=>away (rev i)) restored first q fee paid
    change area (f 3) upperRadius+area (f 0) upperRadius+(q:ℝ)*(angleAt (u 0) (f 3)+angleAt (u 0) (f 0))+
      (area (f 1) upperRadius+area (f 2) upperRadius-(angleAt (u 2) (f 1)+angleAt (u 2) (f 2))/2)≤_ at h
    simpa only [bill,add_comm] using h
  · exact forward D s u f uniq away named (step D s u f uniq away named 3 pos) q fee paid

end
end DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCorner
