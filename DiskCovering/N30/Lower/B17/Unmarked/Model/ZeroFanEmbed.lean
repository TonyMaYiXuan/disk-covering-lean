module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanFrame
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanFrame

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanEmbed
open Root (radius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover sqDist_swap)
open DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanFrame DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Fin.NatCast
variable {k : Nat} [NeZero k]

structure Axis (k : Nat) where
  start : Fin k
  back : Bool

def shellIndex (A : Axis k) (j : Nat) : Fin k := if A.back then A.start-(j:Fin k) else A.start+(j:Fin k)
def offset (v : List Nat) (A : Axis k) : Fin 17:=((v.take (A.start.val+(if A.back then 1 else 0))).sum:Fin 17)
def first (v : List Nat) (A : Axis k) : Fin 17:=if A.back then offset v A else offset v A-1
def addr (S : Source) (v : List Nat) (A : Axis k) (w : Window) (j : Nat):Nat:=
  let h:=w.h
  let a:=first v A
  let rim:=2*h+1
  let joint:=rim+w.widths.length
  if j≤h then (pos a A.back j).val
  else if j<rim then 17+(pos (offset v A) A.back (j-(h+1))).val
  else if j<joint then 34+(shellIndex A (j-rim)).val
  else if j<joint+(h-1) then S.witnessStart+k+(pos a A.back (j-joint+1)).val
  else S.witnessStart+(shellIndex A (j-(joint+(h-1))+(if A.back then 1 else 0))).val

def realItem (S : Source) (v : List Nat) (A : Axis k) (w : Window) : Observation→Bool
  | .leg i j=>
    let n:=addr S v A w
    decide (i<48 ∧ j<48 ∧ ((n i,n j)∈S.edges ∨ (n j,n i)∈S.edges))
  | .equal i j b=>
    let n:=addr S v A w
    decide (i<48 ∧ j<48 ∧ b<48) && equalAt S (n i) (n j) (n b)
  | _=>true
def fits (S : Source) (v : List Nat) (A : Axis k) (w : Window):Bool:=
  decide (w.h<17) && w.data.all (fun o=>realItem S v A w o.1)
def spells (v : List Nat) (A : Axis k) (w : Window):Bool:=
  w.widths.zipIdx.all fun (d,i)=>v.getD (shellIndex A i).val 4==d

private theorem undo : ∀i : Fin 48,47-(id48 i.val).val=i.val:=by decide

noncomputable section
variable {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hb : D.B=17) {S : Source} (C : Chart D hb S)
def localPoint (v : List Nat) (A : Axis k) (w : Window) (i : Fin 48):Point :=
  Leaves.K9.LeafNineMount.mirror A.back (point D hb C (node (addr S v A w (47-i.val))))

theorem site (v : List Nat) (A : Axis k) (w : Window) (j : Nat) (jh:j<48) :
    localPoint D hb C v A w (id48 j)=Leaves.K9.LeafNineMount.mirror A.back (point D hb C (node (addr S v A w j))):=by
  unfold localPoint;rw [undo ⟨j,jh⟩]

theorem occurrence (v : List Nat) (w : Window) (A : Axis k)
    (check : DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.check w=true) (phys:fits S v A w=true) (radius : D.rho≤(U:ℝ))
    (x : Fin 17→ℝ) (pins:∀j,point D hb C (node j.val)=boundaryPoint (x j))
    (posG:∀i,0≤gaps x i) (capG:∀i,gaps x i≤(DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.cap:ℝ)) :
    let t:=pair (first v A) A.back w.h
    x t.2-x t.1+(seam t.1 t.2:ℝ)≤w.high →
      x t.2-x t.1+(seam t.1 t.2:ℝ)<w.low:=by
  dsimp only
  obtain ⟨short0,observations⟩:=Bool.and_eq_true_iff.mp phys
  have short:w.h<17:=of_decide_eq_true short0
  let s:=first v A
  let y:=lifted x s A.back
  let z:=localPoint D hb C v A w
  have endpoints: y w.h-y 0=x (pair s A.back w.h).2-x (pair s A.back w.h).1+seam (pair s A.back w.h).1 (pair s A.back w.h).2:=
    interval x s A.back w.h
  rw [←endpoints]
  apply DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow.sound w check y z
  · intro j jh
    rw [show z (id48 j)=_ from site D hb C v A w j (by omega)]
    simp only [addr,ite_eq_left jh,pins]
    exact boundary x s A.back j
  · intro j jh
    rw [show y (j+1)-y j=gaps x (edge s A.back j) from increment x s A.back j (by omega)]
    exact ⟨posG _,capG _⟩
  · rintro ⟨o,p⟩ mem
    have ok:=List.all_eq_true.mp observations _ mem
    cases o with
    | leg i j=>
      obtain ⟨il,jl,e⟩:=of_decide_eq_true ok
      change sqDist (z (id48 i)) (z (id48 j))≤_
      rw [show z (id48 i)=_ from site D hb C v A w i il,show z (id48 j)=_ from site D hb C v A w j jl,dist_mirror]
      rcases e with f|f
      · have h:=rods D hb C radius f;dsimp only at h;exact h
      · rw [sqDist_swap];have h:=rods D hb C radius f;dsimp only at h;exact h
    | equal i j b=>
      obtain ⟨sz,same⟩:=Bool.and_eq_true_iff.mp ok
      obtain ⟨il,jl,bl⟩:=of_decide_eq_true sz
      change sqDist (z (id48 i)) (z (id48 j))=sqDist (z (id48 i)) (z (id48 b))
      rw [show z (id48 i)=_ from site D hb C v A w i il,show z (id48 j)=_ from site D hb C v A w j jl,
        show z (id48 b)=_ from site D hb C v A w b bl,dist_mirror,dist_mirror]
      exact equal_original D hb C _ _ _ same
    | pin i=>trivial
    | arc i j c=>trivial

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanEmbed
