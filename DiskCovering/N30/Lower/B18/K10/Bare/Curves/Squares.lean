module

public import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Line
public import DiskCovering.Energy.Schur.HermitianSchur
meta import DiskCovering.N30.Lower.B18.Four.Circle
meta import DiskCovering.N30.Lower.B18.K10.Bare.Curves.Line

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveSquares
open DiskCovering.Geometry.Basic (sqNorm)
open Energy.Schur.Exact.HermitianSchur Planar.Phases.B18Actual.PhaseBounds Four.B18Actual.FourCircle Four.B18Actual.FourPrice
open scoped BigOperators

def node (u : Fin 18) : Fin 17:=Fin.ofNat 17 (u.val-1)
def atom (a : Chord) : Atom 17:=
  let i:=src a.val
  let j:=dst a.val
  if i=0 then .norm (node j) else if j=0 then .norm (node i) else .rod (node i) (node j)
def terms (q : Chord→ℚ) : Terms 17:=List.ofFn (fun a=>(q a,atom a))
private theorem back : ∀i : Fin 18,i≠0→(node i).succ=i:=by native_decide
private theorem different : ∀a : Chord,src a.val≠dst a.val:=by native_decide

noncomputable section
theorem shift (q : Chord→ℚ) (ok : check (terms q)=true) (v : Fin 18→ℝ) :
    0≤∑a : Chord,(q a:ℝ)*(v (dst a.val)-v (src a.val))^2:=by
  let z : Fin 17→Point:=fun i=>(v i.succ-v 0,0)
  have single (a : Chord) : (atom a).eval z=(v (dst a.val)-v (src a.val))^2:=by
    let i:=src a.val
    let j:=dst a.val
    have ne:i≠j:=different a
    change (if i=0 then Atom.norm (node j) else if j=0 then Atom.norm (node i) else Atom.rod (node i) (node j)).eval z=_
    by_cases l:i=0
    · have r:j≠0:=by intro h;exact ne (l.trans h.symm)
      change _=(v j-v i)^2
      simp [l,Energy.Schur.Exact.HermitianSchur.Atom.eval,z,back j r,sqNorm]
    · by_cases r:j=0
      · change _=(v j-v i)^2
        simp [l,r,Energy.Schur.Exact.HermitianSchur.Atom.eval,z,back i l,sqNorm]
        ring
      · change _=(v j-v i)^2
        simp [l,r,Energy.Schur.Exact.HermitianSchur.Atom.eval,z,back i l,back j r,sqDist]
        ring
  have join (is : List Chord) :
      eval z (is.map (fun a=>(q a,atom a)))=(is.map (fun a=>(q a:ℝ)*(v (dst a.val)-v (src a.val))^2)).sum:=by
    induction is with
    | nil=>rfl
    | cons i is ih=>simp only [List.map_cons,List.sum_cons,eval,ih,single]
  have pos:=check_sound (terms q) ok z
  rw [terms,List.ofFn_eq_map,join,←List.ofFn_eq_map,List.sum_ofFn] at pos
  exact pos

/-- The clockwise seam is the same for the reference and measured phases,
including chords that cross the original anchor zero. -/
theorem phases (q : Chord→ℚ) (ok : check (terms q)=true) (x ref : Fin 18→ℝ) :
    0≤∑a : Chord,(q a:ℝ)*(2*Real.pi*(time x a-time ref a))^2:=by
  have eq (a : Chord) :
      2*Real.pi*(time x a-time ref a)=
      2*Real.pi*(x (dst a.val)-ref (dst a.val))-2*Real.pi*(x (src a.val)-ref (src a.val)):=by
    simp only [time,arc_gap];ring
  simp_rw [eq]
  exact shift q ok (fun i=>2*Real.pi*(x i-ref i))
end
end DiskCovering.N30.Lower.B18.K10.Bare.Curves.B18Actual.TenBareCurveSquares
