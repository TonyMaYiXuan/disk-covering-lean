module

public import DiskCovering.N20.Lower.Residual.RawData
public import DiskCovering.N20.Lower.Residual.Domain
public import DiskCovering.N20.Lower.Residual.ForceCertificate

@[expose] public section

/-!
Pure reconstruction of the supplied cycle-coordinate integer forces.

This is a certificate *constructor*, not a trusted verifier.  Its output is
always fed to `ForceCertificate.check`, `rodsCheck` and `arcCheck`; in
particular neither the spanning-tree algorithm nor the constants in the
60-decimal trigonometric constructor are semantic assumptions.  The latter
constants reproduce the supplied certificate normals, while the independent
25-term `RationalTrig` endpoint checker proves their actual arc meaning.
-/

namespace DiskCovering.N20.Lower.Residual.Forest

namespace ForceBuilder

def QA : ℤ := 10^15
def QB : ℤ := 10^18
def scale : ℤ := 10^60

structure ScaledInterval where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq

def ceilDiv (a b : ℤ) : ℤ := -((-a)/b)
def floorRat (q : ℚ) : ℤ := ⌊q⌋
def ceilRat (q : ℚ) : ℤ := -⌊-q⌋

def negI (a : ScaledInterval) : ScaledInterval := ⟨-a.hi,-a.lo⟩
def addI (a b : ScaledInterval) : ScaledInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def mulI (a b : ScaledInterval) : ScaledInterval :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) / scale,
   ceilDiv (max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))) scale⟩
def squareI (a : ScaledInterval) : ScaledInterval :=
  ⟨(if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min (a.lo*a.lo) (a.hi*a.hi))/scale,
   ceilDiv (max (a.lo*a.lo) (a.hi*a.hi)) scale⟩
def divI (a : ScaledInterval) (b : ℤ) : ScaledInterval :=
  ⟨a.lo/b,ceilDiv a.hi b⟩

def piLower : ℤ := 3141592653589793238462643383279502884197169399375105820974944
def piUpper : ℤ := 3141592653589793238462643383279502884197169399375105820974945

def sincosTurn (turn : ℚ) : ScaledInterval × ScaledInterval := Id.run do
  let u := turn - (floorRat turn : ℚ)
  let k := floorRat (4*u+1/2)
  let v := u-(k : ℚ)/4
  let a := 2*(piLower : ℚ)*v
  let b := 2*(piUpper : ℚ)*v
  let x : ScaledInterval := ⟨floorRat (min a b),ceilRat (max a b)⟩
  let x2 := squareI x
  let mut tc : ScaledInterval := ⟨scale,scale⟩
  let mut ts := x
  let mut co := tc
  let mut si := ts
  for j in List.range 19 do
    let t := j+1
    tc := negI (divI (mulI tc x2) (((2*t-1)*(2*t) : ℕ) : ℤ))
    ts := negI (divI (mulI ts x2) (((2*t)*(2*t+1) : ℕ) : ℤ))
    co := addI co tc
    si := addI si ts
  let err := ceilDiv scale (Nat.factorial 40 : ℤ)
  co := ⟨co.lo-err,co.hi+err⟩
  si := ⟨si.lo-err,si.hi+err⟩
  match (k % 4).toNat with
  | 0 => return (co,si)
  | 1 => return (negI si,co)
  | 2 => return (negI co,negI si)
  | _ => return (si,negI co)

def nearInt (q : ℚ) : ℤ := floorRat (q+1/2)

def arcHalfPlane (lo hi : ℚ) : IntPoint × ℤ :=
  let z := sincosTurn ((lo+hi)/2)
  let a : IntPoint :=
    ⟨nearInt ((((z.1.lo+z.1.hi)*QA : ℤ) : ℚ) / (2*(scale : ℚ))),
     nearInt ((((z.2.lo+z.2.hi)*QA : ℤ) : ℚ) / (2*(scale : ℚ)))⟩
  let width := (sincosTurn ((hi-lo)/2)).1
  let offset := ((width.lo-2*(scale/QA))*QB)/scale
  (a,offset)

def ceilSqrt (n : ℕ) : ℕ :=
  let q := Nat.sqrt n
  if q*q = n then q else q+1

def addPoint (a b : IntPoint) : IntPoint := ⟨a.x+b.x,a.y+b.y⟩
def subPoint (a b : IntPoint) : IntPoint := ⟨a.x-b.x,a.y-b.y⟩
def scalePoint (a : ℤ) (p : IntPoint) : IntPoint := ⟨a*p.x,a*p.y⟩

def edges (row : RawRecord) : Array (ℕ × ℕ) :=
  ((List.range row.boundary).map (fun i => (i,row.boundary+i)) ++
   (List.range row.boundary).map
      (fun i => (i,row.boundary+(i+1)%row.boundary)) ++
   ((List.range row.faces.size).flatMap (fun k =>
      let f := row.faces[k]!
      [(row.boundary+20+k,row.boundary+f.1),
       (row.boundary+20+k,row.boundary+f.2.1),
       (row.boundary+20+k,row.boundary+f.2.2)]))).toArray

structure SpanningTree where
  parent : Array (ℕ × ℕ)
  order : Array ℕ
  chords : Array ℕ
  deriving Repr, DecidableEq

def spanningTree (ed : Array (ℕ × ℕ)) : Option SpanningTree := Id.run do
  if !(ed.all (fun (u,v) => decide (u < 58 ∧ v < 58 ∧ u ≠ v))) then return none
  let mut seen := (Array.replicate 58 false).set! 0 true
  let mut parent := Array.replicate 58 (58,ed.size)
  let mut used := Array.replicate ed.size false
  let mut order := #[0]
  for index in List.range 58 do
    match order[index]? with
    | none => pure ()
    | some u =>
      for k in List.range ed.size do
        let e := ed[k]!
        if e.1 = u ∨ e.2 = u then
          let v := if e.1 = u then e.2 else e.1
          if !seen[v]! then
            seen := seen.set! v true
            parent := parent.set! v (u,k)
            used := used.set! k true
            order := order.push v
  if order.size ≠ 58 then return none
  let chords := ((List.range ed.size).filter (fun k => !used[k]!)).toArray
  return some ⟨parent,order,chords⟩

/-- The reconstructed full force vector is checked independently downstream;
no proof of the reconstruction algorithm is needed for its soundness. -/
def build {n : ℕ} (ed : Array (ℕ × ℕ)) (cert : CycleCertificate)
    (box : AngleBox n) : Option ForceCertificate := do
  if ¬ (0 < cert.q ∧ cert.q ≤ 10^18 ∧ cert.lambda.size = n ∧
      cert.beta.size = 2*n ∧ 12 ≤ n+1 ∧ n+1 ≤ 14) then none else do
    let tree ← spanningTree ed
    if cert.cycle.size ≠ 2*tree.chords.size then none else do
      let caps := (List.ofFn (fun i : Fin n => arcHalfPlane (box i).lo (box i).hi)).toArray
      let result := Id.run do
        let zero : IntPoint := ⟨0,0⟩
        let mut balance := Array.replicate 58 zero
        let mut flow := Array.replicate ed.size zero
        for i in List.range n do
          let a := caps[i]!.1
          let lam : ℤ := cert.lambda[i]!
          let beta : IntPoint := ⟨cert.beta[2*i]!,cert.beta[2*i+1]!⟩
          let f := subPoint (scalePoint lam a) (scalePoint QA beta)
          balance := balance.set! (i+1) f
          balance := balance.set! 0 (subPoint balance[0]! f)
        for j in List.range tree.chords.size do
          let k := tree.chords[j]!
          let e := ed[k]!
          let f : IntPoint := ⟨cert.cycle[2*j]!*QA,cert.cycle[2*j+1]!*QA⟩
          flow := flow.set! k f
          balance := balance.set! e.1 (subPoint balance[e.1]! f)
          balance := balance.set! e.2 (addPoint balance[e.2]! f)
        for index in ((List.range tree.order.size).drop 1).reverse do
          let v := tree.order[index]!
          let (u,k) := tree.parent[v]!
          let f := balance[v]!
          flow := flow.set! k (if ed[k]!.1 = v then f else scalePoint (-1) f)
          balance := balance.set! u (addPoint balance[u]! f)
          balance := balance.set! v zero
        let rods := (List.range ed.size).map (fun k =>
          let e := ed[k]!
          let f := flow[k]!
          RodForce.mk e.1 e.2 f (ceilSqrt f.sq.toNat))
        let outCaps := (List.range n).map (fun i =>
          let beta : IntPoint := ⟨cert.beta[2*i]!*QA,cert.beta[2*i+1]!*QA⟩
          Cap.mk (cert.lambda[i]! * QA.toNat) caps[i]!.1 caps[i]!.2
            (ceilSqrt beta.sq.toNat * QA.toNat))
        return DiskCovering.N20.Lower.Residual.Forest.ForceCertificate.mk (n+1) rods outCaps
      return result

end ForceBuilder
end DiskCovering.N20.Lower.Residual.Forest
