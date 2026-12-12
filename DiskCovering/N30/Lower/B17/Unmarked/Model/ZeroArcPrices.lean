module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroCircleCredit
public import DiskCovering.Geometry.Circle.RationalArcSupport

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroArcPrices
open DiskCovering.Geometry.Basic (cross dot sqDist_eq sqNorm)
open DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles Leaves.K9.LeafNineTariff Energy.Schur.Exact.HermitianSchur Exact.Root.IntegerDifferenceClosure
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Fin.NatCast
abbrev Table := Array (Array Int)

structure Cut where
  start : Fin 17
  finish : Fin 17
  tick : Int

def refine (m : Table) (t : Cut) (upper : Bool) : Table :=
  let w:=t.tick-seam t.start t.finish*DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale
  let (a,b,h):=match upper with | true=>(t.start,t.finish,w) | false=>(t.finish,t.start,-w)
  closeFrom 17 DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale (matrixOfFn (B:=17) fun i j=>
    let v:=matrixGet DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale m i j
    if i=a ∧ j=b then min v h else v)

noncomputable def Bounds (m : Table) (x : Fin 17→ℝ) : Prop :=
  ∀i j,(x j-x i)*1000000≤(matrixGet DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale m i j:ℝ)

theorem closing {m : Table} {x : Fin 17→ℝ} (old : Bounds m x) : Bounds (closeFrom 17 DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale m) x:=by
  let y (i : Nat):=x (i:Fin 17)*1000000
  have atFin (i : Fin 17) : y i.val=x i*1000000:=by
    have eq:(i.val:Fin 17)=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
    dsimp only [y]; rw [eq]
  have step:=closeFrom_sound (B:=17) DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale m y (fun i j=>by rw [atFin,atFin];linarith only [old i j])
  intro i j
  have h:=step i j
  rw [atFin,atFin] at h;linarith only [h]

theorem either {m : Table} {x : Fin 17→ℝ} (old : Bounds m x) (t : Cut) :
    Bounds (refine m t true) x ∨ Bounds (refine m t false) x:=by
  let w:=t.tick-seam t.start t.finish*DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale
  by_cases h:(x t.finish-x t.start)*1000000≤(w:ℝ)
  · left;unfold refine;apply closing;intro i j
    rw [matrixOfFn_get];dsimp only
    split
    next yes=>obtain ⟨rfl,rfl⟩:=yes;dsimp only [w] at h;push_cast at h ⊢;exact le_min (old _ _) h
    next _=>exact old i j
  · right;unfold refine;apply closing;intro i j
    rw [matrixOfFn_get];dsimp only
    split
    next yes=>
      obtain ⟨rfl,rfl⟩:=yes;dsimp only [w] at h;push_cast at h ⊢
      exact le_min (old _ _) (by linarith only [le_of_not_ge h])
    next _=>exact old i j

structure Price where
  i : Fin 17
  j : Fin 17
  support : DiskCovering.Geometry.Circle.RationalArcSupport.Certificate
  multiplier : Nat
  first : Bool

def low (m : Table) (i j : Fin 17) : ℚ:=
  (seam i j:ℚ)-(matrixGet DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale m j i:ℚ)/1000000
def high (m : Table) (i j : Fin 17) : ℚ:=
  (seam i j:ℚ)+(matrixGet DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles.scale m i j:ℚ)/1000000

def Price.check (m : Table) (p : Price) :=
  DiskCovering.Geometry.Circle.RationalArcSupport.check p.support && decide
    (p.support.midpoint-p.support.halfwidth≤low m p.i p.j ∧ high m p.i p.j≤p.support.midpoint+p.support.halfwidth)

def Price.atoms (p : Price) : Terms 88:=
  let b:=p.support
  let i:=node p.i.val;let j:=node p.j.val
  let shift:=if p.first then b.offset-1 else 1-b.offset
  [(b.offset-b.normalX+shift,.norm i),(b.offset-b.normalX-shift,.norm j),
    (b.normalX,.rod i j),(-2*b.normalY,.cross i j)]

def Price.row (p : Price) : Classification.UnifiedKernels.HermitianBudget.Row 88:=⟨p.atoms,(p.multiplier:ℚ)/1024,0,0,false⟩

theorem Price.sound (p : Price) (m : Table) (x : Fin 17→ℝ) (z : Fin 88→Point) (bound : Bounds m x)
    (pins : ∀i,z (node i.val)=boundaryPoint (x i)) (ok : p.check m=true) :
    Classification.UnifiedKernels.HermitianBudget.Realizes U z p.row:=by
  obtain ⟨accepted,grid⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨lower,upper⟩:=of_decide_eq_true grid
  let i:=p.i;let j:=p.j;let C:=p.support
  let t:=x j-x i+(seam i j:ℝ)
  have inside : |t-(C.midpoint:ℝ)|≤(C.halfwidth:ℝ):=by
    have lowB:=bound j i;have highB:=bound i j
    have lo : (C.midpoint:ℝ)-C.halfwidth≤(low m i j:ℝ):=by exact_mod_cast lower
    have hi : (high m i j:ℝ)≤(C.midpoint:ℝ)+C.halfwidth:=by exact_mod_cast upper
    dsimp only [low,high] at lo hi
    push_cast at lo hi
    dsimp only [t]
    exact abs_le.mpr ⟨by linarith only [lo,lowB],by linarith only [hi,highB]⟩
  have got:=DiskCovering.Geometry.Circle.RationalArcSupport.sound C accepted t inside
  have per : boundaryPoint t=boundaryPoint (x j-x i):=by
    unfold t seam;split <;> simp [boundaryPoint_period_one]
  rw [per] at got
  have dt : dot (z (node i.val)) (z (node j.val))=Real.cos (2*Real.pi*(x j-x i)):=by
    rw [pins,pins,boundaryPoint_dot,show 2*Real.pi*(x i-x j)= -(2*Real.pi*(x j-x i)) by ring,Real.cos_neg]
  have cr : cross (z (node i.val)) (z (node j.val))=Real.sin (2*Real.pi*(x j-x i)):=by
    rw [pins,pins];dsimp [cross,boundaryPoint];rw [mul_sub,Real.sin_sub];ring
  have unit (k : Fin 17):sqNorm (z (node k.val))=1:=by rw [pins,boundaryPoint_sqNorm]
  constructor
  · change eval z p.atoms≤((0+0*U^2:ℚ):ℝ)
    change (C.offset:ℝ)≤(C.normalX:ℝ)*Real.cos (2*Real.pi*(x j-x i))+
      (C.normalY:ℝ)*Real.sin (2*Real.pi*(x j-x i)) at got
    simp only [Price.atoms,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,sqDist_eq,unit]
    dsimp only [i,j,C] at cr dt got
    rw [cr,dt]
    cases p.first <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> push_cast <;>
      nlinarith only [got]
  · intro e;cases e

end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroArcPrices
