module

public import DiskCovering.N26.Lower.B16.K9.WindingLinear
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear
open DiskCovering.N26.Lower.Residual (endpoints price)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns DiskCovering.N26.Lower.Classification Classification.ActualCentral Energy.SupportCapacity
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators

/-- Each actual equal-support class has its own representative shell edge. -/
structure Role where
  spokes : Fin 512
  owners : Vector Shell 9

def Role.rep (r : Role) (i : Shell) := r.owners.get i
def Role.reps (r : Role) := (List.finRange 9).filter fun i => decide (r.rep i=i)

def Role.fits {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (r : Role)
    (A : Frame D.center D.rho D.boundary) (s9 : A.rim.size=9) : Prop :=
  r.spokes=neighborMask (actualFaces A s9) ∧
  (∀i,owner A s9 (r.rep i)=owner A s9 i) ∧
  ∀ i∈r.reps,∀ j∈r.reps,owner A s9 i=owner A s9 j → i=j

inductive RowKind where | half | run | middle | chord | endpoints | totalShare
  deriving Inhabited, DecidableEq

structure RowDesc where
  rowKind : RowKind
  i : Shell
  span : Shell
  left : Bool
  right : Bool
  negative : Bool
  line : Fin 8

def RowDesc.kind (d : RowDesc) : BasicKind := match d.rowKind with
  | .half => .F | .run => .G | .middle => .D | .chord => .H | .endpoints => .C | .totalShare => .F

def lineFor (kind : BasicKind) (k : Fin 8) : Energy.SupportCapacity.TangentCertificate.Certificate :=
  match kind with
  | .F => Classification.SupportTangents.linesF k
  | .G => Classification.SupportTangents.linesG k
  | .D => Classification.SupportTangents.linesD k
  | .C => Classification.SupportTangents.linesC k
  | .H => Classification.SupportTangents.linesH k

def RowDesc.angle (d : RowDesc) : Lin := match d.rowKind with
  | .half => hVar d.i d.left
  | .run | .chord => path d.i d.span.val
  | .middle => witnesses d.i d.span.val false true
  | .endpoints => witnesses d.i d.span.val d.left d.right
  | .totalShare => .zero

def RowDesc.arcTerms (d : RowDesc) (r : Role) : Lin :=
  let a := fun i => aVar (r.rep i)
  match d.rowKind with
  | .totalShare => sum (r.reps.map aVar)
  | .half | .run | .middle => a d.i
  | .chord | .endpoints => .scale (1/2) (.plus (a (endFace d.i d.left)) (a (endFace (walk d.i d.span.val) d.right)))

def RowDesc.lhs (d : RowDesc) (r : Role) : Lin :=
  match d.rowKind with
  | .totalShare => .scale (-1) (d.arcTerms r)
  | _ =>
    let div : ℚ := if d.rowKind=.half then 2 else 1
    .plus (.scale (if d.negative then -1 else 1) d.angle)
      (.scale ((lineFor d.kind d.line).price/div) (d.arcTerms r))

def RowDesc.rhs (d : RowDesc) (r : Role) : ℚ := match d.rowKind with
  | .totalShare => (16-(r.reps.length:ℚ))*Classification.SupportTangents.arcCap-1
  | _ => (lineFor d.kind d.line).intercept/(if d.rowKind=.half then 2 else 1)

def RowDesc.allowed (d : RowDesc) (r : Role) : Bool := match d.rowKind with
  | .half | .totalShare => true
  | .run | .middle => decide (0<d.span.val) && (List.range d.span.val).all (fun k => r.rep (walk d.i k)==r.rep d.i)
  | .chord | .endpoints => gap r.spokes d.i d.span.val

structure Packet where
  role : Role
  rows : List (RowDesc × Nat)

def Packet.expression (p : Packet) :=
  sum (p.rows.map fun q => Lin.scale ((q.2:ℚ)/1000000) (q.1.lhs p.role))

def Packet.cost (p : Packet) :=
  (p.rows.map fun q => ((q.2:ℚ)/1000000)*q.1.rhs p.role).sum

def correction (x : V) (d : ℚ) :=
  if x.val<18 then |d|/12 else max 0 d*Classification.SupportTangents.arcCap

def Packet.check (p : Packet) : Bool :=
  p.rows.all (fun q => q.1.allowed p.role) && decide (p.cost+
    ∑ i,correction i (allTurns.vector i-p.expression.vector i)<1)

theorem weighted_sound (r : Role) (x : V → ℝ) (qs : List (RowDesc × Nat))
    (valid : ∀q∈qs,q.1.allowed r=true → (q.1.lhs r).value x≤(q.1.rhs r:ℝ))
    (ok : qs.all (fun q => q.1.allowed r)=true) :
    (Packet.expression ⟨r,qs⟩).value x≤(Packet.cost ⟨r,qs⟩:ℝ) := by
  induction qs with
  | nil => simp [Packet.expression,Packet.cost,sum,Lin.value]
  | cons q qs ih =>
    have flags := Bool.and_eq_true_iff.mp ok
    have paid := valid q (by simp) flags.1
    have tail := ih (fun v hv => valid _ (List.mem_cons_of_mem q hv)) flags.2
    have mul := mul_le_mul_of_nonneg_left paid (by positivity : 0≤(((q.2:ℚ)/1000000:ℚ):ℝ))
    simp only [Packet.expression,Packet.cost,List.map_cons, sum,List.foldr_cons,Lin.value,
      List.sum_cons,Rat.cast_add,Rat.cast_mul] at tail ⊢
    linarith only [mul,tail]

end DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear
