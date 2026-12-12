module

public import DiskCovering.N29.Lower.B16.SourceWord
public import DiskCovering.N29.Lower.B16.JointPhysical
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim cycleNext positiveOwners switchPoint)
open Geometry.Basic (sqNorm)
open DiskCovering.N29.Lower.B16.Classification.SixteenJoint (Node Owner Shell Face Leg anchor owner witness embed)
open Geometry.Basic.OrthogonalPhase
open scoped BigOperators Fin.NatCast

def node (t : Row) (f : Face) (b : Fin 3) : Node :=
  if h : f.val<16 then
    let i : O := ⟨f.val,h⟩
    if b=0 then owner i else if b=1 then owner (i+1) else DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (sector t i)
  else
    let j : S := ⟨f.val-16,by omega⟩
    if b=0 then DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell j else if b=1 then owner (headAt t j:O) else DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (j+1)

def ends (t : Row) (l : Leg) : Node×Node :=
  if h : l.val<32 then
    let i : O := ⟨l.val/2,by omega⟩
    (anchor i,owner (if l.val%2=0 then i else i+1))
  else
    let f : Face := ⟨(l.val-32)/3,by omega⟩
    (witness f,node t f ⟨(l.val-32)%3,by omega⟩)

noncomputable section

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : S→Fin n} {A : Full D Q v o} {hb : (positiveOwners d).card=16}

def q (B : BoundWord A hb) (i : O) := switchPoint D.turns (slot hb (face B.pose i))
def c (B : BoundWord A hb) (i : O) := d (ownerAt D hb (site B.pose i))
def s (B : BoundWord A hb) (j : S) := d (v (B.sh j))
def w (B : BoundWord A hb) (Y : Measured A) (f : Face) :=
  if h : f.val<16 then Y.rimWitness (slot hb (face B.pose ⟨f.val,h⟩)) else Y.shellWitness (B.atEdge ⟨f.val-16,by omega⟩)
def z (B : BoundWord A hb) (Y : Measured A) (i : Node) :=
  reflected B.pose.backwards (embed (q B) (c B) (s B) (w B Y) i)

theorem zq (B : BoundWord A hb) (Y : Measured A) (i : O) : z B Y (anchor i)=reflected B.pose.backwards (q B i) := by
  simp [z,embed,anchor,i.isLt]
theorem zo (B : BoundWord A hb) (Y : Measured A) (i : O) : z B Y (owner i)=reflected B.pose.backwards (c B i) := by
  simp [z,embed,owner,show ¬16+i.val<16 by omega,show 16+i.val<32 by omega]
theorem zs (B : BoundWord A hb) (Y : Measured A) (i : S) : z B Y (DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell i)=reflected B.pose.backwards (s B i) := by
  simp [z,embed,DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell,show ¬32+i.val<16 by omega,show ¬32+i.val<32 by omega,show 32+i.val<41 by omega]
theorem zw (B : BoundWord A hb) (Y : Measured A) (f : Face) : z B Y (witness f)=reflected B.pose.backwards (w B Y f) := by
  simp [z,embed,witness,show ¬41+f.val<16 by omega,show ¬41+f.val<32 by omega,show ¬41+f.val<41 by omega]

theorem unit (B : BoundWord A hb) (Y : Measured A) (i : O) : sqNorm (z B Y (anchor i))=1 := by
  rw [zq]
  have one := (Y.anchor (slot hb (face B.pose i))).1
  cases h : B.pose.backwards <;> simpa only [reflected,h,ite_false,ite_true,Bool.false_eq_true,reflect_norm,q] using one

theorem anchor_pair (B : BoundWord A hb) (Y : Measured A) (i : O) :
    sqDist (q B i) (c B i)≤r^2 ∧ sqDist (q B i) (c B (i+1))≤r^2 := by
  obtain ⟨_,eq,lo⟩ := Y.anchor (slot hb (face B.pose i))
  have both := And.intro lo (eq.symm.trans_le lo)
  have next : cycleNext (slot hb (face B.pose i)) = slot hb (face B.pose i+1) := slot_next hb _
  rw [next] at both
  rcases ownerEnds B.pose.start i B.pose.backwards with ⟨a,b⟩|⟨a,b⟩
  · simpa [q,c,ownerAt,show site B.pose i=face B.pose i from a,
      show site B.pose (i+1)=face B.pose i+1 from b] using both
  · simpa [q,c,ownerAt,show site B.pose i=face B.pose i+1 from a,
      show site B.pose (i+1)=face B.pose i from b] using both.symm

theorem legs (B : BoundWord A hb) (Y : Measured A) (l : Leg) :
    sqDist (z B Y (ends B.pose.row l).1) (z B Y (ends B.pose.row l).2)≤r^2 := by
  unfold ends
  split
  · rename_i h
    let i : O := ⟨l.val/2,by omega⟩
    have rod := anchor_pair B Y i
    split <;> simp only [zq,zo,reflected_distance] <;> first | exact rod.1 | exact rod.2
  · let f : Face := ⟨(l.val-32)/3,by omega⟩
    let b : Fin 3 := ⟨(l.val-32)%3,by omega⟩
    change sqDist (z B Y (witness f)) (z B Y (node B.pose.row f b))≤r^2
    rw [zw]
    have alternatives : b=0 ∨ b=1 ∨ b=2 :=
      (by decide : ∀ b : Fin 3, b=0 ∨ b=1 ∨ b=2) b
    by_cases h : f.val<16
    · let i : O := ⟨f.val,h⟩
      have rods := (Y.rimRods (slot hb (face B.pose i))).2.1
      rw [sourceRim] at rods
      simp only [node,w,dite_eq_left h]
      change sqDist (reflected B.pose.backwards (Y.rimWitness (slot hb (face B.pose i))))
        (z B Y (if b=0 then owner i else if b=1 then owner (i+1) else DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (sector B.pose.row i))) ≤ r^2
      rcases alternatives with eq|eq|eq <;> rw [eq] <;>
        simp [zo,zs,reflected_distance,c,s] <;> apply rods <;> simp
    · let j : S := ⟨f.val-16,by omega⟩
      have rods := (Y.shellRods (B.atEdge j)).2.1
      rw [sourceShell] at rods
      simp only [node,w,dite_eq_right h]
      change sqDist (reflected B.pose.backwards (Y.shellWitness (B.atEdge j)))
        (z B Y (if b=0 then DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell j else if b=1 then owner (headAt B.pose.row j:O) else DiskCovering.N29.Lower.B16.Classification.SixteenJoint.shell (j+1))) ≤ r^2
      rcases alternatives with eq|eq|eq <;> rw [eq] <;>
        simp [zo,zs,reflected_distance,c,s] <;> apply rods <;> simp

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord
