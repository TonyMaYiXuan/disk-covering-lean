module

public import DiskCovering.N17.Lower.Classification.BareRoles
public import DiskCovering.N17.Lower.Residual.RoleBounds

@[expose] public section

/-! A complete certificate language for weak B11/B13 bare collars.

The domain contains every nonnegative fan composition of B into 17-B
parts.  No upper bound on a fan, guard-distinctness condition, positive-fan
condition, or forbidden-word restriction is part of the domain.  Negative
rows are exact rational linear combinations of genuine anchor-gap and
four/six-rod inequalities on the full target graph. -/

namespace DiskCovering.N17.Lower.Classification.BareRoles
open Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.DirectCertificate

def graph (p : Parameter) : Residual.Roles.Graph where
  sourceId := "N17 complete weak bare collar"
  n := 49
  b := p.b
  faces := (faces p).toArray.map List.toArray
  edges := rods p.b (faces p)
  originNodes := []

def compositions : Nat → Nat → List (List Nat)
  | total,0 => if total=0 then [[]] else []
  | total,n+1 => (List.range (total+1)).flatMap (fun k =>
      (compositions (total-k) n).map (k :: ·))

theorem mem_compositions (w : List Nat) (n total : Nat)
    (hlen : w.length=n) (hsum : w.sum=total) : w∈compositions total n := by
  induction w generalizing n total with
  | nil =>
      have hn : n=0 := by simpa only [List.length_nil] using hlen.symm
      have ht : total=0 := by simpa only [List.sum_nil] using hsum.symm
      subst n
      subst total
      simp [compositions]
  | cons k w ih =>
      cases n with
      | zero => simp at hlen
      | succ n =>
          have hw : w.length=n := by simpa using hlen
          have hs : k+w.sum=total := by simpa only [List.sum_cons] using hsum
          apply List.mem_flatMap.mpr
          refine ⟨k,List.mem_range.mpr (by omega),?_⟩
          apply List.mem_map.mpr
          exact ⟨w,ih n (total-k) hw (by omega),rfl⟩

def weakDomain : List Parameter :=
  (List.range 4).flatMap (fun c => (compositions 11 6).map (fun w => ⟨11,c,w⟩)) ++
    (compositions 13 4).map (fun w => ⟨13,0,w⟩)

theorem weakDomain_complete (p : Parameter)
    (hb : p.b=11 ∨ p.b=13)
    (hcore : if p.b=11 then p.core<4 else p.core=0)
    (hlen : p.fan.length=17-p.b) (hsum : p.fan.sum=p.b) : p∈weakDomain := by
  rcases p with ⟨b,c,w⟩
  rcases hb with rfl | rfl
  · apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨c,List.mem_range.mpr (by simpa using hcore),?_⟩
    apply List.mem_map.mpr
    exact ⟨w,mem_compositions w 6 11 (by simpa using hlen) hsum,rfl⟩
  · have hc : c=0 := by simpa using hcore
    subst c
    apply List.mem_append.mpr
    right
    apply List.mem_map.mpr
    exact ⟨w,mem_compositions w 4 13 (by simpa using hlen) hsum,rfl⟩

end BareRoles

namespace WeakBareCertificate
open Geometry.Basic (length)

open DiskCovering.N17.Lower.Classification.BareRoles Residual.Roles

structure Negative where
  atoms : Array Atom
  bound : BoundRecord

def Negative.check (c : Negative) (p : Parameter) : Bool :=
  c.bound.check (graph p) c.atoms &&
    decide ((∀ j : Fin p.b,c.bound.coefficient j=0) ∧ c.bound.rhs<0)

theorem Negative.excludes (p : Parameter) (c : Negative) (hc : c.check p=true)
    (X : PhysicalRealization (graph p)) : False := by
  have hh : c.bound.check (graph p) c.atoms=true ∧
      (∀ j : Fin p.b,c.bound.coefficient j=0) ∧ c.bound.rhs<0 := by
    simpa only [Negative.check,Bool.and_eq_true,decide_eq_true_eq] using hc
  have h := c.bound.sound (graph p) c.atoms hh.1 X
  have hzero : linear c.bound.coefficient X.gap=0 := by
    unfold linear
    apply Finset.sum_eq_zero
    intro j _
    have hj : c.bound.coefficient j = 0 := hh.2.1 j
    simp only [hj, Rat.cast_zero, zero_mul]
  rw [hzero] at h
  have hn : (c.bound.rhs : ℝ)<0 := by exact_mod_cast hh.2.2
  exact (not_le_of_gt hn) h

structure ScalarSeed where
  b : Nat
  fan : List Nat

/-- The residual scalar obligations after the single uniform rod check.
Eight B11 seeds contain neighboring fans of length three; the remaining
B11 seed is the exceptional separated word.  B13 has one five-fan seed. -/
def scalarSeeds : Array ScalarSeed := #[
  ⟨11,[0,1,2,2,3,3]⟩, ⟨11,[0,1,2,3,3,2]⟩,
  ⟨11,[0,1,3,3,2,2]⟩, ⟨11,[0,2,1,2,3,3]⟩,
  ⟨11,[0,2,1,3,3,2]⟩, ⟨11,[0,2,2,1,3,3]⟩,
  ⟨11,[0,3,1,2,2,3]⟩, ⟨11,[1,1,1,2,3,3]⟩,
  ⟨11,[1,1,2,1,3,3]⟩, ⟨13,[2,3,5,3]⟩]

def scalarCheck (p : Parameter) (seed shift : Nat) (reflected : Bool) : Bool :=
  match scalarSeeds[seed]? with
  | none => false
  | some s => decide (s.b=p.b ∧ shift<s.fan.length ∧
      p.fan=rotateWord (if reflected then s.fan.reverse else s.fan) shift)

inductive Route where
  | negative (certificate : Negative)
  | role
  | scalar (seed shift : Nat) (reflected : Bool)

structure Row where
  parameter : Parameter
  route : Route

def checkRoute (p : Parameter) : Route → Bool
  | .negative c => c.check p
  | .role => decide (p∈DiskCovering.N17.Lower.Classification.BareRoles.domain)
  | .scalar seed shift reflected => scalarCheck p seed shift reflected

def check (rows : List Row) : Bool :=
  decide (rows.map Row.parameter=weakDomain) &&
    rows.all (fun row => checkRoute row.parameter row.route)

theorem check_sound (rows : List Row) (h : check rows=true) (p : Parameter)
    (hp : p∈weakDomain) :
    ∃ row∈rows,row.parameter=p ∧ checkRoute p row.route=true := by
  have hh : rows.map Row.parameter=weakDomain ∧
      rows.all (fun row => checkRoute row.parameter row.route)=true := by
    simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using h
  have hm : p∈rows.map Row.parameter := by rw [hh.1]; exact hp
  obtain ⟨row,hr,hp'⟩ := List.mem_map.mp hm
  refine ⟨row,hr,hp',?_⟩
  simpa only [hp'] using List.all_eq_true.mp hh.2 row hr

end WeakBareCertificate
end DiskCovering.N17.Lower.Classification
