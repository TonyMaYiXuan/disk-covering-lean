module

public import DiskCovering.N23.Lower.Residual.R2.SingleCapModel

@[expose] public section

/-! The two orientations of the actual cap and one fan window.
These finite identities name seven original rim positions only. -/
namespace DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel

def role (adjacent rev : Bool) (i : Fin 7) : Fin 7 :=
  let j : Fin 7 := if adjacent then ![6,0,1,2,5,3,4] i else ![6,0,1,5,2,3,4] i
  if rev then ⟨6-j.val,by omega⟩ else j

def focus (rev : Bool) : Fin 7 := if rev then 6 else 1
def other (rev : Bool) : Fin 7 := if rev then 5 else 2
def start (rev : Bool) : Fin 7 := if rev then 5 else 1
def lastRole (adjacent : Bool) : ℕ := if adjacent then 3 else 2
def outside (adjacent : Bool) : Finset (Fin 7) :=
  Finset.univ.filter (fun i=>lastRole adjacent < i.val)
def endpoints : Finset (Fin 7) := {0,1}
def windowSupports (adjacent : Bool) : Finset (Fin 7) :=
  Finset.univ.filter (fun i=>1 ≤ i.val ∧ i.val ≤ lastRole adjacent)

theorem role_bijective (adjacent rev : Bool) : Function.Bijective (role adjacent rev) := by
  have h : ∀ a r : Bool,Function.Bijective (role a r) := by decide +kernel
  exact h adjacent rev

theorem role_endpoints (adjacent rev : Bool) :
    ({role adjacent rev 0,role adjacent rev 1} : Finset (Fin 7))={6,0} := by
  cases adjacent <;> cases rev <;> decide +kernel

theorem role_supports (adjacent rev : Bool) (i : Fin 7) :
    ((focus rev=role adjacent rev i ∨ focus rev=finRotate 7 (role adjacent rev i)) ∨
      (adjacent=true ∧ (other rev=role adjacent rev i ∨ other rev=finRotate 7 (role adjacent rev i)))) ↔
      i∈windowSupports adjacent := by
  have h : ∀ a r : Bool,∀ i : Fin 7,
      ((focus r=role a r i ∨ focus r=finRotate 7 (role a r i)) ∨
        (a=true ∧ (other r=role a r i ∨ other r=finRotate 7 (role a r i)))) ↔
        i∈windowSupports a := by decide +kernel
  exact h adjacent rev i

theorem adjacent_pair (rev : Bool) :
    ({start rev,finRotate 7 (start rev)} : Finset (Fin 7))={focus rev,other rev} := by
  cases rev <;> decide +kernel

theorem middle (rev : Bool) : role true rev 2=start rev := by cases rev <;> rfl

theorem outside_card (adjacent : Bool) : (outside adjacent).card=if adjacent then 3 else 4 := by
  cases adjacent <;> decide +kernel

theorem outside_disjoint_supports (adjacent : Bool) :
    Disjoint (outside adjacent) (windowSupports adjacent) := by cases adjacent <;> decide +kernel

theorem outside_disjoint_endpoints (adjacent : Bool) :
    Disjoint (outside adjacent) endpoints := by cases adjacent <;> decide +kernel

theorem supports_inter_endpoints (adjacent : Bool) : windowSupports adjacent∩endpoints={1} := by
  cases adjacent <;> decide +kernel

def rootMask (rev : Bool) (e : Fin 4) : DiskCovering.N23.Lower.Residual.R2.SingleCapModel.RootMask :=
  DiskCovering.N23.Lower.Residual.R2.SingleCapModel.centralMask (if rev then ![0,1,3,2] e else e)

def ports (adjacent : Bool) (e : Fin 4) : Finset (Fin 7) :=
  if e=0 then ∅ else if e=1 then {0,1} else if e=2 then {1,2}
  else {0,⟨lastRole adjacent+1,by cases adjacent <;> decide⟩}

theorem root_relabel (rev : Bool) (e : Fin 4) :
    ∃ f : Fin 4,DiskCovering.N23.Lower.Residual.R2.SingleCapModel.centralMask e=rootMask rev f := by
  have h : ∀ r : Bool,∀ e : Fin 4,∃ f : Fin 4,DiskCovering.N23.Lower.Residual.R2.SingleCapModel.centralMask e=rootMask r f := by decide +kernel
  exact h rev e

theorem port_roles (adjacent rev : Bool) (e : Fin 4) (i : Fin 7) :
    (¬(rootMask rev e (role adjacent rev i)=true ∧
      rootMask rev e (finRotate 7 (role adjacent rev i))=true)) ↔ i∈ports adjacent e := by
  have h : ∀ a r : Bool,∀ e : Fin 4,∀ i : Fin 7,
      (¬(rootMask r e (role a r i)=true ∧ rootMask r e (finRotate 7 (role a r i))=true)) ↔
        i∈ports a e := by decide +kernel
  exact h adjacent rev e i

theorem focus_incident (adjacent rev : Bool) (i : Fin 7) (hi : i=1 ∨ i=2) :
    focus rev=role adjacent rev i ∨ focus rev=finRotate 7 (role adjacent rev i) := by
  have h : ∀ a r : Bool,∀ j : Fin 7,j=1 ∨ j=2 →
      focus r=role a r j ∨ focus r=finRotate 7 (role a r j) := by decide +kernel
  exact h adjacent rev i hi

theorem missing_tip (rev : Bool) (i : Fin 7) : rootMask rev 2 i=false ↔ i=focus rev := by
  have h : ∀ r : Bool,∀ j : Fin 7,rootMask r 2 j=false ↔ j=focus r := by decide +kernel
  exact h rev i

end DiskCovering.N23.Lower.Residual.R2.SingleCapWindowModel
