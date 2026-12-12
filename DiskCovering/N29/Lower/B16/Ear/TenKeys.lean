module

public import DiskCovering.N29.Lower.B16.Ear.QuietRadialSkew
meta import DiskCovering.N29.Lower.B16.Ear.QuietRadialSkew

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed original)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open B18.Classification.Eighteen.Chord (neighbor_symm)
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def flag (b : Bool) : ℕ:=if b then 1 else 0

theorem tagged : ∀ (e : Fin 3→Fin 3→Bool) (a b c : Fin 3),
    a≠b → a≠c → b≠c → (∀ j k,e j k=e k j) → e a b=true → e b c=true →
    let t:=flag (e c a)
    flag (e 0 1 && e 1 2 && e 2 0)=t ∧
    (∑ j,2*flag (e j (j+1)))=4+2*t ∧
    ∀ j,2*flag (e j (j+1))+2*flag (e (j-1) j)=if j=b then 4 else 2+2*t := by
  unfold flag;native_decide

def orderedKey {H : Observed D Q hb P i R} (O : Ordered H) : Fin 3→Fin 3:=![O.left,O.middle,O.right]

theorem reorder {H : Observed D Q hb P i R} (O : Ordered H) (v : Fin 3→ℕ) :
    (∑ j,v (orderedKey O j))=∑ j,v j := by
  have inj : Function.Injective (orderedKey O):=by
    intro a b h;fin_cases a <;> fin_cases b <;> simp [orderedKey,O.lm,O.lr,O.mr,Ne.symm O.lm,Ne.symm O.lr,Ne.symm O.mr] at h ⊢
  let e:=Equiv.ofBijective (orderedKey O) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)
  exact e.sum_comp v

/-- Integer fields with precisely the labelled path/triangle convention of
the offline certificate generator. The truth value is the actual closing deep edge. -/
structure Key (triangle : Bool) (sss solo backed : Fin 3→ℕ) : Prop where
  faces : 14+2*flag triangle=(∑ k,sss k)+(∑ j,solo j)+(4+2*flag triangle)
  shell : 10=sss 1+2*sss 2+∑ j,backed j
  degree : ∀ j,4+flag triangle≤solo j+(if j=1 then 4 else 2+2*flag triangle) ∧
    solo j+(if j=1 then 4 else 2+2*flag triangle)≤8+flag triangle
  pairs : ∀ j,backed j≤solo j
  reversed : solo 0≤solo 2
  sorted : triangle=true → solo 0≤solo 1 ∧ solo 1≤solo 2

theorem physicalKey (ten : P.size=10) (H : Observed D Q hb P i R) (O : Ordered H) :
    Key (decide (adj H O.right O.left)) (fun k=>moment (count H) (pureSSS · k))
      (fun j=>solos H (orderedKey O j)) (fun j=>backed H (orderedKey O j)) := by
  let e:=fun j k:Fin 3=>decide (adj H j k)
  let tri:=e O.right O.left
  have sym (j k:Fin 3) : e j k=e k j:=by
    have eq : adj H j k ↔ adj H k j:=⟨neighbor_symm,neighbor_symm⟩
    change decide (adj H j k)=decide (adj H k j);rw [eq]
  obtain ⟨cycle,all,«local»⟩:=tagged e O.left O.middle O.right O.lm O.lr O.mr sym (decide_eq_true O.edge1) (decide_eq_true O.edge2)
  let c:=count H
  have orig:=original ten H;have numbers:=moments ten H
  have per (j : Fin 3) : moment c (edge · j)=2*flag (e j (j+1)) := by
    have h:=orig.deepPairs j (j+1) ((by decide : ∀ x:Fin 3,x≠x+1) j)
    have eq : moment c (edge · j)=Total (count H) (fun u=>j∈u.1 ∧ j+1∈u.1) := rfl
    rw [eq,h]
    by_cases hit : H.site (j+1)∈neighbors D.labels.1 (H.site j) <;> simp [e,adj,hit,flag]
  have dd : moment c triple=flag tri := by
    have h:=orig.deepTriple
    have eq : moment c triple=Total (count H) (fun u=>u.1=Finset.univ) := rfl
    rw [eq,h,←cycle]
    by_cases a : H.site 1∈neighbors D.labels.1 (H.site 0) <;>
      by_cases b : H.site 2∈neighbors D.labels.1 (H.site 1) <;>
      by_cases c : H.site 0∈neighbors D.labels.1 (H.site 2) <;>
      simp [flag,e,adj,a,b,c]
  have rotate : (∑ j,moment c (edge · j))=4+2*flag tri:=by simp_rw [per];exact all
  have first:=numbers.faces;have second:=numbers.shell
  change 14+2*moment c triple=(∑ k,moment c (pureSSS · k))+(∑ j,solos H j)+(∑ j,moment c (edge · j)) at first
  change 10=moment c (pureSSS · 1)+2*moment c (pureSSS · 2)+(∑ j,backed H j) at second
  rw [dd,rotate] at first
  refine ⟨by simpa only [reorder] using first,by simpa only [reorder] using second,?_,?_,O.runs,?_⟩
  · intro j;let x:=orderedKey O j
    have deg:=Finset.mem_Icc.mp (H.degree x)
    have raw:=numbers.stars x
    change (neighbors D.labels.1 (H.site x)).card+moment c triple=solos H x+moment c (edge · x)+moment c (edge · (x-1)) at raw
    rw [dd,per,per,show x-1+1=x by abel,Nat.add_assoc,«local»] at raw
    have index : (x=O.middle) ↔ (j=1):=by fin_cases j <;> simp [x,orderedKey,O.lm,O.mr.symm]
    simp only [index] at raw
    change (neighbors D.labels.1 (H.site x)).card+flag tri=
      solos H x+(if j=1 then 4 else 2+2*flag tri) at raw
    change (4+flag tri≤solos H x+(if j=1 then 4 else 2+2*flag tri)) ∧
      (solos H x+(if j=1 then 4 else 2+2*flag tri)≤8+flag tri)
    constructor <;> omega
  · intro j;exact numbers.supports _
  · intro closed;exact O.triangleOrder (of_decide_eq_true closed)
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census
