module

public import DiskCovering.N30.Lower.B17.HighDegree.Catalog
public import DiskCovering.N30.Lower.B17.HighDegree.Actions
meta import DiskCovering.N30.Lower.B17.HighDegree.Catalog
meta import DiskCovering.N30.Lower.B17.HighDegree.Actions

@[expose] public section

namespace DiskCovering.N30.Lower.B17.HighDegree
open Geometry.Basic (length)

def code (word : List Nat) (mark off : Nat) : Nat :=
  40*word.foldl (fun a d => 5*a+d) 0+3*mark+off

def imageCode (w : List Nat) (mark off : Nat) (act : Nat × Bool) : Nat :=
  let k:=w.length
  let refl:=act.2
  let start:=act.1
  let out:=(List.range k).map fun i => w.getD ((start+(if refl then k-i else i))%k) 0
  let mark' := if mark=0 then 0 else
    1+(if refl then (start+k-(mark-1))%k else (mark-1+k-start)%k)
  let off' := if decide (mark=0) || !refl then off else w.getD (mark-1) 0-2-off
  code out mark' off'

def modelCandidates (k mid e : Nat) (faces : List (List Nat)) (actions : List (Nat×Bool)) : List Nat :=
  let count := fun j => (faces.filter (fun f => f.contains j)).length
  let deep := (List.range (13-k)).map fun i => count (k+i)
  let debit := k+6+e+(deep.map (·-6)).sum
  if !deep.all (fun d => decide (6≤d)) || decide (17<debit) || decide (17-debit>1) then [] else
    let delta := if debit=17 then [k] else List.range k
    let marked := if e=0 then [0] else (List.range k).map (·+1)
    delta.flatMap fun ix => marked.flatMap fun mark =>
      let up := fun i => 4+(if ix=i then 1 else 0)+(if mark=i+1 then 1 else 0)
      let w := (List.range k).map fun i => up i-count i
      if !(List.range k).all (fun i => decide (count i≤up i ∧ w.getD i 0+w.getD ((i+1)%k) 0≤6)) ||
          decide (w.sum≠17) || !w.all (fun d => decide (d≤4)) || decide (1<w.count 4) ||
          (decide (e=1) && w.contains 4 && decide (w.getD (mark-1) 0≠4)) then [] else
        let offs:=if e=0 then [0] else List.range (w.getD (mark-1) 0-1)
        offs.filterMap fun off =>
          let c:=code w mark off
          if actions.all (fun a => decide (c ≤ imageCode w mark off a))
          then some (((k*2+e)*100+mid)*10^10+c) else none

def sector (k e : Nat) (m : Array (List (List Nat))) (acts : Array (List (Nat×Bool))) : List Nat :=
  (List.range m.size).flatMap fun i => modelCandidates k i e (m.getD i []) (acts.getD i [])

def tenZero := sector 10 0 models10 actions10
def tenOne := sector 10 1 models10 actions10
def elevenZero := sector 11 0 models11 actions11
def family := tenZero ++ tenOne ++ elevenZero

def pathKey : Nat := 20030194662440
def triangleKey : Nat := 20020194682440

theorem family_classes : tenZero.length=26 ∧ tenOne.length=37 ∧ elevenZero.length=28 ∧
    family.Nodup ∧ family.toFinset=(keys++[pathKey,triangleKey]).toFinset := by native_decide

theorem classification (key : Nat) (h : key ∈ family) :
    (∃ i : Fin 89, (entry i).key=key) ∨ key=pathKey ∨ key=triangleKey := by
  have hm : key ∈ (keys++[pathKey,triangleKey]).toFinset := by
    rw [← family_classes.2.2.2.2]
    exact List.mem_toFinset.mpr h
  rcases List.mem_append.mp (List.mem_toFinset.mp hm) with hk|hk
  · have hl : keys.length=89 := by decide +kernel
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hk
    let j : Fin 89 := ⟨i.val,by simpa [hl] using i.isLt⟩
    have hh := keys_bound j
    have hj : keys[j.val]?=some (keys.get i) := List.getElem?_eq_getElem i.isLt
    exact Or.inl ⟨j,(Option.some.inj (hh.symm.trans hj)).trans hi⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    exact Or.inr hk

end DiskCovering.N30.Lower.B17.HighDegree
