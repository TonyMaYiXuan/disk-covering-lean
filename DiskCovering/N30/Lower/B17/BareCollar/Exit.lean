module

public import DiskCovering.N30.Lower.B17.BareCollar.Full
public import DiskCovering.N30.Lower.B17.BareCollar.Multiplicity
meta import DiskCovering.N30.Lower.B17.BareCollar.Full
meta import DiskCovering.N30.Lower.B17.BareCollar.Multiplicity

@[expose] public section

namespace DiskCovering.N30.Lower.B17.BareCollar
open Geometry.Basic (length)

open B15.Annulus (Site)

def bare (i : Fin 107) : Fin 214 := ⟨2*i.val,by omega⟩
def plus (i : Fin 107) : Fin 214 := ⟨2*i.val+1,by omega⟩
def outside (i : Fin 107) := (faces (plus i).val).drop (faces (bare i).val).length
def joint (i : Fin 107) : ℚ := max (debit (bare i).val) (debit (plus i).val)

theorem layers : ∀ i : Fin 107,faces (plus i).val=faces (bare i).val++outside i := by native_decide

theorem complete_deficit (i : Fin 107) (z : Site→Point) (R : ℝ) (h : Covered (faces (plus i).val) z R) :
    ((faces (plus i).val).map fun f => f.area z).sum ≤
      (((faces (plus i).val).length : ℝ)*maximumArea-(joint i : ℝ))*R^2 := by
  by_cases hs : debit (bare i).val≤debit (plus i).val
  · simpa only [joint,max_eq_right hs] using face_deficit (plus i) z R h
  · have hb : Covered (faces (bare i).val) z R := by
      intro f hf
      apply h f
      rw [layers i]
      exact List.mem_append_left _ hf
    have ht : Covered (outside i) z R := by
      intro f hf
      apply h f
      rw [layers i]
      exact List.mem_append_right _ hf
    have b := face_deficit (bare i) z R hb
    have t := uniform_sum (outside i) z R ht
    simp only [joint,max_eq_left (not_le.mp hs).le,layers i,List.map_append,List.sum_append,
      List.length_append,Nat.cast_add]
    nlinarith only [b,t]

def limit (ears : Fin 3) : ℚ := if ears=0 then 368/100 else if ears=1 then 277/100 else 146/100

theorem ear_exit (i : Fin 107) (ears : Fin 3) (cut : limit ears≤joint i) (z : Site→Point)
    (R : ℝ) (h : Covered (faces (plus i).val) z R)
    (lower : (((faces (plus i).val).length : ℝ)*maximumArea-(limit ears : ℝ))*R^2 <
      ((faces (plus i).val).map fun f => f.area z).sum) : False := by
  have ha := complete_deficit i z R h
  have hc : (limit ears : ℝ)≤(joint i : ℝ) := by exact_mod_cast cut
  have hb := mul_le_mul_of_nonneg_right hc (sq_nonneg R)
  nlinarith only [ha,lower,hb]

def degrees (i : Fin 107) : List Nat :=
  let s := shape (bare i).val
  (List.range (if s.kind=2 then 2 else 3)).map fun j =>
    let v:=s.fans.sum+j
    ((faces (bare i).val).filter (fun f => decide (f.a.val=v ∨ f.b.val=v ∨ f.c.val=v))).length

def eligible (i : Fin 107) (ears : Fin 3) : Bool :=
  let ds := degrees i
  ds.all (fun d => decide (d≤9-ears.val)) &&
    decide (ears.val≠1 ∨ ds.count 4≤1) && decide (ears.val≠2 ∨ 4∉ds)

def counts (shell : Nat) (ear : Fin 3) : Nat × Nat :=
  (List.finRange 107).foldl (fun s i =>
    if (if i.val<91 then 10 else 11)=shell ∧ eligible i ear=true then
      let m:=multiplicity.getD i.val 0
      (s.1+m,s.2+(if limit ear≤joint i then m else 0))
    else s) (0,0)

/-- Multiplicities of the normalized input disks are grouped by their actual bare
shape. All deep degrees are recomputed from incidence in the priced face list. -/
theorem original_counts : counts 10 0=(1976,616) ∧ counts 10 1=(1635,863) ∧ counts 10 2=(334,237) ∧
    counts 11 0=(664,0) ∧ counts 11 1=(628,5) ∧ counts 11 2=(317,32) := by native_decide

end DiskCovering.N30.Lower.B17.BareCollar
