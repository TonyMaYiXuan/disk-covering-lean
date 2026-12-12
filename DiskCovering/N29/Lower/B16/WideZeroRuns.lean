module

public import DiskCovering.N29.Lower.B16.WideDistances

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
open scoped BigOperators Fin.NatCast
variable {m : ℕ} [NeZero m]

def endAt (g : Fin m→ℕ) (j : Fin m) : O := start g j+(g j:O)
def count (g : Fin m→ℕ) (i : O) := (Finset.univ.filter fun j => endAt g j=i).card
def zeroCount (g : Fin m→ℕ) (i : O) :=
  (Finset.univ.filter fun j => endAt g j=i ∧ g j=0).card

theorem all_ports (g : Fin m→ℕ) : (∑ i : O,count g i)=m := by
  simp only [count,Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private theorem nat_site (j : Fin m) : (j.val:Fin m)=j :=
  Fin.ext (by simp)

theorem end_prefix (g : Fin m→ℕ) (j : Fin m) : endAt g j=((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g (j.val+1):ℕ):O) := by
  simp [endAt,start,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt,Finset.sum_range_succ]

theorem one_positive (g : Fin m→ℕ) (sum : (∑ j,g j)=16) {i : O} (used : 0<count g i) :
    ∃! j,endAt g j=i ∧ 0<g j := by
  let p:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt g
  have inc (a) : p (a+1)=p a+g (a:Fin m) := Finset.sum_range_succ _ _
  have mono : Monotone p := monotone_nat_of_le_succ (fun a => by rw [inc];omega)
  have startp : p 0=0 := by simp [p,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt]
  have endp : p m=16 := by
    dsimp only [p]
    rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt,←Fin.sum_univ_eq_sum_range (fun j : ℕ => g (j:Fin m)) m]
    simpa only [nat_site] using sum
  obtain ⟨j,hj⟩:=Finset.card_pos.mp used
  have actual:= (Finset.mem_filter.mp hj).2
  have upper (t : ℕ) (limit : t≤m) : p t≤16 := (mono limit).trans_eq endp
  have step (a : Fin m) : p (a.val+1)=p a.val+g a := by simpa only [nat_site] using inc a.val
  let h:=if p (j.val+1)=0 then 16 else p (j.val+1)
  have hp : 0<h := by dsimp [h];split <;> omega
  have arises : ∃ s,s≤m ∧ p s=h := by
    dsimp [h]
    split
    · exact ⟨m,le_rfl,endp⟩
    · exact ⟨j.val+1,j.isLt,rfl⟩
  let a:=Nat.find arises
  have spec : a≤m ∧ p a=h := Nat.find_spec arises
  have az : a≠0 := by intro eq;rw [eq,startp] at spec;omega
  let b : Fin m:=⟨a-1,by omega⟩
  have next : b.val+1=a := by dsimp [b];omega
  have gb : 0<g b := by
    by_contra! zero
    have back:=step b
    rw [next,spec.2,show g b=0 by omega,Nat.add_zero] at back
    have earlier : a≤b.val:=Nat.find_min' arises ⟨b.isLt.le,back.symm⟩
    omega
  have hh : (h:O)=i := by
    rw [←actual,end_prefix]
    by_cases z : p (j.val+1)=0
    · have a0 : h=16 := ite_eq_left z
      change (h:O)=(p (j.val+1):O)
      rw [a0,z]
      decide
    · exact congrArg (fun k : ℕ => (k:O)) (ite_eq_right z)
  have bi : endAt g b=i := by
    rw [end_prefix];change ((p (b.val+1):ℕ):O)=i
    rw [next,spec.2,hh]
  refine ⟨b,⟨bi,gb⟩,?_⟩
  rintro c ⟨ci,gc⟩
  have cp:=step c
  have bp:=step b
  have amod:=congrArg Fin.val (ci.trans bi.symm)
  simp only [end_prefix,Fin.val_natCast] at amod
  change p (c.val+1)%16=p (b.val+1)%16 at amod
  have cu : p (c.val+1)≤16 := upper _ c.isLt
  have bu : p (b.val+1)≤16 := upper _ b.isLt
  have cpos : 0<p (c.val+1) := by omega
  have bpos : 0<p (b.val+1) := by omega
  have same : p (c.val+1)=p (b.val+1) := by omega
  apply Fin.ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with low|high
  · have h:=mono (show c.val+1≤b.val by omega);omega
  · have h:=mono (show b.val+1≤c.val by omega);omega

theorem zero_fiber (g : Fin m→ℕ) (sum : (∑ j,g j)=16) (i : O) : zeroCount g i=count g i-1 := by
  let S:=Finset.univ.filter (fun j => endAt g j=i)
  have together : (S.filter (fun j => g j=0)).card+(S.filter (fun j => 0<g j)).card=S.card := by
    simpa only [Nat.pos_iff_ne_zero] using Finset.card_filter_add_card_filter_not (s:=S) (p:=fun j => g j=0)
  have zeros : (S.filter (fun j => g j=0)).card=zeroCount g i := by
    simp only [S,Finset.filter_filter,zeroCount]
  have co : S.card=count g i := rfl
  by_cases occur : 0<count g i
  · have pos : (S.filter (fun j => 0<g j)).card=1 := by
      apply Finset.card_eq_one_iff_existsUnique.mpr
      simpa [S,Finset.mem_filter] using one_positive g sum occur
    omega
  · omega

theorem zeros_total (g : Fin m→ℕ) : (∑ i : O,zeroCount g i)=(Finset.univ.filter (fun j => g j=0)).card := by
  simp only [zeroCount,Finset.card_filter,ite_and]
  rw [Finset.sum_comm]
  simp

end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
