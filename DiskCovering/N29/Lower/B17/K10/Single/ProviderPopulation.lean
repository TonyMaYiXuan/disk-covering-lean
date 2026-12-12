module

public import DiskCovering.N29.Lower.B17.K10.Single.ProviderMoments
public import DiskCovering.N29.Lower.B17.K10.Single.ProviderSteps
public import DiskCovering.N29.Lower.B17.K10.Single.PairMoment

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength Zero.Classification.SeventeenTen.FanLength.ZeroSource K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical Fin.NatCast
def singleCount (m:Nat) := 2*m-17
def mean (m:Nat) : ℚ := (1-(singleCount m:ℚ)*ownerStepCap)/(m-singleCount m:Nat)

noncomputable section
variable {n:Nat} {d:Fin n→Point} {r:ℝ} {m:Fin n→Rim} {D:PhysicalDiagram d m r}
variable {Q:Finset (Fin n)} {hb:(positiveOwners d).card=17} {cv:covers n d r}

def advances (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv) (i:Slot10) := width C.cumulative C.pose (i+1)
def live (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv) := Finset.univ.filter (fun i=>0<advances C i)
def population (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv) := (live C).card
theorem counted (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative) :
    population C=(Finset.univ.image (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose)).card:=by
  let w:=width C.cumulative C.pose
  let c:=cut C.cumulative C.pose
  let P:=Finset.univ.filter (fun i:Slot10=>0<w i)
  let e:=fun i:Slot10=>(c (i.val+1):Fin 17)
  have last:c 10=17:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.raw_turn C E
  have succ (j:Nat):c (j+1)=c j+w (j:Slot10):=step ..
  have mono:Monotone c:=monotone_nat_of_le_succ (fun i=>by rw [succ];omega)
  have lift (k:Nat) (h:k≤10) : c k=0 ∨ ∃ i∈P,i.val<k ∧ c (i.val+1)=c k:=by
    induction k with
    | zero=>exact Or.inl (by simp [c,cut])
    | succ k ih=>
      let j:Slot10:=⟨k,by omega⟩
      have same:(k:Slot10)=j:=Fin.ext (Nat.mod_eq_of_lt j.isLt)
      by_cases pos:0<w j
      · exact Or.inr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos⟩,Nat.lt_succ_self _,rfl⟩
      · have zero:w j=0:=by omega
        rw [succ,same,zero,Nat.add_zero]
        rcases ih (by omega) with z|⟨i,mem,lt,eq⟩
        · exact Or.inl z
        · exact Or.inr ⟨i,mem,by omega,eq⟩
  have inj:Set.InjOn e ↑P:=by
    intro i ip j jp eq
    have positive (x:Slot10) (mem:x∈P):0<c (x.val+1):=by
      have h:0<w x:=(Finset.mem_filter.mp mem).2
      rw [succ,Fin.cast_val_eq_self];omega
    have below (x:Slot10):c (x.val+1)≤17:=(mono (show x.val+1≤10 by omega)).trans_eq last
    have a:=positive i ip;have b:=positive j jp;have u:=below i;have v:=below j
    have id:=congrArg Fin.val eq;change c (i.val+1)%17=c (j.val+1)%17 at id
    have same:c (i.val+1)=c (j.val+1):=by omega
    have strict (s t:Slot10) (inc:s<t) (mem:t∈P):c (s.val+1)<c (t.val+1):=by
      have before:=mono (Nat.succ_le_of_lt (show s.val<t.val from inc))
      have p:0<w t:=(Finset.mem_filter.mp mem).2
      have stepAt : c (t.val+1)=c t.val+w t := by
        rw [succ t.val,Fin.cast_val_eq_self]
      exact before.trans_lt (stepAt ▸ Nat.lt_add_of_pos_right p)
    rcases lt_trichotomy i j with l|h|l
    · exact ((strict i j l jp).ne same).elim
    · exact h
    · exact ((strict j i l ip).ne same.symm).elim
  have events:P.image e=Finset.univ.image e:=by
    apply Finset.Subset.antisymm
    · intro x mem
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp mem
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    · intro x mem;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp mem
      rcases lift (j.val+1) (by omega) with z|⟨i,im,_,eq⟩
      · rcases lift 10 le_rfl with zero|⟨i,im,_,eq⟩
        · omega
        · refine Finset.mem_image.mpr ⟨i,im,?_⟩;dsimp [e];rw [eq,last,z];decide
      · exact Finset.mem_image.mpr ⟨i,im,congrArg (fun a:Nat=>(a:Fin 17)) eq⟩
  have rotated:population C=P.card:=by
    change (Finset.univ.filter (fun j : Slot10 => 0<w (j+1))).card = P.card
    simp only [P,Finset.card_filter]
    exact Equiv.sum_comp (Equiv.addRight (1:Slot10)) (fun j:Slot10=>if 0<w j then (1:Nat) else 0)
  let v:=fun j:Fin 17=>indexAt C C.pose (Central.Classification.SeventeenCentral.Annular.o j)
  have vi:Function.Injective v:=(indexAt C C.pose).injective.comp (by decide : Function.Injective Central.Classification.SeventeenCentral.Annular.o)
  have links:Finset.univ.image (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.seamOwner C C.pose)=(Finset.univ.image e).image v:=by
    rw [Finset.image_image];rfl
  rw [rotated,links,Finset.card_image_of_injective _ vi,←events,Finset.card_image_of_injOn inj]

theorem sizes (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv) (M:CappedMinimum 29 n r d) (A:Autonomous d m r D.labels Q)
    (E:EarOffset (origins D hb) C.frame C.cumulative) (hn:n=29) (full:Q=Finset.univ\positiveOwners d)
    (coarse:10/49≤r) (cap:r≤(Root.cap:ℝ)) : 7≤population C ∧ population C≤10:=by
  rw [counted C E];exact ⟨sources C M A hn full coarse cap,Finset.card_image_le.trans (by decide)⟩

theorem select (C:Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cv) (E:EarOffset (origins D hb) C.frame C.cumulative):
    ∃ L:Finset Slot10,L⊆live C ∧ L.card=singleCount (population C) ∧ ∀ j∈L,advances C j=1:=by
  let A:=Finset.univ.filter (fun j:Slot10=>advances C j=1)
  have total:(∑ j,advances C j)=17:=by
    have z:=Equiv.sum_comp (Equiv.addRight (1:Slot10)) (width C.cumulative C.pose)
    have old:=DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleSeven.raw_turn C E
    rw [cut,←Fin.sum_univ_eq_sum_range] at old
    simp only [Fin.cast_val_eq_self] at old
    exact z.trans old
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (f:=fun j:Slot10=>2*(if 0<advances C j then 1 else 0))
    (g:=fun j=>advances C j+(if advances C j=1 then 1 else 0)) (fun j _=>by split_ifs <;> omega)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,total] at sum
  have h:singleCount (population C)≤A.card:=by
    simp only [singleCount,population,live,A,Finset.card_filter];omega
  obtain ⟨L,sub,ct⟩:=Finset.exists_subset_card_eq h
  exact ⟨L,fun j mem=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have hit:=(Finset.mem_filter.mp (sub mem)).2;omega⟩,
    ct,fun j mem=>(Finset.mem_filter.mp (sub mem)).2⟩

end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SinglePair.ProviderMoments
