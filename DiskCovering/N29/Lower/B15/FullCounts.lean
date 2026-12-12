module

public import DiskCovering.N29.Lower.B15.FullFrame
public import DiskCovering.N29.Lower.B15.K10.Roles

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cycleNext diskEdges ownerShell positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical BigOperators Fin.NatCast
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def multiplicity (T : Frame m) (j : Fin m) := (Finset.univ.filter (fun i : O => T.side i=j)).card
def count (T : Frame m) (h : ℕ) := (Finset.univ.filter (fun j => multiplicity T j=h)).card
def active (T : Frame m) := Finset.univ.filter (fun j => multiplicity T j≠0)

theorem total (T : Frame m) : (∑ j,multiplicity T j)=15 := by
  have card (j) : multiplicity T j=∑ i : O,if T.side i=j then 1 else 0 := by
    rw [multiplicity,←Finset.sum_filter];simp
  simp_rw [card];rw [Finset.sum_comm];simp

theorem bounded (A : Full D Q v o) (hb : (positiveOwners d).card=15) {T : Frame m} (B : Bound A hb T)
    (L : NineLabels (ownerShell Q (positiveOwners d) (diskEdges D.labels.1)) (positiveOwners d) D.labels.1 v o)
    (dis : Disjoint Q (positiveOwners d)) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (strip : DiskCovering.N29.Lower.B15.Classification.FifteenStrip.NoThree D hb) : ∀ j,multiplicity T j≤2 := by
  let W := fun i => v (T.side i)
  have non (i : O) : W i∉positiveOwners d := Finset.disjoint_left.mp dis
    ((Finset.mem_filter.mp (L.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ (T.side i)))).1)
  have rows (i : O) : DiskCovering.N29.Lower.B15.Classification.FifteenFan.Run D hb W i∈D.labels.1 := by
    have h := A.rimFaces (slot hb i)
    change {A.third (slot hb i),D.owner (slot hb i),D.owner (cycleNext (slot hb i))} ∈ D.labels.1 at h
    rw [B.rim i,show cycleNext (slot hb i) = slot hb (i+1) from slot_next hb i] at h
    exact h
  have each := (DiskCovering.N29.Lower.B15.Classification.FifteenFan.bounded M hu hb W non rows strip).2
  intro j
  simpa only [W,L.1.eq_iff,multiplicity] using each (v j)

def Balanced [NeZero m] (T : Frame m) := ∀ x k,
    ((({k-1,k}:Finset O).filter (fun i => T.side i=x)).card+
      (Finset.univ.filter (fun j : Fin m => T.port j=k ∧ (x=j ∨ x=j+1))).card)%2=0

/-- Missing SOO faces at a shell label force its two adjacent SSO faces to have
the same actual supporter. This uses the incidence of the original mixed edge. -/
theorem empty_site [NeZero m] (T : Frame m) (even : Balanced T) (x : Fin m)
    (empty : multiplicity T x=0) : T.port x=T.port (x-1) := by
  have no (i : O) : T.side i≠x := by
    intro h
    have pos := Finset.card_pos.mpr (show (Finset.univ.filter (fun i : O => T.side i=x)).Nonempty from
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
    change 0<multiplicity T x at pos
    omega
  by_contra ne
  have onlyOne : Finset.univ.filter (fun j : Fin m => T.port j=T.port x ∧ (x=j ∨ x=j+1))={x} := by
    ext j;simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · rintro ⟨eq,left|right⟩
      · exact left.symm
      · have prev : j=x-1 := by rw [right];abel
        exact (ne ((congrArg T.port prev).symm.trans eq).symm).elim
    · rintro rfl;exact ⟨rfl,Or.inl rfl⟩
  have pay := even x (T.port x)
  simp [no,onlyOne] at pay

theorem used_ports [NeZero m] (T : Frame m) (even : Balanced T) :
    Finset.univ.image T.port=(active T).image T.port := by
  refine Finset.Subset.antisymm ?_ (Finset.image_subset_image (Finset.filter_subset _ _))
  intro y inRing
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp inRing
  let s := T.side 0
  have used : 0<multiplicity T s := Finset.card_pos.mpr
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have walk (h : ℕ) : T.port (s + Fin.ofNat m h)∈(active T).image T.port := by
    induction h with
    | zero =>
      simpa using Finset.mem_image_of_mem T.port (show s∈active T from Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Nat.ne_of_gt used⟩)
    | succ h ih =>
      let x := s + Fin.ofNat m (h+1)
      by_cases live : multiplicity T x=0
      · have step : x-1=s + Fin.ofNat m h := by
          change s + Fin.ofNat m (h+1) - 1 = s + Fin.ofNat m h
          have step' : Fin.ofNat m (h+1) = Fin.ofNat m h + 1 := by
            rw [Fin.ofNat_eq_cast, Nat.cast_add, Nat.cast_one, ← Fin.ofNat_eq_cast]
          rw [step']
          abel
        change T.port x∈_
        rw [empty_site T even x live,step];exact ih
      · exact Finset.mem_image_of_mem T.port (show x∈active T from Finset.mem_filter.mpr ⟨Finset.mem_univ _,live⟩)
  have key : Fin.ofNat m (j-s).val=j-s := Fin.ofNat_val_eq_self (j-s)
  have h := walk (j-s).val
  rwa [key,show s+(j-s)=j by abel] at h

theorem tallies (T : Frame m) (bound : ∀ j,multiplicity T j≤2) :
    count T 0+count T 1+count T 2=m ∧ count T 1+2*count T 2=15 := by
  have parts (j : Fin m) : ((if multiplicity T j=0 then 1 else 0)+(if multiplicity T j=1 then 1 else 0)+
      (if multiplicity T j=2 then 1 else 0):ℕ)=1 := by have := bound j;split_ifs <;> omega
  have values (j : Fin m) : ((if multiplicity T j=1 then 1 else 0)+2*(if multiplicity T j=2 then 1 else 0):ℕ)=
      multiplicity T j := by have := bound j;split_ifs <;> omega
  have f (h : ℕ) : count T h=∑ j : Fin m,if multiplicity T j=h then 1 else 0 := by
    rw [count,←Finset.sum_filter];simp
  constructor
  · simp only [f,←Finset.sum_add_distrib,parts,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
  · simp only [f,Finset.mul_sum,←Finset.sum_add_distrib,values,total]

theorem positive_count (T : Frame m) : (active T).card+count T 0=m := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j => multiplicity T j=0)
  simpa [active,count,Nat.add_comm] using h

theorem support_rank [NeZero m] (A : Full D Q v o) (hb : (positiveOwners d).card=15) (T : Frame m)
    (B : Bound A hb T) (even : Balanced T) : (K10.Classification.FifteenTen.used o).card+count T 0≤m := by
  have eq : K10.Classification.FifteenTen.used o=(Finset.univ.image T.port).image (ownerAt D hb) := by
    have ports : o=ownerAt D hb ∘ T.port := funext B.shell
    rw [K10.Classification.FifteenTen.used,ports,Finset.image_image]
  have h : (K10.Classification.FifteenTen.used o).card≤(active T).card := by
    rw [eq,used_ports T even]
    exact Finset.card_image_le.trans Finset.card_image_le
  have total := positive_count T
  omega

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen
