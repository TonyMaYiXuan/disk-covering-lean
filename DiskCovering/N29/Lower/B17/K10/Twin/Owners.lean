module

public import DiskCovering.N29.Lower.B17.K10.Twin.Plans
public import DiskCovering.N29.Lower.B17.K10.Zero.ProfileExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Selection
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim positiveOwners)
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (align cut perm sector step width)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
open scoped BigOperators Classical Fin.NatCast
noncomputable section

def positive (g : H→Nat) : Finset H:=Finset.univ.filter (fun i=>0<g i)

theorem prefix_monotone (g : H→Nat) : Monotone (prefixSum g):=by
  apply monotone_nat_of_le_succ
  intro n
  simp only [prefixSum, Finset.sum_range_succ]
  exact Nat.le_add_right _ _

theorem same_prefix (g : H→Nat) (a b : Nat) :
    prefixSum g a=prefixSum g b ↔ prefixSum (flag (positive g)) a=prefixSum (flag (positive g)) b:=by
  have forward (i j : Nat) (ij:i≤j) :
      prefixSum g i=prefixSum g j ↔ prefixSum (flag (positive g)) i=prefixSum (flag (positive g)) j:=by
    have z : (∑ k∈Finset.Ico i j,g (k:H))=0 ↔ (∑ k∈Finset.Ico i j,flag (positive g) (k:H))=0:=by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _),Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _)]
      simp [flag,positive,Nat.pos_iff_ne_zero]
    have a:=Finset.sum_range_add_sum_Ico (fun k : Nat=>g (k:H)) ij
    have b:=Finset.sum_range_add_sum_Ico (fun k : Nat=>flag (positive g) (k:H)) ij
    unfold prefixSum
    omega
  rcases le_total a b with ab|ba
  · exact forward a b ab
  · simpa only [eq_comm] using forward b a ba

theorem mod_ends (n a b : Nat) (hn : 0<n) (ha : a≤n) (hb : b≤n) :
    a%n=b%n ↔ a=b ∨ a=0 ∧ b=n ∨ a=n ∧ b=0:=by
  by_cases aa:a=n <;> by_cases bb:b=n
  · simp [aa,bb]
  · have short:b<n:=by omega
    rw [aa, Nat.mod_self, Nat.mod_eq_of_lt short]
    omega
  · have short:a<n:=by omega
    rw [bb, Nat.mod_self, Nat.mod_eq_of_lt short]
    omega
  · rw [Nat.mod_eq_of_lt (show a<n by omega),Nat.mod_eq_of_lt (show b<n by omega)]
    simp [aa,bb]

theorem same_ends (g : H→Nat) (total : prefixSum g 10=17) (i j : H) :
    code (positive g) i=code (positive g) j ↔ prefixSum g (i.val+1)%17=prefixSum g (j.val+1)%17:=by
  let w:=flag (positive g)
  have zero (v : H→Nat) : prefixSum v 0=0:=by simp [prefixSum]
  have nz : 0<prefixSum w 10:=by
    by_contra! h
    have z : prefixSum w 10=prefixSum w 0:=by rw [zero];omega
    have first:=(same_prefix g 10 0).mpr z
    rw [total,zero] at first;omega
  have cap (v : H→Nat) (i : H) : prefixSum v (i.val+1)≤prefixSum v 10:=prefix_monotone v (by have hi:=i.isLt;omega)
  change prefixSum w (i.val+1)%prefixSum w 10=prefixSum w (j.val+1)%prefixSum w 10 ↔ _
  rw [mod_ends _ _ _ nz (cap _ _) (cap _ _),←total,mod_ends _ _ _ (by omega) (cap _ _) (cap _ _)]
  have z (t : Nat): prefixSum w t=0 ↔ prefixSum g t=0:=by simpa only [zero] using (same_prefix g t 0).symm
  have same (k l : Nat) : prefixSum w k = prefixSum w l ↔ prefixSum g k = prefixSum g l :=
    (same_prefix g k l).symm
  simp only [z,same]

variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {cover : covers n d r}

theorem full_count (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) : prefixSum (width C.cumulative p) 10=17:=by
  let V:=C.cumulative
  have acc : ∀ j : Nat,j≤10 → ∑ k∈Finset.range j,Central.Classification.SeventeenCentral.Annular.run V (k:H)=Central.Classification.SeventeenCentral.Annular.cuts V j:=by
    intro j
    induction j with
    | zero=>intro _;simp [Central.Classification.SeventeenCentral.Annular.cuts,Central.Classification.SeventeenCentral.Annular.beforeCount]
    | succ j ih=>
      intro h
      have ij:j<10:=by omega
      let t:H:=⟨j,ij⟩
      have step:=(Central.Classification.SeventeenCentral.Annular.bounds V).2.2 t
      rw [Finset.sum_range_succ,ih (by omega)]
      have slot : (j : H) = t := Fin.ext (Nat.mod_eq_of_lt ij)
      rw [slot]
      exact step.symm
  have eq:=(acc 10 (le_refl _)).trans (Central.Classification.SeventeenCentral.Annular.bounds V).2.1
  let f:=sector V p
  have inj : Function.Injective f:=align.2.1 _ _ _
  let perm:=Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  have reindex:=perm.sum_comp (Central.Classification.SeventeenCentral.Annular.run V)
  change (∑ i : H,width V p i)=∑ i,Central.Classification.SeventeenCentral.Annular.run V i at reindex
  rw [prefixSum,←Fin.sum_univ_eq_sum_range (fun i : Nat=>width V p (i:H)) 10]
  rw [←Fin.sum_univ_eq_sum_range (fun i : Nat=>Central.Classification.SeventeenCentral.Annular.run V (i:H)) 10] at eq
  simpa only [Fin.cast_val_eq_self] using (show (∑ i : H,width V p i)=17 from reindex.trans (by simpa only [Fin.cast_val_eq_self] using eq))

def ownerKey (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (i : H) := (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt C p i).val

theorem owners (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover) (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (hn : n=29) (full : Q=Finset.univ\positiveOwners d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    ∃ W : Finset H,small (code W)=true ∧ ∀ i j,code W i=code W j ↔ ownerKey C p i=ownerKey C p j:=by
  let g:=width C.cumulative p
  let W:=positive g
  have rel (i j : H) : code W i=code W j ↔ ownerKey C p i=ownerKey C p j:=same_ends g (full_count C p) i j
  refine ⟨W, ?_, rel⟩
  unfold small
  apply decide_eq_true
  intro i
  have m:= (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.physical C p M A hn full coarse cap).1 (Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt C p i)
  have reduce (t : H) : Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.ends g t=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt C p t:=by
    unfold Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.ends Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt cut
    open scoped Fin.CommRing in
    exact (Nat.cast_sum _ _).symm
  have same : (Finset.univ.filter (fun j=>code W i=code W j))=
      Finset.univ.filter (fun j=>Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.ends g j=Zero.Classification.SeventeenTen.FanLength.ZeroSource.Profiles.endAt C p i):=by
    ext j;simp only [Finset.mem_filter,Finset.mem_univ,true_and,reduce,rel,ownerKey]
    exact ⟨fun h=>Fin.ext h.symm,fun h=>(congrArg Fin.val h).symm⟩
  rw [same];exact m

theorem select_plan (t : Ticket) (mem : t∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.bank) (C : Central.Classification.SeventeenCentral.Annular.Coordinates D Q hb cover)
    (p : Central.Classification.SeventeenCentral.Catalog.Pose) (M : CappedMinimum 29 n r d) (A : Autonomous d mark r D.labels Q)
    (hn : n=29) (full : Q=Finset.univ\positiveOwners d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) :
    ∃ s∈bank,shape s t=true ∧ fits s (ownerKey C p)=true:=by
  obtain ⟨W,y,rel⟩:=owners C p M A hn full coarse cap
  have every:=List.all_eq_true.mp all_stars t mem
  unfold covered at every
  have somePlan : (planSet bank t).any (fun s=>fits s (code W))=true:=(of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp every W (by simp))) y
  obtain ⟨s,h,fits_⟩:=List.any_eq_true.mp somePlan
  obtain ⟨memS,same⟩:=List.mem_filter.mp h
  exact ⟨s,memS,same,by simpa [fits,rel] using fits_⟩

end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Selection
