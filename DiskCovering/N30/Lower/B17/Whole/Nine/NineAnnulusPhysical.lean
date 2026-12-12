module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusData
public import DiskCovering.N30.Lower.B17.Whole.Nine.NineBareData
public import DiskCovering.N30.Lower.Classification.OriginalEarPrice

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusPhysical
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus NineAnnulus.Chart NineAnnulus.Prices DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators

private theorem length_le (s : List ℕ) (pos : ∀n∈s,1≤n) : s.length≤s.sum := by
  induction s with
  | nil=>simp
  | cons a s ih=>
    have a0:=pos a (by simp)
    have tail:=ih (fun n h=>pos n (by simp [h]))
    simp only [List.length_cons,List.sum_cons];omega

theorem group_of (s : List ℕ) (all : ∀x∈s,x=1 ∨ x=2) (bounds : 1≤s.sum ∧ s.sum≤3) :
    ∃d : Digit,group d=s := by
  have len: s.length≤3 := (length_le s (fun x h=>by rcases all x h with rfl|rfl <;> decide)).trans bounds.2
  rcases s with _|⟨a,s⟩
  · simp at bounds
  rcases s with _|⟨b,s⟩
  · rcases all a (by simp) with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨2,rfl⟩
  rcases s with _|⟨c,s⟩
  · rcases all a (by simp) with rfl|rfl <;> rcases all b (by simp) with rfl|rfl
    · exact ⟨1,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨4,rfl⟩
    · norm_num at bounds
  have sl:s=[]:=by apply List.length_eq_zero_iff.mp;simp at len;omega
  subst s
  rcases all a (by simp) with rfl|rfl <;> rcases all b (by simp) with rfl|rfl <;>
    rcases all c (by simp) with rfl|rfl <;> first | exact ⟨3,rfl⟩ | norm_num at bounds

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)
local notation "D" => M.diagram

theorem original (size : P.size=9) (R : Ring M P full) (hb : M.diagram.B=17) :
    ∃ ds : Digits,ds.length=9 ∧ massOf ds=17 ∧ feeOf ds=ears D ∧ word ds=raw M P full := by
  let f (i : Fin 9):=shellAt M P i.val
  have feq (i : Fin 9) : f i=i.cast size.symm:=by
    apply Fin.ext;exact Nat.mod_eq_of_lt (size.symm ▸ i.isLt)
  have sumAt (u : Fin P.size→ℕ) : (∑i : Fin 9,u (f i))=∑s,u s:=by
    simp_rw [feq];exact (finCongr size.symm).sum_comp u
  have value (i : Fin 9) : (raw M P full i).sum=B18.Planar.B18Actual.RunGeometry.steps M P full (f i):=by
    erw [B18.Planar.B18Actual.RunGeometry.sum_steps];exact List.sum_ofFn
  have possible (i : Fin 9) : ∃d : Digit,group d=raw M P full i:=by
    apply group_of
    · intro v hv
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hv
      unfold jump;split <;> simp
    · rw [value];exact R.bounds (f i)
  let d (i : Fin 9):=(possible i).choose
  have same (i : Fin 9) : group (d i)=raw M P full i:=(possible i).choose_spec
  let ds:=List.ofFn d
  have encoded : word ds=raw M P full:=by
    funext i
    rw [DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords.word,digitAt,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
    simp only [i.isLt,↓reduceDIte,Option.getD_some]
    exact same i
  have allMass : massOf ds=17:=by
    change ((List.ofFn d).map mass).sum=17
    rw [List.map_ofFn,List.sum_ofFn]
    change (∑i : Fin 9,(group (d i)).sum)=17
    simp_rw [same,value];rw [sumAt];exact R.extent
  have widths : (∑i : Fin 9,(group (d i)).length)=(layer D (Q D) 1).card:=by
    simp_rw [same,raw,List.length_ofFn]
    change (∑i : Fin 9,width M P full (f i))=_
    rw [sumAt]
    calc
      _=Fintype.card (Port M P full):=by simp [Port,Fintype.card_sigma]
      _=_:=(Fintype.card_congr (entries M P full)).trans (Fintype.card_coe _)
  have costs : ∀ e : Digit,(group e).length+fee e=mass e:=by decide +kernel
  have feeId : (layer D (Q D) 1).card+feeOf ds=17:=by
    rw [←widths,←allMass]
    change (∑i : Fin 9,(group (d i)).length)+((List.ofFn d).map fee).sum=((List.ofFn d).map mass).sum
    simp only [List.map_ofFn,List.sum_ofFn,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>costs (d i))
  have cover:=count M P full
  change (family D).card=M.diagram.B at cover
  have dis : Disjoint (layer D (Q D) 0) (layer D (Q D) 1):=by
    apply Finset.disjoint_left.mpr
    intro h h0 h1
    have a:=(Finset.mem_filter.mp h0).2
    have b:=(Finset.mem_filter.mp h1).2
    omega
  rw [family,Finset.card_union_of_disjoint dis,hb] at cover
  refine ⟨ds,by simp [ds],allMass,?_,encoded⟩
  change feeOf ds=(layer D (Q D) 0).card
  omega

/-- All charged annuli are eliminated at their true 17 switches, 26 centers
and 26 original witnesses. The surviving words have no ears and at most one
three-step receiver. The same motion identifies the true shell centers. -/
theorem remaining (hm : M.diagram.m=30) (hb : M.diagram.B=17) (size : P.size=9)
    (S : Classification.OriginalShape.Shape M P) (deep : (deepSites M.diagram.center).card=4) :
    ∃ds : Digits,ds.length=9 ∧ massOf ds=17 ∧ feeOf ds=ears D ∧
      word ds=raw M P full ∧ special (canonical ds)=true ∧
      ∃T : Realized (word (canonical ds)) M.diagram.rho,∀a,
        T.center a=NineAnnulus.Prices.mirror (gauge ds).back (M.diagram.center (label M P ((gauge ds).mark a))) := by
  have R:=ring M P full hm hb size S deep
  obtain ⟨ds,len,amount,ear,eq⟩:=original M P full size R hb
  have cap:=Classification.OriginalEarPrice.seventeen_at_most_two D M.root hm.le hb (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨fits,bare|price⟩:=normalization ds len amount (ear.trans_le cap)
  · obtain ⟨rawChart,terms⟩:=realize_centers M P full hm.le hb size R
    have installed : ∃T : Realized (word ds) M.diagram.rho,∀a,T.center a=M.diagram.center (label M P a):=by
      rw [eq];exact ⟨rawChart,terms⟩
    obtain ⟨T0,terms0⟩:=installed
    obtain ⟨T,marking⟩:=transport_centers T0 (gauge ds) fits
    refine ⟨ds,len,amount,ear,eq,bare,T,?_⟩
    intro a
    rw [marking]
    exact congrArg _ (terms0 ((gauge ds).mark a))
  · obtain ⟨h,mem⟩:=price
    obtain ⟨p,charge⟩:=DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusFees.lookup (DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusData.checked h) mem
    obtain ⟨T⟩:=realize M P full hm.le hb size R
    rw [←eq] at T
    obtain ⟨moved⟩:=transport T (gauge ds) fits
    exact (DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusFees.eliminates p charge moved M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le).elim

set_option maxHeartbeats 0 in
/-- The only unpaid normalized receivers in a nine-shell intact model are
the balanced zero-ear word and the symmetric one-three angular word. -/
theorem last_two (hm : M.diagram.m=30) (hb : M.diagram.B=17) (size : P.size=9)
    (S : Classification.OriginalShape.Shape M P) (deep : (deepSites M.diagram.center).card=4) :
    ∃ds : Digits,word ds=raw M P full ∧ feeOf ds=ears D ∧
      special (canonical ds)=true ∧ DiskCovering.N30.Lower.B17.Whole.Nine.NineBareData.residual (canonical ds)=true ∧
      ∃T : Realized (word (canonical ds)) M.diagram.rho,∀a,
        T.center a=NineAnnulus.Prices.mirror (gauge ds).back (M.diagram.center (label M P ((gauge ds).mark a))) := by
  obtain ⟨ds,len,budget,ear,eq,bare,T,marked⟩:=remaining M P full hm hb size S deep
  have cap:=Classification.OriginalEarPrice.seventeen_at_most_two D M.root hm.le hb (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨bound,listed⟩:=candidates_mem ds len budget (ear.trans_le cap)
  have truth:=List.all_eq_true.mp (every_mount ⟨_,bound⟩) ds listed
  obtain ⟨left,fix⟩:=Bool.and_eq_true_iff.mp truth
  obtain ⟨sz,total,few⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp left).2
  have last:=DiskCovering.N30.Lower.B17.Whole.Nine.NineBareData.reduces (canonical ds) sz total few (of_decide_eq_true fix) bare T
    M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le
  exact ⟨ds,eq,ear,bare,last,T,marked⟩

end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusPhysical
