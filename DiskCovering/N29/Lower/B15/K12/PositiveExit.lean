module

public import DiskCovering.N29.Lower.B15.K12.PositiveSupply

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame O Reading count ownerAt slot_next total)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim cycleNext positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Measured original side)
open Geometry.Basic (length length_nonneg)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Geometry.Basic.VectorAngle Exact.Interval
open scoped Classical BigOperators
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v o : Fin m→Fin n}

/-- A twelve-shell full block has at least one true zero-advance shell.
Each original outer step is billed to its own true SOO apex. -/
theorem zero_advance (M : CappedMinimum 29 n r d) (border : Autonomous d mark r D.labels Q)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (hn : n=29) (hq : Q.card=14)
    {hb : (positiveOwners d).card=15} {A : Full D Q v o} (physical : Measured A)
    {T : Frame m} (R : Reading A hb T) (L : NineLabels (shell Q (positiveOwners d) D.labels.1)
      (positiveOwners d) D.labels.1 v o) (size : m=12) : 1≤count T 0 := by
  by_contra! hz
  have no : count T 0=0:=by omega
  have pos (j : Fin m) : 0<DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j := by
    by_contra! z
    have eq : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j=0:=by omega
    have live : 0<count T 0:=Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩⟩
    omega
  let Z:=DiskCovering.N29.Lower.Classification.OriginalArea.p d
  let s:=fun j=>length (Z (v j))
  let t:=fun i : O=>angle (Z (ownerAt D hb i)) (Z (ownerAt D hb (i+1)))
  let price:=fun j=>(budget (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j):ℝ)
  let fee:=fun j=>(price j-mass (s j))/(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j:ℝ)
  have perStep (i : O) : t i≤fee (T.side i):=by
    let j:=T.side i
    have row:=shell_price (original M cap physical R i) (radii M (v j)) (pos j) (R.caps j)
    apply (le_div_iff₀ (by exact_mod_cast pos j : (0:ℝ)<DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j)).mpr
    change mass (s j)+(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j:ℝ)*t i≤price j at row
    linarith only [row,mul_comm (t i) (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j:ℝ)]
  have rel (i : O) : (∑ j,if T.side i=j then fee j else 0)=fee (T.side i):=by simp
  have countFees (j : Fin m) : (∑ i : O,if T.side i=j then fee j else 0)=(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j:ℝ)*fee j := by
    rw [←Finset.sum_filter];simp [DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity,nsmul_eq_mul]
  have groups : (∑ i : O,fee (T.side i))=(∑ j,price j)-(∑ j,mass (s j)) := by
    calc
      _=∑ i : O,∑ j : Fin m,if T.side i=j then fee j else 0:=Finset.sum_congr rfl fun i _=>(rel i).symm
      _=∑ j,(DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j:ℝ)*fee j:=by rw [Finset.sum_comm];simp only [countFees]
      _=_:=by rw [←Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro j _;unfold fee;field_simp [show (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j:ℝ)≠0 by exact_mod_cast (pos j).ne']
  have turns : 2*Real.pi≤∑ i,t i:=by
    have total:=DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns D M (by omega)
    have perm:=Equiv.sum_comp (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.slot hb) (fun j=>angle (Z (D.owner j)) (Z (D.owner (cycleNext j))))
    change (∑ i : O,angle (Z (D.owner (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.slot hb i))) (Z (D.owner (cycleNext (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.slot hb i)))))=_ at perm
    have bound := total.trans_eq perm.symm
    change 2*Real.pi≤∑ i : O,angle (Z (D.owner (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.slot hb i))) (Z (D.owner (cycleNext (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.slot hb i)))) at bound
    change 2*Real.pi≤∑ i : O,angle (Z (D.owner (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.slot hb i))) (Z (D.owner (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.slot hb (i+1))))
    have next (i : O) : cycleNext (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.slot hb i)=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.slot hb (i+1) := slot_next hb i
    simpa only [next] using bound
  have sumFee:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>perStep i)
  rw [groups] at sumFee
  let S:=Finset.univ.image v
  have subS : S⊆Q:=by
    intro x hx
    change x∈Finset.univ.image v at hx
    rw [L.2.1] at hx
    exact (Finset.mem_filter.mp hx).1
  have shapeS : S.card=m:=by simp [S,Finset.card_image_of_injective _ L.1]
  have deepN : (Q\S).card=2:=by
    have N:=Finset.card_sdiff_add_card_eq_card subS;omega
  have all : Q∪positiveOwners d=Finset.univ:=Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    rw [Finset.card_union_of_disjoint border.nonowners,hq,hb,Finset.card_univ,Fintype.card_fin,hn])
  have need:=supply M cap coarse all
  let vMass:=fun x=>mass (length (Z x))
  have cut:=Finset.sum_sdiff (f:=vMass) subS
  have deep: (∑ x∈Q\S,vMass x)≤2*(budget 0:ℝ) := by
    have bound:=Finset.sum_le_sum (s:=Q\S) (fun x _=>(deep_price (length_nonneg _) (radii M x)))
    simpa only [Finset.sum_const,deepN,nsmul_eq_mul,Nat.cast_ofNat] using bound
  have actual : (∑ x∈S,vMass x)=∑ j,mass (s j) := by
    dsimp only [S]
    rw [Finset.sum_image L.1.injOn]
  rw [actual] at cut
  obtain ⟨_,twice,once⟩:=R.twelve size
  have ng1 : count T 1=9:=by omega
  have ng2 : count T 2=3:=by omega
  have part (j : Fin m) : price j=(if DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j=1 then (budget 1:ℝ) else 0)+(if DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j=2 then (budget 2:ℝ) else 0):=by
    have one:=pos j;have two:=R.caps j
    rcases (show DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j=1 ∨ DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j=2 by omega) with h|h <;> simp [price,h]
  have numbers (a : ℕ) : (∑ j,if DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.multiplicity T j=a then (budget a:ℝ) else 0)=(count T a:ℝ)*(budget a:ℝ):=by
    rw [←Finset.sum_filter];simp [count,nsmul_eq_mul]
  have prices : (∑ j,price j)=9*(budget 1:ℝ)+3*(budget 2:ℝ):=by
    simp only [part,Finset.sum_add_distrib,numbers,ng1,ng2,Nat.cast_ofNat]
  have w : 0≤(2:ℝ)+(∑ i,(weight i:ℝ)):=by
    have bound : 0≤∑ i,(weight i:ℝ):=Finset.sum_nonneg fun i _=>by exact_mod_cast (params.1 i).2.2.le
    linarith
  have exact_ : 9*(budget 1:ℝ)+3*(budget 2:ℝ)+2*(budget 0:ℝ)+1/50<
      (314159/100000:ℝ)*(2+∑ i,(weight i:ℝ)):=by
    have h := (Rat.cast_lt (K:=ℝ)).2 params.2
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one, Rat.cast_sum] using h
  have gap:=mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6] : (314159/100000:ℝ)≤Real.pi) w
  rw [prices] at sumFee
  change Real.pi*(∑ i,(weight i:ℝ))≤∑ x∈Q,vMass x at need
  linarith only [need,cut,deep,turns,sumFee,exact_,gap]

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePositive
