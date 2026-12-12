module

public import DiskCovering.N29.Lower.B15.StripAngles
public import DiskCovering.N29.Lower.B15.OwnerChord

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenStrip
open DiskCovering.N29.Lower.Classification (CappedMinimum Listed PairLabels PhysicalDiagram Rim StrictArcFamily TurnBox cycleNext positiveOwners switchPoint)
open Geometry.Rod (orient)
open Geometry.Basic (cross sqNorm vsub)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

def labels (o : Owner→Fin n) (x : Fin n) (f : Face) : Finset (Fin n) := {o (base f),o (base f+1),x}

def NoThree (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=15) : Prop :=
  ∀ s : Owner, ∀ x∉positiveOwners d, ¬∀ f : Face,labels (fun j => DiskCovering.N29.Lower.B15.Classification.FifteenOwner.owner D hb (j+s)) x f∈D.labels.1

def coords34 (q o : Owner→Point) (x : Point) (w : Face→Point) (i : Node) : Point :=
  if h : i.val<15 then q ⟨i.val,h⟩ else if h : i.val<30 then o ⟨i.val-15,by omega⟩
  else if i.val=30 then x else w ⟨i.val-31,by omega⟩

private theorem actual_rows (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    {o : Owner→Fin n} {t : TurnBox 15} (list : Listed (positiveOwners d) D.labels.2 o) (H : StrictArcFamily o d t)
    (s : Owner) (x : Fin n) (non : x∉positiveOwners d)
    (physical : ∀ f,labels (fun j => o (j+s)) x f∈D.labels.1)
    (total : D.labels.1.card=41) : ∃ z:Node→Point, Paid z r ∧ (67494/20000:ℝ)≤winding z := by
  let v := fun j : Owner => o (j+s)
  let faces := labels v x
  have own (j) : v j∈positiveOwners d := list.2.1 ▸ Finset.mem_image_of_mem o (Finset.mem_univ (j+s))
  have inj : Function.Injective v := list.1.comp (Equiv.addRight s).injective
  have neq : ∀ i : Owner,i≠i+1 := by decide +kernel
  have rot : ∀ i : Owner,cycleNext i=i+1 := by decide +kernel
  have stepEq (j : Owner) : cycleNext (j+s)=(j+1)+s := by rw [rot];ac_rfl
  have rim (j : Owner) : (v j,v (j+1))∈D.labels.2 := by
    rw [←list.2.2]
    exact Finset.mem_image.mpr ⟨j+s,Finset.mem_univ _,by simp [v,stepEq]⟩
  have separate (f : Face) : v (base f)≠v (base f+1) ∧ v (base f)≠x ∧ v (base f+1)≠x :=
    ⟨inj.ne (neq _),fun eq => non (eq ▸ own _),fun eq => non (eq ▸ own _)⟩
  obtain ⟨a,pa⟩ := D.incidences.recurs.original_orientation M
  choose w inDisk rods using fun f => D.face_rods M.covering (physical f)
  let z := coords34 (fun j => switchPoint t (j+s)) (fun j => d (v j)) (d x) w
  have zq (j : Owner) : z (anchor j)=switchPoint t (j+s) := by simp [z,coords34,anchor,j.isLt]
  have zo (j : Owner) : z (owner j)=d (v j) := by
    simp [z,coords34,owner,show ¬15+j.val<15 by omega,show 15+j.val<30 by omega]
  have zs : z shell=d x := by simp [z,coords34,shell]
  have zw (f : Face) : z (witness f)=w f := by
    simp [z,coords34,witness,show ¬31+f.val<15 by omega,show ¬31+f.val<30 by omega,show 31+f.val≠30 by omega]
  let physicalSite (f b : Face) := if b=0 then v (base f) else if b=1 then v (base f+1) else x
  have zv (f b : Face) : z (vertex f b)=d (physicalSite f b) := by
    fin_cases b <;> simp [physicalSite,vertex,zo,zs]
  have member (f b : Face) : physicalSite f b∈faces f := by fin_cases b <;> simp [physicalSite,faces,labels]
  let sw := fun i : Owner => H.closed_arcs.switch_incidence M.covering (i+s)
  have eqs (i : Owner) : sqNorm (z (anchor i))=1 ∧
      sqDist (z (anchor i)) (z (owner i))=sqDist (z (anchor i)) (z (owner (i+1))) ∧
      sqDist (z (anchor i)) (z (owner i))≤r^2 := by
    simpa only [zq,zo,v,stepEq] using sw i
  have rods' (f b : Face) : sqDist (z (witness f)) (z (vertex f b))≤r^2 := by
    rw [zw,zv,sqDist_swap];exact (rods f _ (member f b)).1
  have equalFace (f b c : Face) : sqDist (z (witness f)) (z (vertex f b))=sqDist (z (witness f)) (z (vertex f c)) := by
    rw [zw,zv,zv]
    exact le_antisymm ((rods f _ (member f b)).2 _) ((rods f _ (member f c)).2 _)
  let cr := fun i j : Node => cross (z i) (z j)
  let U := Finset.univ.image faces
  have trip (f : Face) : faceFlux cr f=2*raw a d (faces f) := by
    have paid := rim_raw (D:=D) a (separate f).1 (separate f).2.1 (separate f).2.2 (rim _) (physical f)
    rw [show raw a d (faces f)=_ from paid]
    simp [faceFlux,vertex,cr,zo,zs,orient,cross,vsub];ring
  have finj : Function.Injective faces := by
    have clip (f : Face) : faces f∩positiveOwners d={v (base f),v (base f+1)} := by
      ext y; simp only [faces,labels,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
      have i := own (base f);have j:=own (base f+1);grind
    have known : ∀ i j : Face,({base i,base i+1}:Finset Owner)={base j,base j+1} → i=j := by decide +kernel
    intro i j same
    apply known i j
    apply Finset.image_injective inj
    simpa only [Finset.image_insert,Finset.image_singleton] using ((clip i).symm.trans ((congrArg (fun f => f∩positiveOwners d) same).trans (clip j))) 
  have sub : U⊆D.labels.1 := by intro f hf;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf;exact physical j
  have sz : U.card=3 := by dsimp only [U]; rw [Finset.card_image_of_injective _ finj,Finset.card_univ,Fintype.card_fin]
  have pieces : (∑ f,faceFlux cr f)=2*∑ f∈U,raw a d f := by
    simp_rw [trip]
    dsimp only [U]
    rw [←Finset.mul_sum,Finset.sum_image (fun _ _ _ _ h => finj h)]
  have boundary : polygon cr owner/2=∑ e∈D.labels.2,cross (d e.1) (d e.2)/2 := by
    rw [←list.2.2,PairLabels,Finset.sum_image (fun _ _ _ _ h => list.1 (congrArg Prod.fst h))]
    unfold polygon; simp only [cr,zo,←Finset.sum_div,rot]
    apply congrArg (fun t:ℝ => t/2)
    have perm := Equiv.sum_comp (Equiv.addRight s) (fun i : Owner => cross (d (o i)) (d (o (i+1))))
    simpa [v,add_assoc,add_left_comm,add_comm] using perm
  have all := strip_budget (D:=D) a M.covering (Finset.empty_subset D.labels.1)
  rw [←boundary] at all
  simp only [Finset.sum_empty,sub_zero,total,Finset.card_empty,Nat.sub_zero] at all
  have rest := strip_budget (D:=D) a M.covering sub
  rw [←boundary,total,sz] at rest
  have paid (row : Row) : if equality row then actual z row=(radCost row:ℝ)*r^2+fixedCost row
      else actual z row≤(radCost row:ℝ)*r^2+fixedCost row := by
    cases row with
    | switchRod j right =>
      cases right <;> simp only [equality,actual,value,radCost,fixedCost,Rat.cast_one,Rat.cast_zero,
        one_mul,add_zero,Bool.false_eq_true,ite_true,ite_false]
      · exact (eqs j).2.2
      · exact (eqs j).2.1.symm.trans_le (eqs j).2.2
    | faceRod f b => simpa [actual,value,radCost,fixedCost,equality] using rods' f b
    | whole =>
      simp [equality,actual,value,radCost,fixedCost]
      change (2:ℝ)⁻¹*polygon cr owner≤_
      norm_num at all ⊢
      linarith only [all]
    | rest =>
      simp [equality,actual,value,radCost,fixedCost]
      change (2:ℝ)⁻¹*(polygon cr owner-∑ f,faceFlux cr f)≤_
      rw [pieces]
      norm_num at rest ⊢
      linarith only [rest]
    | phase j k =>
      simp only [equality,actual,value,radCost,fixedCost,Bool.false_eq_true,ite_false,Rat.cast_zero,
        zero_mul,zero_add,Rat.cast_neg,zq]
      exact physical_phase H s j k
    | faceEq f b => simp [equality,actual,value,radCost,fixedCost,equalFace f b.succ 0]
    | switchEq j => simp [equality,actual,value,radCost,fixedCost,(eqs j).2.1]
    | unitEq j => simpa [equality,actual,value,radCost,fixedCost] using (eqs j).1
  exact ⟨z,fun i => paid (atIndex i),physical_winding H s z zq⟩

theorem no_three (ch : Exact.Matrix.RationalLDL.check matrix=true) (M : CappedMinimum 29 n r d)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (hb : (positiveOwners d).card=15) : NoThree D hb := by
  have casted {b : ℕ} (eq : b=15) (o : Fin b→Fin n) (t : TurnBox b)
      (list : Listed (positiveOwners d) D.labels.2 o) (arc : StrictArcFamily o d t) :
      ∃ t' : TurnBox 15,Listed (positiveOwners d) D.labels.2 (fun i => o (finCongr eq.symm i)) ∧
        StrictArcFamily (fun i => o (finCongr eq.symm i)) d t' := by
    subst b;exact ⟨t,list,arc⟩
  obtain ⟨t,list,arc⟩ := casted hb D.owner D.turns D.listed D.arcs
  intro s x xn bad
  have count := D.incidences.face_count
  obtain ⟨z,pay,low⟩ := actual_rows D M list arc s x xn bad (by omega)
  exact excluded ch z r (pow_le_pow_left₀ M.covering.1 hu 2) low pay

end
end DiskCovering.N29.Lower.B15.Classification.FifteenStrip
