module

public import DiskCovering.N29.Lower.B16.Sole.FanLedger
public import DiskCovering.N29.Lower.B16.Sole.RimMeasure
public import DiskCovering.N29.Lower.B16.Leaf.Rows

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped BigOperators Classical Fin.NatCast
noncomputable section
variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

theorem source_apex (A : Full D Q v o) (B : Autonomous d mark r D.labels Q) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (j : Fin m) (t : ℕ) (active : t<W.g j) :
    apex A hb (W.start+((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt W.g j.val+t:ℕ):O))=v (W.perm j) := by
  let i:=W.start+((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt W.g j.val+t:ℕ):O)
  let z:=v (W.perm j)
  let u:=ownerAt D hb
  obtain ⟨w,_,_,uniq⟩:=Leaf.Classification.SixteenLeaf.rim_thirds_of_no_owner_face D hb none
  have shape : ({z,u i,u (i+1)}:Finset (Fin n))∈D.labels.1:=W.faces j t active
  have original := actual A (hb := hb) i
  have uNext : ownerAt D hb (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.nextOwner i) = u (i+1) := rfl
  have same := (uniq i (triangle A hb i) original.2
    (by rw [original.1]; simp)
    (by rw [original.1,uNext]; change u (i+1) ∈ ({apex A hb i,u i,u (i+1)} : Finset (Fin n)); simp)).trans
    (uniq i {z,u i,u (i+1)} shape (by change u i ∈ _; simp) (by rw [uNext]; simp)).symm
  have mem : apex A hb i∈({z,u i,u (i+1)}:Finset (Fin n)):=same ▸ (by rw [(actual A i).1];simp)
  have own (k : O) : u k∈positiveOwners d:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have no:=outside A B (hb:=hb) i
  rcases (show apex A hb i=z ∨ apex A hb i=u i ∨ apex A hb i=u (i+1) by simpa using mem) with e|e|e
  · exact e
  · exact (no (e.symm ▸ own _)).elim
  · exact (no (e.symm ▸ own _)).elim

private def shift4 (a : O) (k : Fin 4) : O:=a+(k.val:O)
private theorem four_distinct (a : O) : Function.Injective (shift4 a):=by
  exact (show ∀ a : O,∀ i j : Fin 4,shift4 a i=shift4 a j → i=j by decide +kernel) a

theorem three (A : Full D Q v o) (B : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (size : P.size=12) (q13 : Q.card=13) (hn : n=29) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (j : Fin m) : W.g j≤3:=by
  by_contra! four
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  let pay:=debit A hb T
  let z:=v (W.perm j)
  let a:=W.start+((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.startAt W.g j.val:ℕ):O)
  have mark (s : Fin 4) : apex A hb (shift4 a s)=z:=by
    have h:=source_apex A B W none j s.val (by omega)
    simpa only [shift4,a,z,Nat.cast_add,add_assoc] using h
  obtain ⟨G,steps⟩:=fixed A B M coarse cap T pos z ⟨shift4 a 0,mark 0⟩
  let H:=Finset.univ.image (shift4 a)
  let K:=(Finset.univ:Finset O)\H
  have cardH : H.card=4 := by
    change (Finset.univ.image (shift4 a)).card = 4
    rw [Finset.card_image_of_injective _ (four_distinct a),Finset.card_univ,Fintype.card_fin]
  have cardK : K.card=12:=by simp only [K,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,cardH]
  have rows (s : Fin 4) := steps (shift4 a s) (mark s)
  have count : (∑ i∈H,pay i)=∑ s : Fin 4,pay (shift4 a s):=Finset.sum_image (four_distinct a).injOn
  have finish : (∑ i∈H,pay i)=G (shift4 a 3+1)-G (shift4 a 0):=by
    rw [count,Fin.sum_univ_four]
    have e (s : Fin 4) : pay (shift4 a s)=G (shift4 a s+1)-G (shift4 a s):=(rows s).1
    simp only [e]
    have adj : ∀ i : O,shift4 i 0+1=shift4 i 1 ∧ shift4 i 1+1=shift4 i 2 ∧ shift4 i 2+1=shift4 i 3:=by decide +kernel
    rw [(adj a).1,(adj a).2.1,(adj a).2.2];ring
  have span : -(2*(366511/100000:ℝ))≤∑ i∈H,pay i:=by
    rw [finish];linarith only [(abs_le.mp (rows 0).2.1).2,(abs_le.mp (rows 3).2.2).1]
  have plain : -(12*(2317/1000:ℝ))≤∑ i∈K,pay i:=by
    have sum:=Finset.sum_le_sum (s:=K) (fun i _=>(ordinary A B M coarse cap T pos (hb:=hb) i).le)
    simpa [pay,cardK] using sum
  have full:=Finset.sum_sdiff (f:=pay) (Finset.subset_univ H)
  have net:=balance A B P M cap T pos size q13 hn (hb:=hb)
  change (∑ i∈K,pay i)+(∑ i∈H,pay i)=∑ i,pay i at full
  change (∑ i,pay i)+2*(B17.Fan.B17Unit22.FanLedger.price:ℝ)*Real.pi≤12*(13/10+(seam:ℝ)) at net
  norm_num [B17.Fan.B17Unit22.FanLedger.price,seam] at net
  linarith only [net,full,span,plain,Real.pi_gt_d6]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
