module

public import DiskCovering.N29.Lower.B16.ChordAll
public import DiskCovering.N29.Lower.B16.Block
meta import DiskCovering.N29.Lower.B16.ChordAll
meta import DiskCovering.N29.Lower.B16.Block

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners rimEdges)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open Residual.Bridge.Receiver.BridgeLeaf (steps NoChord)
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {Q : Finset (Fin n)}

abbrev Role := Fin 3
def role (i j k : Slot) : Role := if outside i j k then 0 else if k=i ∨ k=j then 1 else 2
def base (t : Role) : ℚ := if t=2 then 0 else ordinary+extra (decide (t=1))
def bill (t : Role) (u : ℝ) := if t=2 then 0 else cost (decide (t=1)) u

private theorem seats : ∀ i j : Slot,steps i j=2 → (∑ k,base (role i j k))=15*ordinary+2*endFee := by native_decide
private theorem ends : ∀ i j : Slot,steps i j=2 → i≠j ∧ ¬outside i j i ∧ ¬outside i j j := by native_decide
private theorem tipRole : ∀ i j k : Slot,steps i j=2 → role i j k=2 → k=i+1 := by native_decide

theorem charge_sum (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (st : steps i j=2) :
    44*Real.pi ≤ ∑ k,bill (role i j k) (DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.SharpShell.scale d (ownerAt D hb k)) := by
  let B := stepFoot D hb
  let J := jumpFoot D hb
  let C := fun k => (if outside i j k then 2*B k else 0)+(if k=i then B i+J i else 0)+(if k=j then B j+J j else 0)
  obtain ⟨ne,oi,oj⟩ := ends i j st
  have eq (k : Slot) : bill (role i j k) (DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.SharpShell.scale d (ownerAt D hb k))=22*C k := by
    by_cases atI : k=i
    · subst k
      norm_num [bill,role,oi,ne,C,cost,weight,B,J,stepFoot,jumpFoot,DiskCovering.N29.Lower.Classification.EightPrice.footprintAt]; ring
    by_cases atJ : k=j
    · subst k
      norm_num [bill,role,oj,ne.symm,C,cost,weight,B,J,stepFoot,jumpFoot,DiskCovering.N29.Lower.Classification.EightPrice.footprintAt]; ring
    by_cases outside' : outside i j k <;>
      norm_num [bill,role,outside',atI,atJ,C,cost,weight,B,J,stepFoot,jumpFoot,DiskCovering.N29.Lower.Classification.EightPrice.footprintAt]; ring
  have sum : 2*Real.pi≤∑ k,C k := by
    simpa [C,B,J,Finset.sum_add_distrib,add_assoc] using pruned_budget D hb M hu edge (Or.inl st)
  simp_rw [eq]; rw [←Finset.mul_sum]; linarith only [sum]

/-- A two-step OO chord is incompatible with the original nine distinct
supporters and the physical central area of either actual block size. -/
theorem no_two (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) {v o : Fin 9→Fin n} {a : Lifts 9}
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (forward : ∀ i,0≤(a i).val) (inj : Function.Injective o)
    (upper : DiskCovering.N29.Lower.Classification.SharpShell.total d v≤15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (two : steps i j=2) : False := by
  let source := ownerAt D hb
  let u := fun k => DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.SharpShell.scale d (source k)
  let δ := fun l : Fin 9 => (a l).val
  let Z := fun l : Fin 9 => DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.SharpShell.scale d (v l)*
    DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.SharpShell.scale d (v (finRotate 9 l))*Real.sin (δ l)/2
  have total : DiskCovering.N29.Lower.Classification.SharpShell.total d v=∑ l,Z l := by
    rw [DiskCovering.N29.Lower.Classification.SharpShell.total,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro l _
    rw [G.2.1 l]; dsimp [Z,δ,DiskCovering.N29.Lower.Classification.EightPrice.radialAt]; ring
  have actual := (rim16 D hb).2.1
  have own (k : Slot) : source k∈positiveOwners d := actual ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have select (l : Fin 9) : ∃ k,source k=o l := by
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (actual.symm ▸ L.2.2.1 l)
    exact ⟨k,eq⟩
  choose f label using select
  have fi : Function.Injective f := fun l k eq => inj ((label l).symm.trans ((congrArg source eq).trans (label k)))
  have qr : (DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)*r≤1 := by norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale,Root.cap] at hu ⊢; linarith
  have domain (k : Slot) : Exact.Interval.Contains DiskCovering.N29.Lower.Classification.SharpShell.vDomain (u k) := by
    simpa [u,DiskCovering.N29.Lower.Classification.SharpShell.vDomain,Exact.Interval.Contains] using DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at
      (show 0≤(DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ) by norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale]) M qr (own k)
  have bound := step_limit (D:=D) M W hu L G (DiskCovering.N29.Lower.Classification.SignedShellArea.shell_pos (D:=D) L M W hu)
  have localFee (k : Slot) : bill (role i j k) (u k)+19*(∑ l∈DiskCovering.N29.Lower.Classification.NinePair.fiber f k,δ l)-
      (∑ l∈DiskCovering.N29.Lower.Classification.NinePair.fiber f k,Z l) ≤ (base (role i j k):ℝ)+((DiskCovering.N29.Lower.Classification.NinePair.fiber f k).card:ℝ)*(supporter:ℝ) := by
    by_cases nonempty : (DiskCovering.N29.Lower.Classification.NinePair.fiber f k).Nonempty
    · obtain ⟨l,hl⟩ := nonempty
      have fk := (Finset.mem_filter.mp hl).2
      have singleton : DiskCovering.N29.Lower.Classification.NinePair.fiber f k={l} := by
        ext x
        simp only [DiskCovering.N29.Lower.Classification.NinePair.fiber,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
        exact ⟨fun h => fi (h.trans fk.symm),fun h => h.symm ▸ fk⟩
      have who : o l=source k := (label l).symm.trans (congrArg source fk)
      have keep : role i j k≠2 := by
        intro bad
        have tip := tipRole i j k two bad
        have vs := Finset.mem_image_of_mem v (Finset.mem_univ l)
        rw [L.2.1] at vs
        have non : v l∉positiveOwners d := Finset.disjoint_left.mp A.nonowners (Finset.mem_filter.mp vs).1
        have ne : o l≠v l := fun e => non (e ▸ L.2.2.1 l)
        have h := adjacent_of_face (L.2.2.2 l) ne (by simp) (by simp)
        rw [who,tip] at h
        rcases ear_tip D hb edge two (v l) h with e|e <;> exact non (e.symm ▸ own _)
      have angle : Exact.Interval.Contains DiskCovering.N29.Lower.Classification.SharpShell.dDomain (δ l) := by
        unfold Exact.Interval.Contains DiskCovering.N29.Lower.Classification.SharpShell.dDomain
        change ((0:ℚ):ℝ) ≤ (a l).val ∧ (a l).val ≤ ((41/50:ℚ):ℝ)
        norm_num
        exact ⟨forward l,by linarith only [(abs_le.mp (bound l)).2]⟩
      obtain ⟨x,R,xx,F⟩ := DiskCovering.N29.Lower.Classification.SignedShellArea.face_at (D:=D)
        (show 0≤(DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ) by norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale]) L G M qr l
      rw [who] at F
      have h := used fees (decide (role i j k=1)) (domain k) angle F
      rw [xx] at h
      simp [singleton,bill,base,keep,Z,δ] at h ⊢
      linarith only [h]
    · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
      by_cases skip : role i j k=2
      · simp [empty,bill,base,skip]
      · simpa [empty,bill,base,skip] using unused (decide (role i j k=1)) (domain k)
  have all := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => localFee k)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    ←Finset.sum_mul,DiskCovering.N29.Lower.Classification.NinePair.sum_fiber,DiskCovering.N29.Lower.Classification.NinePair.count_fiber] at all
  have seat : (∑ k,(base (role i j k):ℝ))=((15*ordinary+2*endFee:ℚ):ℝ) := by exact_mod_cast seats i j two
  have angle : (∑ l,δ l)=2*Real.pi := G.1
  have gain := charge_sum (D:=D) (hb:=hb) M hu edge two
  change 44*Real.pi≤∑ k,bill (role i j k) (u k) at gain
  rw [seat,angle,←total] at all
  norm_num [ordinary,endFee,supporter,DiskCovering.N29.Lower.Classification.OriginalArea.faceCap] at all upper
  linarith only [all,upper,gain,Real.pi_gt_d6]

theorem rim_side (i : Slot) : ({ownerAt D hb i,ownerAt D hb (nextOwner i)}:Finset (Fin n))∈rimEdges D.labels.2 := by
  rw [(rim16 D hb).2.2,rimEdges,Finset.image_image]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem rim_neighbors (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (W : CountWindow d r) (hu : r≤(Root.cap:ℝ)) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hs : P.size=9) {v o : Fin 9→Fin n} {a : Lifts 9}
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) (forward : ∀ i,0≤(a i).val) (inj : Function.Injective o)
    (upper : DiskCovering.N29.Lower.Classification.SharpShell.total d v≤15*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-1/3) {i j : Slot}
    (adj : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) : j=nextOwner i ∨ i=nextOwner j := by
  have side (u w : Slot) (e : ownerAt D hb w∈neighbors D.labels.1 (ownerAt D hb u)) (s : steps u w≤2) :
      w=nextOwner u := by
    have ne : u≠w := fun h => not_self _ _ (h ▸ e)
    rcases (by decide : ∀ u w : Slot,u≠w → steps u w≤2 → w=nextOwner u ∨ steps u w=2) u w ne s with yes|two
    · exact yes
    · exact (no_two A M W hu L G forward inj upper e two).elim
  rcases two_shell_chord A M W hu P M.count_le hs adj with x|y
  · exact Or.inl (side i j adj x)
  · exact Or.inr (side j i (neighbor_symm adj) y)

def Near (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) :=
  ∀ i j : Slot,ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i) → j=nextOwner i ∨ i=nextOwner j

theorem no_chord (H : Near D hb) : NoChord D := by
  let o := ownerAt D hb
  have actual := (rim16 D hb).2.1
  intro edge E S
  obtain ⟨f,_,pair⟩ := Finset.mem_biUnion.mp E
  obtain ⟨_,card⟩ := Finset.mem_powersetCard.mp pair
  obtain ⟨x,y,xy,eq⟩ := Finset.card_eq_two.mp card
  subst edge
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (actual.symm ▸ S (Finset.mem_insert_self x _))
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (actual.symm ▸ S (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  rcases H i j (mem_neighbors.mpr E) with h|h
  · rw [h]; exact rim_side _
  · rw [h,Finset.pair_comm]; exact rim_side _

theorem no_owner_face (H : Near D hb) (f : Finset (Fin n)) (hf : f∈D.labels.1) : ¬f⊆positiveOwners d := by
  let o := ownerAt D hb
  have actual := (rim16 D hb).2.1
  intro sub
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := Finset.card_eq_three.mp (D.incidences.faces f hf).1
  subst f
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (actual.symm ▸ sub (Finset.mem_insert_self a _))
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (actual.symm ▸ sub (show b∈({o i,b,c}:Finset (Fin n)) by simp))
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (actual.symm ▸ sub (show c∈({o i,o j,c}:Finset (Fin n)) by simp))
  have ij := H i j (adjacent_of_face hf ab (by simp) (by simp))
  have ik := H i k (adjacent_of_face hf ac (by simp) (by simp))
  have jk := H j k (adjacent_of_face hf bc (by simp) (by simp))
  exact (by native_decide : ∀ i j k : Slot,(j=nextOwner i ∨ i=nextOwner j) →
    (k=nextOwner i ∨ i=nextOwner k) → (k=nextOwner j ∨ j=nextOwner k) → False) i j k ij ik jk

/-- The sole exterior site and its actual nonowner neighbor, including
both true bridge faces and the original side-face degree identity. -/
def Attached (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (x y : Fin n) : Prop :=
  Residual.Bridge.Receiver.BridgeLeaf.rest (positiveOwners d) Q={x} ∧ y∈Q ∧
    Q.filter (fun j => j∈neighbors D.labels.1 x)={y} ∧
    y∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ∧
    3≤((positiveOwners d).filter (fun j => j∈neighbors D.labels.1 x)).card ∧
    2≤(Residual.Bridge.Receiver.BridgeLeaf.sideFaces D.labels.1 (positiveOwners d) x).card ∧
    (Residual.Bridge.Receiver.BridgeLeaf.sideFaces D.labels.1 (positiveOwners d) x).card+2=(neighbors D.labels.1 x).card ∧
    ∃ a∈positiveOwners d,∃ b∈positiveOwners d,a≠b ∧
      ({x,y,a}:Finset (Fin n))∈D.labels.1 ∧ ({x,y,b}:Finset (Fin n))∈D.labels.1

theorem attachment (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    {P : ShellPatch (positiveOwners d) Q D.labels.1} (block : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P)
    (owners : (positiveOwners d).card=16) (nc : NoChord D) (x : Fin n) (away : x∉Q) (outside : x∉positiveOwners d) :
    n=29 ∧ Q.card=12 ∧ ∃ y,Attached D Q x y := by
  rcases block.outer with full|⟨s,one,isolated|⟨y,mem,parent,shell,owners',sides,degree,faces⟩⟩
  · exact (away (full.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,outside⟩)).elim
  · obtain ⟨_,_,_,e,he,sub,internal⟩ := isolated
    exact (internal (nc e he sub)).elim
  · have xx : x∈Residual.Bridge.Receiver.BridgeLeaf.rest (positiveOwners d) Q := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ x,fun h => (Finset.mem_union.mp h).elim away outside⟩
    have xs := Finset.mem_singleton.mp (one ▸ xx)
    subst s
    have budget := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q∪positiveOwners d))
    change (Residual.Bridge.Receiver.BridgeLeaf.rest (positiveOwners d) Q).card+(Q∪positiveOwners d).card=(Finset.univ:Finset (Fin n)).card at budget
    rw [one,Finset.card_singleton,Finset.card_union_of_disjoint A.nonowners,owners,Finset.card_univ,Fintype.card_fin] at budget
    have lo := block.size.1
    have top := M.count_le
    exact ⟨by omega,by omega,y,one,mem,parent,shell,owners',sides,degree,faces⟩

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
