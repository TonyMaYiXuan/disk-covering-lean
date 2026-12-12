module

public import DiskCovering.N29.Lower.B17.Bridge.Star
public import DiskCovering.N29.Lower.B17.K11.ManyLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.Classification.OriginalAngles DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {Q : Finset (Fin n)}

def outerRows (D : PhysicalDiagram d mark r) :=
  D.labels.1.filter (fun f => 1<(f∩positiveOwners d).card)

/-- Exact accounting of SOO plus OOO on the clipped original cycle. Every
retained side contributes its own SOO and each skipped tip its own OOO. -/
theorem outer_count (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (short : K10.Classification.SeventeenTen.BridgeEars.short D hb) : (outerRows D).card=17 := by
  have upper := K10.Classification.SeventeenTen.BridgeEars.budget D (K10.Classification.SeventeenTen.BridgeEars.enough D hb short)
  rw [hb] at upper
  apply Nat.le_antisymm upper
  have ordinary : K11.Classification.SeventeenEleven.Ear.Many.Ordinary D hb := (enumerate D hb P A short).1
  obtain ⟨E⟩ := K11.Classification.SeventeenEleven.Ear.Many.packet D hb ordinary
  let O := positiveOwners d
  let S := origins D hb
  let K := K11.Classification.SeventeenEleven.Ear.Many.kept S
  let o := ownerAt D hb
  let g := triangle D hb
  let f := K11.Classification.SeventeenEleven.Ear.Many.face E
  let e := fun i => (K11.Classification.SeventeenEleven.Ear.Many.ends S i).image o
  have own {j : Slot} : o j∈O := by
    change ownerAt D hb j∈positiveOwners d
    rw [←(rim17 D hb).2.1]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have es (i : Slot) : e i⊆O := by intro x h;obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h;exact own
  have et (i : Slot) : (e i).card=2 := by
    rw [Finset.card_image_of_injective _ (rim17 D hb).1]
    have v := (by decide : ∀ k : Slot,k≠k+1 ∧ k≠k+2) i
    by_cases h : i∈S <;> simp [K11.Classification.SeventeenEleven.Ear.Many.ends,K11.Classification.SeventeenEleven.Ear.Many.next,tip,nextOwner,h,v.1,v.2,show i+1+1=i+2 by abel]
  have fi (i : Slot) (m : i∈K) : f i∩O=e i := by
    ext x
    change (x∈insert (E.w i) (e i)∩O) ↔ x∈e i
    simp only [Finset.mem_inter,Finset.mem_insert]
    constructor
    · rintro ⟨rfl|hit,ox⟩
      · exact (E.non i m ox).elim
      · exact hit
    · intro h;exact ⟨Or.inr h,es i h⟩
  have gs (i : Slot) : g i⊆O := by intro x h;obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp h;exact own
  have gm (i : Slot) (m : i∈S) : g i∈D.labels.1 := (Finset.mem_filter.mp m).2
  have injf : Set.InjOn f K := by
    intro i a j b eq
    have h := congrArg (fun u : Finset (Fin n) => u∩O) eq
    rw [fi i a,fi j b] at h
    exact K11.Classification.SeventeenEleven.Ear.Many.ends_injective S (Finset.image_injective (rim17 D hb).1 h)
  have injg : Function.Injective g := (Finset.image_injective (rim17 D hb).1).comp K11.Classification.SeventeenEleven.Ear.Many.starts_injective
  have dis : Disjoint (K.image f) (S.image g) := by
    apply Finset.disjoint_left.mpr
    intro v m m'
    obtain ⟨i,ki,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨j,sj,eq⟩ := Finset.mem_image.mp m'
    exact E.non i ki (gs j (eq.symm ▸ (Finset.mem_insert_self _ _ : E.w i∈f i)))
  have into : K.image f∪S.image g⊆outerRows D := by
    intro v m
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨i,ki,rfl⟩ := Finset.mem_image.mp m
      exact Finset.mem_filter.mpr ⟨E.actual i ki,by change 1<(f i∩O).card;rw [fi i ki,et];decide⟩
    · obtain ⟨j,sj,rfl⟩ := Finset.mem_image.mp m
      exact Finset.mem_filter.mpr ⟨gm j sj,by change 1<(g j∩O).card;rw [Finset.inter_eq_left.mpr (gs j),(D.incidences.faces _ (gm j sj)).1];decide⟩
  have c := Finset.card_le_card into
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_iff.mpr injf,Finset.card_image_of_injective _ injg,K11.Classification.SeventeenEleven.Ear.Many.size S] at c
  exact c

theorem annular_angle (D : PhysicalDiagram d mark r) (M : CappedMinimum 29 n r d)
    (hn : n=29) (hb : (positiveOwners d).card=17) (count : (outerRows D).card=17) :
    (∑ f∈row D 2,innerAngle d f)-(∑ f∈row D 1,ownerAngle d f)=2*Real.pi := by
  let F := D.labels.1
  let O := positiveOwners d
  let C := fun f : Finset (Fin n) => (f∩O).card
  have each (f : Finset (Fin n)) (m : f∈F) :
      (if C f=2 then innerAngle d f else 0)-(if C f=1 then ownerAngle d f else 0)=
        innerAngle d f-(if 1<C f then 0 else Real.pi) := by
    have sz := (D.incidences.faces f m).1
    have parts := Finset.card_sdiff_add_card_inter f O
    change (f\O).card+C f=f.card at parts
    have split : innerAngle d f+ownerAngle d f=Real.pi := by
      rw [innerAngle,ownerAngle,←Finset.sum_union (Finset.disjoint_sdiff_inter f O),Finset.sdiff_union_inter]
      exact DiskCovering.N29.Lower.Classification.OriginalAngles.face D M m
    by_cases two : C f=2
    · simp [two]
    by_cases one : C f=1
    · simp [one];linarith only [split]
    by_cases high : 1<C f
    · have empty : f\O=∅ := Finset.card_eq_zero.mp (by omega)
      have iz : innerAngle d f=0 := by change (∑ j∈f\O,corner d f j)=0;rw [empty,Finset.sum_empty]
      simp [one,two,high,iz]
    · have empty : f∩O=∅ := Finset.card_eq_zero.mp (by change C f=0;omega)
      have oz : ownerAngle d f=0 := by change (∑ j∈f∩O,corner d f j)=0;rw [empty,Finset.sum_empty]
      simp [one,two,high,oz] at split ⊢
      linarith only [split]
  have fc := D.incidences.face_count
  change F.card+(positiveOwners d).card+2=2*n at fc
  have low := F.card_filter_add_card_filter_not (fun f => 1<C f)
  change (outerRows D).card+(F.filter (fun f => ¬1<C f)).card=F.card at low
  have num : (F.filter (fun f => ¬1<C f)).card=22 := by omega
  have tax : (∑ f∈F,if 1<C f then (0:ℝ) else Real.pi)=22*Real.pi := by
    have lift (f) : (if 1<C f then (0:ℝ) else Real.pi)=(if ¬1<C f then Real.pi else 0) := by by_cases h : 1<C f <;> simp [h]
    simp_rw [lift];rw [←Finset.sum_filter,Finset.sum_const,num,nsmul_eq_mul];norm_num
  have nc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
  rw [hb,Finset.card_univ,Fintype.card_fin] at nc
  have inner : (Finset.univ \ positiveOwners d).card=12 := by omega
  have angle := inner_total (D:=D) M
  rw [inner] at angle
  change (∑ f∈F.filter (fun f => C f=2),innerAngle d f)-(∑ f∈F.filter (fun f => C f=1),ownerAngle d f)=_
  rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib,Finset.sum_congr rfl each,Finset.sum_sub_distrib,tax]
  change (∑ f∈D.labels.1,innerAngle d f)-22*Real.pi=_
  rw [angle];norm_num;ring

end
end DiskCovering.N29.Lower.B17.Bridge.Classification.SeventeenBridgeCorner
