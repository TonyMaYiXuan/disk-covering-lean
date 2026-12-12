module

public import DiskCovering.N29.Lower.B17.Central.AnnularOriginal
meta import DiskCovering.N29.Lower.B17.Central.AnnularOriginal

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven K11.Classification.SeventeenEleven.Ear
noncomputable section

def masks : List (Finset Slot) :=
  ∅::(List.finRange 17).flatMap (fun a=>({a}:Finset Slot)::(List.finRange 17).map (fun b=>{a,b}))

theorem listed {S : Finset Slot} (h : S.card≤2) : S∈masks := by
  by_cases empty : S=∅
  · rw [empty];exact List.mem_cons_self
  have pos:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  by_cases one : S.card=1
  · obtain ⟨a,rfl⟩:=Finset.card_eq_one.mp one
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,List.mem_finRange _,List.mem_cons_self⟩)
  · obtain ⟨a,b,_,rfl⟩:=Finset.card_eq_two.mp (show S.card=2 by omega)
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,List.mem_finRange _,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,List.mem_finRange _,rfl⟩)⟩)

def clean (S : Finset Slot) : Prop := ∀ i∈S,tip i∉S
instance (S : Finset Slot) : Decidable (clean S) :=
  Finset.decidableDforallFinset (p:=fun i _ => tip i∉S)
def source (S : Finset Slot) (i : Slot) := if i-1∈S then i-1 else i
def before (S : Finset Slot) (i : Slot) := if i-2∈S then i-2 else i-1
def visible (S : Finset Slot) (i : Slot) := if i∈S then tip i else i
def hasSide (S : Finset Slot) (i k : Slot) := i∉S ∧ k∈K11.Classification.SeventeenEleven.Ear.Many.ends S (source S i)

instance (S : Finset Slot) (i k : Slot) : Decidable (hasSide S i k) :=
  inferInstanceAs (Decidable (i∉S ∧ k∈K11.Classification.SeventeenEleven.Ear.Many.ends S (source S i)))

def arrivals (S : Finset Slot) (k : Slot) :=
  Finset.univ.filter (fun i=>decide (hasSide S i k))

/-- The two clipped outer SOO faces on either side of an original kept
owner. At a removed tip neither is incident. There can be two disjoint ears. -/
def clipLaw (S : Finset Slot) := clean S → ∀ k : Slot,
    (if k∈K11.Classification.SeventeenEleven.Ear.Many.kept S then arrivals S k={visible S (before S k),visible S k} ∧
      visible S (before S k)≠visible S k ∧ source S (visible S k)=k ∧
      source S (visible S (before S k))=before S k ∧
      source S (k-1)=before S k ∧ source S k=k
     else arrivals S k=∅ ∧ source S (k-1)=source S k)

instance (S : Finset Slot) : Decidable (clipLaw S) := by unfold clipLaw;infer_instance
private theorem mask_laws : masks.all (fun S=>decide (clipLaw S))=true := by native_decide
theorem clip_lookup (S : Finset Slot) (m : S∈masks) : clipLaw S :=
  of_decide_eq_true (List.all_eq_true.mp mask_laws _ m)

theorem owner_selection (S : Finset Slot) (hi : S.card≤2) (cl : clean S) (F : Frame) (k : Slot) (x : ShellSlot) :
    (∑ i : Slot,if hasSide S i k ∧ F.side (source S i)=x then 1 else 0)=
    (if k∈K11.Classification.SeventeenEleven.Ear.Many.kept S then (if F.side (source S (k-1))=x then 1 else 0)+(if F.side (source S k)=x then 1 else 0) else 0) := by
  have eq : (∑ i : Slot,if hasSide S i k ∧ F.side (source S i)=x then 1 else 0)=
      ∑ i∈arrivals S k,if F.side (source S i)=x then 1 else 0 := by
    rw [arrivals,Finset.sum_filter];apply Finset.sum_congr rfl
    intro i _;by_cases h : hasSide S i k <;> simp [h]
  rw [eq]
  have H:=clip_lookup S (listed hi) cl k
  by_cases whereK : k∈K11.Classification.SeventeenEleven.Ear.Many.kept S
  · rw [ite_eq_left whereK] at H ⊢
    obtain ⟨hit,ne,s1,s0,p0,p1⟩:=H
    rw [hit,Finset.sum_insert (by simpa only [Finset.mem_singleton] using ne),Finset.sum_singleton,s0,s1,p0,p1]
  · rw [ite_eq_right whereK] at H ⊢;simp [H.1]

end
end DiskCovering.N29.Lower.B17.Central.Classification.SeventeenCentral.Annular
