module

public import DiskCovering.N27.Lower.B17.Area17.StarRows

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.Star

open PhaseClosure UnitDiskVoronoi

def vertex (v : Nat) : Fin 10 := ⟨v%10,Nat.mod_lt _ (by decide)⟩

def triangle (i : Fin 2002) (k : Nat) : Prop :=
  let a := vertex (k/100)
  let b := vertex ((k/10)%10)
  let c := vertex (k%10)
  let g := OneDeepCoreFramesNineData.original i
  centralIndices k=[a.val,b.val,c.val] ∧ g.adj a b=true ∧ g.adj b c=true ∧ g.adj c a=true

instance (i : Fin 2002) (k : Nat) : Decidable (triangle i k) := by
  unfold triangle
  infer_instance

def acceptsCore (i : Fin 2002) : Bool :=
  StarRows.certified.val.any (fun keys => keys.all (fun k => decide (triangle i k)))

noncomputable section

variable {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)

def ActualCore (i : Fin 2002) : Prop :=
  ∀ a b : Fin 10,(OneDeepCoreFramesNineData.original i).adj a b=true ↔
    VoronoiAdjacent C.centers
      (P.physical (OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 a))
      (P.physical (OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 b))

theorem excluded_core (h : Goals.InParent C Goals.fourth) (hw : P.word=word)
    (i : Fin 2002) (adj : ActualCore P i) (paid : acceptsCore i=true) : False := by
  obtain ⟨xs,hx,all⟩ := List.any_eq_true.mp paid
  have hc : C.ownerCycle.count=17 := C.ownerCycle_count.trans h.1
  have hk : P.D.size=9 := P.D.size_eq_shell_card.trans h.2.1
  apply StarRows.certified.property xs hx P hc h.2.2.1 hw
  intro k mem
  obtain ⟨ids,ab,bc,ca⟩ := (of_decide_eq_true (List.all_eq_true.mp all k mem) : triangle i k)
  exact face_of_core P hc hk h.2.2.1 i adj k _ _ _ ids ab bc ca

def Paid : Prop :=
  P.word=word ∧ ∃ i : Fin 2002, ActualCore P i ∧ acceptsCore i=true

theorem excluded (h : Goals.InParent C Goals.fourth) (paid : Paid P) : False := by
  obtain ⟨hw,i,hi,hp⟩ := paid
  exact excluded_core P h hw i hi hp

end
end DiskCovering.N27.Classification.Area17.Star
