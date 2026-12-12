module

public import DiskCovering.N29.Lower.B15.Bridge.Incidence

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim onBlock singles)
open Geometry.Basic (length)

/-- A complete exact row count pays the same count's lower and upper
requirements at every prefix of the original sequence, including the
prefix just before the last site. -/
theorem prefixRoom (m : Word) (len : m.length=10) (f : Mask→Bool) (need h : Nat)
    (last : room m f need=true) : room (m.take h) f need=true := by
  have budget := of_decide_eq_true last
  change (m.filter f).length≤need ∧ need≤(m.filter f).length+(10-m.length) at budget
  have split : ((m.take h).filter f).length+((m.drop h).filter f).length=(m.filter f).length := by
    rw [←List.length_append,←List.filter_append,List.take_append_drop]
  have tail := List.length_filter_le f (m.drop h)
  have total : (m.take h).length+(m.drop h).length=m.length := by rw [←List.length_append,List.take_append_drop]
  unfold room
  apply decide_eq_true
  omega

theorem prefixOK (tri : Bool) (m : Word) (len : m.length=10) (last : admissible tri m=true) (h : Nat) :
    admissible tri (m.take h)=true := by
  simp only [admissible,Bool.and_eq_true_iff,List.all_eq_true] at last ⊢
  obtain ⟨⟨singles,pairs⟩,shells⟩ := last
  refine ⟨⟨fun j hj => prefixRoom m len _ _ h (singles j hj),?_⟩,?_⟩
  · intro i hi j hj
    cases e : dd tri i j with
    | false => simp
    | true =>
      have exactCount := pairs i hi j hj
      simpa only [e,Bool.not_true,Bool.false_or] using
        (prefixRoom m len _ _ h (by simpa [e] using exactCount))
  · intro i hi j hj
    by_cases e : ss tri i j=true
    · by_cases inside : i.val<(m.take h).length ∧ j.val<(m.take h).length
      · have taken : (m.take h).length≤h := by simp [List.length_take]
        have whole : i.val<m.length ∧ j.val<m.length := by rw [len];exact ⟨i.isLt,j.isLt⟩
        have a : tag (m.take h) i=tag m i := by
          simp only [tag,List.getElem?_take_of_lt (inside.1.trans_le taken)]
        have b : tag (m.take h) j=tag m j := by
          simp only [tag,List.getElem?_take_of_lt (inside.2.trans_le taken)]
        simp only [e,inside,Bool.true_and,a,b]
        simpa only [e,whole,decide_true,Bool.true_and,Bool.not_true,Bool.false_or] using shells i hi j hj
      · simp only [inside,decide_false,Bool.and_false,Bool.not_false,Bool.true_or]
    · simp [Bool.eq_false_iff.mpr e]

theorem route_full {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {u : Vertex→Fin n}
    (inj : Function.Injective u) (tri : Bool) (m : Word)
    (edges : ∀ x y,edge tri m x y=true ↔ Edge u D.labels.1 x y)
    (clique : ∀ x y z : Vertex,x≠y → y≠z → z≠x → Edge u D.labels.1 x y → Edge u D.labels.1 y z → Edge u D.labels.1 z x →
      Faces u (onBlock D.labels.1 Q) x y z)
    (size : (onBlock D.labels.1 Q).card=14) (len : m.length=10)
    (exactCounts : admissible tri m=true) (sideCounts : full tri m=true) :
    ∃ p : Pose,Finset.univ.image (namedFace p u)=onBlock D.labels.1 Q :=
  routed inj tri m edges clique size len (fun k _ _ => prefixOK tri m len exactCounts k) sideCounts

end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
