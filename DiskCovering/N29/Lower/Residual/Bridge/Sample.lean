module

public import DiskCovering.N29.Lower.Residual.Bridge.Turns

@[expose] public section

/-! One written Q=11 bridge-leaf branch, from the offline certificate generator.
The fixed-parent word is (0,3,1,0,1,1,1,1,3,3,3). Its sorted true face
rows 0,1,18 are (0,1,14), (0,8,10), (7,8,24). The original rings have
owner labels 10+t and the original switch t precedes owner t+1. -/
namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical
noncomputable section

/-- Three concrete physical SSO faces suffice to cut this branch.
All further 25 faces of the same source word are unnecessary. -/
theorem word_03101111333_impossible {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (hc : covers n d r) (hU : r≤(Root.cap:ℝ))
    (hb : (positiveOwners d).card=17) (v : Fin 9 ↪ Fin n)
    (nonowner : ∀ j,v j∉positiveOwners d)
    (first : ({v 0,v 1,D.owner (finCongr hb.symm 4)}:Finset (Fin n))∈D.labels.1)
    (join : ({v 0,v 8,D.owner (finCongr hb.symm 0)}:Finset (Fin n))∈D.labels.1)
    (last : ({v 7,v 8,D.owner (finCongr hb.symm 14)}:Finset (Fin n))∈D.labels.1) : False := by
  let e := finCongr hb.symm
  have ne (k : Fin 9) (i : Fin 17) : v k≠D.owner (e i) := by
    intro eq
    apply nonowner k
    rw [eq]
    exact (Finset.ext_iff.mp D.listed.2.1 _).mp
      (Finset.mem_image_of_mem D.owner (Finset.mem_univ (e i)))
  have step : cycleNext (e 4)=e 5 := by
    apply Fin.ext
    change (4+1)%(positiveOwners d).card=5
    norm_num [hb]
  have first' : ({v 0,v 1,D.owner (e 4)} : Finset (Fin n)) ∈ D.labels.1 := first
  have last' : ({v 7,v 8,D.owner (e 14)} : Finset (Fin n)) ∈ D.labels.1 := last
  have u : reaches D (v 0) (e 5) := Or.inr ⟨e 4,step,adjacent_of_face first' (ne 0 4) (by simp) (by simp)⟩
  have w : reaches D (v 8) (e 14) := Or.inl (adjacent_of_face last' (ne 8 14) (by simp) (by simp))
  have adj : v 8∈neighbors D.labels.1 (v 0) := adjacent_of_face join (v.injective.ne (by decide)) (by simp) (by simp)
  have no := forbidden_span D hc hU hb true (x:=v 0) (y:=v 8) adj u w
  have span : steps (e 5) (e 14)=9 := by change (14+(positiveOwners d).card-5)%(positiveOwners d).card=9; norm_num [hb]
  apply no
  change 8≤steps (e 5) (e 14) ∧ steps (e 5) (e 14)≤9
  norm_num [span]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf
