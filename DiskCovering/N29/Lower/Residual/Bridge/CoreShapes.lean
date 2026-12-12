module

public import DiskCovering.N29.Lower.Residual.Bridge.DeepFans
public import DiskCovering.N29.Lower.Residual.Bridge.CoreAlignment
meta import DiskCovering.N29.Lower.Residual.Bridge.DeepFans
meta import DiskCovering.N29.Lower.Residual.Bridge.CoreAlignment

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open scoped Classical
noncomputable section

def shared (j : S) : Finset C := {9,10,shellNode j}
def facesAt (E : Finset S) (i : S) (k : ℕ) : Finset (Finset C) :=
  (E.image (twoStepFace shellNode) ∪ (live E).image
    (fun j => coreFace E shellNode j (if j∈coreArc E i k then 9 else 10))) ∪
      {shared i,shared (advance E i k)}

def sourceFace (p : Shape) (b : Bool) (u : S) (swap : Bool) (w : W) :=
  Finset.univ.image (fun t : Fin 3 => changeSite b u swap (siteId p w t))

/- Every genuine 4+4 DSS split with one ear, or 4+5 split without
ears, supplies all eleven faces of one of the three original port shapes. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem three_shapes : ∀ E : Finset S,E.card≤1 → ∀ i∈live E,∀ k : Fin 6,
    4≤k.val → 4+k.val+E.card≤9 →
    ∃ p b u swap,∀ j,sourceFace p b u swap j∈facesAt E i k.val := by native_decide

private theorem compose (b c : Bool) (u v : S) (swap : Bool) :
    ∃ a w,∀ j,changeSite b u false (changeSite c v swap j)=changeSite a w swap j :=
  (by decide : ∀ (b c : Bool) (u v : S) (swap : Bool),∃ a w,∀ j,
    changeSite b u false (changeSite c v swap j)=changeSite a w swap j) b c u v swap

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}
variable {R : Physical D x g} {f : Bool}

theorem fit_of_six (L : Central R f Q) (T : Remaining D Q hb x) (mirror : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (Wn : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (hx : 6≤(neighbors D.labels.1 (L.label 9)).card) (hy : 6≤(neighbors D.labels.1 (L.label 10)).card) :
    ∃ p b u swap,Fits L p b u swap := by
  obtain ⟨v,o,labels,ears,ordering⟩ := physical_fans L T A M Wn hu hn P hs
  obtain ⟨b,u,eqv⟩ := aligned R T f mirror A P hs labels
  let F := onBlock D.labels.1 Q
  let B := earStarts F v
  let k := (starOnly F (L.label 9) (L.label 10)).card
  obtain ⟨i,im,fan,first,last⟩ := ordering
  obtain ⟨_,_,dx,dy,total⟩ := counts L T A P hs
  change k+2=(neighbors D.labels.1 (L.label 9)).card at dx
  let l := (starOnly F (L.label 10) (L.label 9)).card
  change l+2=(neighbors D.labels.1 (L.label 10)).card at dy
  change k+l+(F.filter (fun s => s⊆Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card=9 at total
  have num : B.card=(F.filter (fun s => s⊆Classification.Eighteen.shell Q (positiveOwners d) D.labels.1)).card := ears.2.2.1
  have left : 4≤k := by omega
  have right : 4+k+B.card≤9 := by omega
  let t : Fin 6 := ⟨k,by omega⟩
  obtain ⟨p,c,w,swap,mapped⟩ := three_shapes B (by omega) i im t left right
  let inj := fun j => L.label (changeSite b u false j)
  have shellId (j : S) : inj (shellNode j)=v j := calc
    _ = L.label (shellNode (spin b u j)) := congrArg L.label (by simp [changeSite,shellNode,j.isLt])
    _ = inside R f (spin b u j) := L.same _
    _ = v j := (eqv j).symm
  have nine : inj 9=L.label 9 := by norm_num [inj,changeSite]
  have ten : inj 10=L.label 10 := by norm_num [inj,changeSite]
  have yes (s : Finset C) (m : s∈facesAt B i k) : s.image inj∈F := by
    simp only [facesAt,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (m|m)|m|m
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
      simpa [twoStepFace,shellId] using (Finset.mem_filter.mp hj).2
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
      have actual := fan j hj
      change ({v j,v (coreNext B j),if j∈coreArc B i k then L.label 9 else L.label 10}:Finset (Fin n))∈F at actual
      by_cases sel : j∈coreArc B i k <;> simpa [coreFace,sel,shellId,nine,ten] using actual
    · subst s;simpa [shared,shellId,nine,ten] using first
    · subst s;simpa [shared,shellId,nine,ten] using last
  obtain ⟨a,z,matchAll⟩ := compose b c u w swap
  refine ⟨p,a,z,swap,fun j => ?_⟩
  have actual := yes _ (mapped j)
  rw [sourceFace,Finset.image_image] at actual
  have eq : inj ∘ (fun t => changeSite c w swap (siteId p j t)) =
      (fun t => L.label (changeSite a z swap (siteId p j t))) := by
    funext t
    exact congrArg L.label (matchAll (siteId p j t))
  rw [eq] at actual
  exact actual

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port
