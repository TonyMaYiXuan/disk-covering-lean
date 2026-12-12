module

public import DiskCovering.N29.Lower.Residual.Twelve.Irregular
public import DiskCovering.N29.Lower.B18.ShortChords

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
open Bridge.Receiver.BridgeLeaf (Slot nextOwner ownerAt rim17)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.Residual.Receiver00
open scoped Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9}

private theorem intersect₁ {x a b : Fin n} (hx : x∈Q) (ha : a∉Q) (hb : b∉Q) :
    ({x,a,b}:Finset (Fin n))∩Q={x} := by
  ext k; simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  aesop

private theorem intersect₂ {x y a : Fin n} (hx : x∈Q) (hy : y∈Q) (ha : a∉Q) :
    ({x,y,a}:Finset (Fin n))∩Q={x,y} := by
  ext k; simp only [Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
  aesop

def closeStep (i j : S) := i=j+1 ∨ j=i+1
instance (i j : S) : Decidable (closeStep i j) := by unfold closeStep; infer_instance
private theorem edge_step : ∀ i j u : S,({i,j}:Finset S)={u,u+1} → closeStep i j := by decide
private theorem two_step : ∀ i j k : S,i≠k → closeStep i j → closeStep j k → i=k+2 ∨ k=i+2 := by decide

/-- The original angular nine-cycle and the reconstructed 26-row annulus
use the same shell edges. Its orientation may differ; cyclic distances
one and two are transported in either direction. -/
theorem align_cycle_owners (Y : Worded A Q hb P hs) (full : Q=Finset.univ \ positiveOwners d)
    (v o : S→Fin n) (L : NineLabels (Classification.Eighteen.shell Q (positiveOwners d) A.labels.1) (positiveOwners d) A.labels.1 v o) :
    ∃ h : S≃S,(∀ i,v i=patchSite P hs (h i)) ∧ ∀ i,∃ j : S,({h i,h (i+1)}:Finset S)={j,j+1} ∧ o i=ownerAt A hb (Y.frame.support j) := by
  let w := patchSite P hs
  have wi : Function.Injective w := P.vertices.injective.comp (finCongr hs.symm).injective
  have vw : ∀ i,∃ j,v i=w j := by
    intro i
    have mem : v i∈Finset.univ.image P.vertices := by
      rw [P.vertex_set]
      change v i∈Classification.Eighteen.shell Q (positiveOwners d) A.labels.1
      rw [←L.2.1]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨s,_,eq⟩ := Finset.mem_image.mp mem
    refine ⟨finCongr hs s,?_⟩
    change v i=P.vertices ((finCongr hs).symm (finCongr hs s))
    rw [Equiv.symm_apply_apply]
    exact eq.symm
  choose p lab using vw
  have pi : Function.Injective p := fun i j eq => L.1 ((lab i).trans ((congrArg w eq).trans (lab j).symm))
  let h := Equiv.ofBijective p ⟨pi,Finite.surjective_of_injective pi⟩
  have wQ (j) : w j∈Q := (Finset.mem_filter.mp (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (finCongr hs.symm j)))).1
  have oQ (k : Fin n) (hk : k∈positiveOwners d) : k∉Q := by rw [full]; simp [hk]
  have outside (i : Slot) : ownerAt A hb i∉Q := oQ _ ((rim17 A hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨h,lab,fun i => ?_⟩
  let F : Finset (Fin n) := {v i,v (i+1),o i}
  have mem : F∈A.labels.1 := by simpa only [(by decide : ∀ i : S,finRotate 9 i=i+1)] using L.2.2.2 i
  have both : F∩Q={w (h i),w (h (i+1))} := by
    change ({v i,v (i+1),o i}:Finset (Fin n))∩Q=_
    rw [lab i,lab (i+1)]; exact intersect₂ (wQ _) (wQ _) (oQ _ (L.2.2.1 i))
  rcases (Y.faces F).mp mem with core|⟨t,eq⟩
  · exact ((oQ _ (L.2.2.1 i)) ((Finset.mem_filter.mp core).2 (by simp [F]))).elim
  · cases t with
    | inl k =>
      have sq := congrArg (fun f : Finset (Fin n) => f∩Q) eq
      simp only [vertices,Finset.image_insert,Finset.image_singleton,Y.shell,Y.geom.rim] at sq
      change ({w (Y.frame.side k),ownerAt A hb k,ownerAt A hb (nextOwner k)}:Finset (Fin n))∩Q=F∩Q at sq
      rw [intersect₁ (wQ _) (outside _) (outside _),both] at sq
      have count := congrArg Finset.card sq
      have ne := wi.ne (h.injective.ne ((by decide : ∀ j : S,j≠j+1) i))
      simp [ne] at count
    | inr j =>
      have sq := congrArg (fun f : Finset (Fin n) => f∩Q) eq
      simp only [vertices,Finset.image_insert,Finset.image_singleton,Y.shell,Y.geom.rim] at sq
      change ({w j,w (j+1),ownerAt A hb (Y.frame.support j)}:Finset (Fin n))∩Q=F∩Q at sq
      rw [intersect₂ (wQ _) (wQ _) (outside _),both] at sq
      refine ⟨j,?_,?_⟩
      · apply Finset.image_injective wi
        simpa only [Finset.image_insert,Finset.image_singleton] using sq.symm
      · have m : o i∈F := by simp [F]
        rw [←eq] at m
        simp only [vertices,Finset.image_insert,Finset.image_singleton,Y.shell,Y.geom.rim,
          Finset.mem_insert,Finset.mem_singleton] at m
        rcases m with left|middle|right
        · exact (oQ _ (L.2.2.1 i) (left.symm ▸ wQ j)).elim
        · exact (oQ _ (L.2.2.1 i) (middle.symm ▸ wQ (j+1))).elim
        · exact right

theorem align_cycle (Y : Worded A Q hb P hs) (full : Q=Finset.univ \ positiveOwners d)
    (v o : S→Fin n) (L : NineLabels (Classification.Eighteen.shell Q (positiveOwners d) A.labels.1) (positiveOwners d) A.labels.1 v o) :
    ∃ h : S≃S,(∀ i,v i=patchSite P hs (h i)) ∧ ∀ i,closeStep (h i) (h (i+1)) := by
  obtain ⟨h,lab,rows⟩ := align_cycle_owners Y full v o L
  refine ⟨h,lab,fun i => ?_⟩
  obtain ⟨j,eq,_⟩ := rows i
  exact edge_step _ _ _ eq

def EarFace (P : ShellPatch (positiveOwners d) Q A.labels.1) (hs : P.size=9) : Prop :=
  ∃ i : S,({patchSite P hs i,patchSite P hs (i+1),patchSite P hs (i+2)}:Finset (Fin n))∈onBlock A.labels.1 Q

/-- Every actual irregular internal chord gives one of the nine source
SSS triangles, in the same original shell order used by its annulus. -/
theorem ear_of_chord_aligned (hb : (positiveOwners d).card=17) (aligned : ∀ (v o : S→Fin n),
    NineLabels (Classification.Eighteen.shell Q (positiveOwners d) A.labels.1) (positiveOwners d) A.labels.1 v o →
    ∃ h : S≃S,(∀ i,v i=patchSite P hs (h i)) ∧ ∀ i,closeStep (h i) (h (i+1)))
    (aut : Autonomous d mark r A.labels Q) (M : CappedMinimum 29 n r d) (win : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (attach : n<(positiveOwners d).card+Q.card+4) (chord : ShellChord P hs) :
    EarFace P hs := by
  let w := patchSite P hs
  have num : (Classification.Eighteen.shell Q (positiveOwners d) A.labels.1).card=9 := by
    change (ownerShell Q (positiveOwners d) (diskEdges A.labels.1)).card=9
    rw [←P.vertex_set,Finset.card_image_of_injective _ P.vertices.injective,Finset.card_univ,Fintype.card_fin,hs]
  obtain ⟨v,o,a,L,G⟩ := original_nine aut hu attach num
  obtain ⟨h,lab,step⟩ := aligned v o L
  obtain ⟨i,j,nonleft,nonright,seg⟩ := chord
  have s : v (h.symm j)∈neighbors A.labels.1 (v (h.symm i)) := by
    apply mem_neighbors.mpr
    simpa only [lab,h.apply_symm_apply] using seg
  have ij : i≠j := by
    rintro rfl; exact (not_self A.labels.1 _ (mem_neighbors.mpr seg))
  have B : (positiveOwners d).card≤18 := by omega
  have short := shell_edge_span A M win hu B L G s
  have far (i j : S) : i≠j → h j=h (i+1+1) → h i=h j+2 ∨ h j=h i+2 := by
    intro ne eq
    have p := two_step (h i) (h (i+1)) (h j) (h.injective.ne ne) (step i)
    exact p (eq.symm ▸ step (i+1))
  have move (j : S) : slot j 1=j+1 ∧ slot j 2=j+1+1 := (by decide : ∀ j : S,slot j 1=j+1 ∧ slot j 2=j+1+1) j
  have compass : i=j+2 ∨ j=i+2 := by
    rcases short with x|x|x|x
    · rw [(move _).1] at x
      have q := step (h.symm i); rw [←x,h.apply_symm_apply,h.apply_symm_apply] at q
      exact (q.elim nonleft nonright).elim
    · rw [(move _).1] at x
      have q := step (h.symm j); rw [←x,h.apply_symm_apply,h.apply_symm_apply] at q
      exact (q.elim nonright nonleft).elim
    · rw [(move _).2] at x
      simpa only [h.apply_symm_apply] using far (h.symm i) (h.symm j) (h.symm.injective.ne ij) (congrArg h x)
    · rw [(move _).2] at x
      have rev := far (h.symm j) (h.symm i) (h.symm.injective.ne ij.symm) (congrArg h x)
      simpa only [h.apply_symm_apply] using rev.symm
  have own (k : S) : w k∈Q := (Finset.mem_filter.mp (P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (finCongr hs.symm k)))).1
  have rim (k : S) : ({w k,w (k+1)}:Finset (Fin n))∈diskEdges A.labels.1 := by
    let f := P.inside (finCongr hs.symm k)
    have v := P.inside_edge (finCongr hs.symm k)
    rw [Bridge.Receiver.BridgeLeaf.Trace.rotate_cast hs] at v
    exact edge_in_face (Finset.mem_filter.mp (P.inside_mem _)).1
      ((P.vertices.injective.comp (finCongr hs.symm).injective).ne ((by decide : ∀ j : S,j≠j+1) k)) v.1 v.2
  have build (k : S) (ch : ({w (k+2),w k}:Finset (Fin n))∈diskEdges A.labels.1) : EarFace P hs := by
    have nxt : k+1+1=k+2 := (by decide : ∀ j : S,j+1+1=j+2) k
    refine ⟨k,Finset.mem_filter.mpr ⟨DiskCovering.N29.Lower.Residual.Receiver.SpokeWalk.clique_face A (rim k) (by simpa only [nxt] using rim (k+1)) ch,?_⟩⟩
    change ({w k,w (k+1),w (k+2)} : Finset (Fin n))⊆Q
    simp [Finset.insert_subset_iff,own]
  rcases compass with x|x
  · exact build j (x ▸ seg)
  · apply build i
    rw [Finset.pair_comm]
    exact x ▸ seg


theorem ear_of_chord (Y : Worded A Q hb P hs) (full : Q=Finset.univ \ positiveOwners d)
    (aut : Autonomous d mark r A.labels Q) (M : CappedMinimum 29 n r d) (win : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (attach : n<(positiveOwners d).card+Q.card+4) (chord : ShellChord P hs) :
    EarFace P hs :=
  ear_of_chord_aligned (hb:=hb) (align_cycle Y full) aut M win hu attach chord

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular
