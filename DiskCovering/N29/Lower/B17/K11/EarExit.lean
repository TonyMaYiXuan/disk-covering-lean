module

public import DiskCovering.N29.Lower.B17.FourChord
public import DiskCovering.N29.Lower.B17.K11.EarChart
public import DiskCovering.N29.Lower.B17.K11.EarTopology
meta import DiskCovering.N29.Lower.B17.FourChord
meta import DiskCovering.N29.Lower.B17.K11.EarChart
meta import DiskCovering.N29.Lower.B17.K11.EarTopology

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Residual.Receiver.BridgeLeaf Residual.Bridge.Receiver.BridgeLeaf DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain DiskCovering.N29.Lower.B17.Classification.SeventeenEleven.Domain
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {i : Slot}

theorem free_row (T : Original D Q) (E : Rows D hb i) (L : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (full : Q=Finset.univ \ positiveOwners d)
    (a : Orientation D.labels) (pos : ∀ f,0<tripleArea d (a.val f)) (j : Fin 16) (ordinary : j≠15)
    {fuel : Fuel} (ok : noEarRun fuel=true) : -(tol 0:ℝ)≤net a T E j := by
  let u := slot i j
  let w := fun _ : Slot => E.w j
  have same := ((slots i).2.2.2.2.1 j ordinary).1
  have f : face E j=rimTriple D hb w u := by
    unfold face edge
    rw [same]
    simp only [rimTriple,u,w,Finset.image_insert,Finset.image_singleton]
  have mem : rimTriple D hb w u∈D.labels.1 := f ▸ E.actual j
  have eq : net a T E j=rimNet a T hb w u := by simp only [net,rimNet,advance,ordinary,ite_false,f,add_zero,u]
  rw [eq,rim_price D a T L cap hb w u (E.non j) mem]
  obtain ⟨box,geom,extra⟩ := ordinary_chart T L coarse cap full hb a pos w u (E.non j) mem
  let p := decide (E.w j∈neighbors D.labels.1 T.x)
  have ck := triggered ok .ordinary p p (Or.inl ⟨rfl,rfl⟩)
  have price := run_sound (l:=0) (y:=0) box geom extra (by intro e;cases e) fuel.outer ck
  simpa [fee,tag,physical,parameters,signed,p,w] using price

theorem eliminate {fuel : Fuel} (gate : Certified fuel) (T : Original D Q) (E : Rows D hb i)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (L : CappedMinimum 29 n r d) (coarse : 10/49≤r)
    (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hs : P.size=11) (q : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) : False := by
  obtain ⟨first,cuts⟩ := gate
  obtain ⟨a,pos⟩ := D.incidences.recurs.original_orientation L
  rcases failure T E P L n29 hs q full a with ⟨j,bad⟩|⟨j,bad⟩
  · obtain ⟨box,geom,extra,m⟩ := shell_chart T L cap full j
    have ck := triggered first .shell (decide (j∈T.marked)) (decide (finRotate 11 j∈T.marked)) (Or.inr rfl)
    have price := run_sound box geom extra m fuel.outer ck
    rw [shell_price T L full a pos j] at bad
    exact (not_lt_of_ge price) bad
  · by_cases skip : j=15
    · subst j
      obtain ⟨box,geom,extra,match'⟩ := jump_price T E L cap full a pos
      have price := cuts (decide (E.w 15∈neighbors D.labels.1 T.x)) _ box geom extra
      rw [match'] at bad
      exact (not_lt_of_ge price) bad
    · rw [ite_eq_right skip] at bad
      exact (not_lt_of_ge (free_row T E L coarse cap full a pos j skip first)) bad

def jumpPath : List Bool := [false, false, true, true, true, false, true, true, false, false, true, false, false, false, true, false]
def jumpBox := address (root .jump false false) jumpPath
theorem jump_address : run .jump false false 0 0 jumpBox 0=true := by native_decide

def OutsideJump (T : Original D Q) (E : Rows D hb i) : Prop :=
  E.w 15∈neighbors D.labels.1 T.x ∨ ¬Inside jumpBox
    (physical false (scaled d (E.w 15)) (scaled d (ownerAt D hb i)) (scaled d (ownerAt D hb (nextOwner (tip i)))))

def OneFailure (T : Original D Q) (_P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=17) : Prop :=
  ∃ i : Slot, Single D hb i ∧ ∃ (E : Rows D hb i) (a : Orientation D.labels),
    (∀ f,0<tripleArea d (a.val f)) ∧ ((∃ j,shellNet a T j < -(tol 1:ℝ)) ∨
      ∃ j,net a T E j < -(tol (if j=15 then 2 else 0):ℝ) ∧ (j=15 → OutsideJump T E))

theorem observed (T : Original D Q) (P : ShellPatch (positiveOwners d) Q D.labels.1) (L : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (n29 : n=29) (hs : P.size=11) (q : Q.card=12)
    (full : Q=Finset.univ \ positiveOwners d) (h : ∃ i, Single D hb i) :
    OneFailure T P hb ∧ ¬Certified scheduled := by
  obtain ⟨i,c⟩ := h
  obtain ⟨E⟩ := rows D hb c
  obtain ⟨a,pos⟩ := D.incidences.recurs.original_orientation L
  refine ⟨⟨i,c,E,a,pos,?_⟩,?_⟩
  · rcases failure T E P L n29 hs q full a with x|⟨z,bad⟩
    · exact Or.inl x
    refine Or.inr ⟨z,bad,?_⟩;rintro rfl
    by_cases m : E.w 15∈neighbors D.labels.1 T.x
    · exact Or.inl m
    refine Or.inr (fun hit => ?_)
    obtain ⟨_,geo,ext,eq⟩ := jump_price T E L cap full a pos
    simp only [m,decide_false] at ext eq
    have lower := run_sound (l:=0) (y:=0) hit geo ext (by intro e;cases e) 0 jump_address
    rw [eq] at bad
    exact (not_lt_of_ge lower) bad
  · intro val;exact eliminate val T E P L coarse cap n29 hs q full

/-- Every remaining nonsingle owner-only pile exhibits a genuine two-step
ear and a distinct original owner-only face. -/
def Other (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=17)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  (¬∃ i,Single D hb i) ∧ (K10.Classification.SeventeenTen.BridgeEars.short D hb → Multiple D hb P) ∧
    (∃ i j : Slot,steps i j=2 ∧ ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i) ∧
      (∀ u∈neighbors D.labels.1 (ownerAt D hb (tip i)),u=ownerAt D hb i ∨ u=ownerAt D hb j) ∧
      (∀ s,P.supporter s≠ownerAt D hb (tip i)) ∧ ∃ f∈owners D,f≠triangle D hb i)

theorem other (_T : Original D Q) (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=17) (hn : n≤29)
    (nonempty : ∃ f∈D.labels.1,f⊆positiveOwners d) (non : ¬∃ i,Single D hb i) : Other D hb P := by
  refine ⟨non,fun h => multiple D hb P A h nonempty non,?_⟩
  have short (i j : Slot) (adj : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) :
      steps i j≤3 ∨ steps j i≤3 := DiskCovering.N29.Lower.B17.Classification.SeventeenFourChord.short D hb L cap hn adj
  obtain ⟨i,j,h,adj,degree,skip⟩ := Residual.Twelve.Receiver.BridgeLeaf.ear_of_owner_face D hb A P short nonempty
  have index := (by decide : ∀ (i j : Slot),steps i j=2 → nextOwner (tip i)=j) i j h
  let o := ownerAt D hb
  have rim (k : Slot) : o (nextOwner k)∈neighbors D.labels.1 (o k) := mem_neighbors.mpr
    ((D.incidences.recurs.filled_labels (by omega)).rim_subset (rim_edge D hb k))
  have ear : triangle D hb i∈D.labels.1 := by
    have f := B18.Classification.Eighteen.Chord.original_three D (rim i) (rim (tip i)) (neighbor_symm (index.symm ▸ adj))
    simpa [triangle,start,tip,o] using f
  have ownersAt (k) : o k∈positiveOwners d := (rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have tipFace : triangle D hb i∈owners D := Finset.mem_filter.mpr ⟨ear,by
    intro v hv;obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hv;exact ownersAt t⟩
  refine ⟨i,j,h,adj,degree,skip,?_⟩
  by_contra! only
  exact non ⟨i,Finset.Subset.antisymm (fun f m => Finset.mem_singleton.mpr (only f m)) (Finset.singleton_subset_iff.mpr tipFace)⟩

end
end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Ear
