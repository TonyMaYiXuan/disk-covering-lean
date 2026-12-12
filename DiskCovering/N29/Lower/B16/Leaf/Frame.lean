module

public import DiskCovering.N29.Lower.B16.Leaf.Window
meta import DiskCovering.N29.Lower.B16.Leaf.Window

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners)
open Geometry.Basic (length_nonneg length_sq)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen (ownerAt)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot nextOwner prevOwner rim16 knot two_rods)
open Residual.Bridge.Receiver.BridgeLeaf (steps rest site_cases sideFaces NoChord linkFaces supportTri only_shell_support parent_faces three_owners_two_sides original_owner_link_at)
open scoped Classical BigOperators
noncomputable section

abbrev Small := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.S
abbrev Site := DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Site
abbrev Row := Slot ⊕ (Fin 9 ⊕ Bool)
def shell (i : Fin 9) : Small := ⟨i.val,by omega⟩
def code (s : Small) : Fin 9 ⊕ Unit := if h : s.val<9 then .inl ⟨s.val,h⟩ else .inr ()
def slotCode (s : Site) : Small ⊕ Slot :=
  if h : s.val<10 then .inl ⟨s.val,h⟩ else .inr ⟨s.val-10,by omega⟩

private theorem in_code : ∀ i,code (shell i)=.inl i := by decide
private theorem out_code : code 9=.inr () := by decide
private theorem domain : ∀ s : Small,s=9 ∨ ∃ i,s=shell i := by decide
private theorem inside : ∀ i,slotCode (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner i)=.inl i := by decide
private theorem outside : ∀ i,slotCode (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i)=.inr i := by decide
private theorem parts : ∀ s : Site,(∃ i,s=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner i) ∨ (∃ i,s=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer i) := by decide

/-- Every one of the 16+9+2 exterior triangle rows is represented with
the same 26 site identifiers. Shell label zero is the true bridge parent
and label nine is its external leaf. -/
structure Frame where
  side : Slot→Small
  support : Fin 9→Slot
  first : Slot
  width : Fin 6

def vertices (T : Frame) : Row→Finset Site
  | .inl t => {DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (T.side t),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer t,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (nextOwner t)}
  | .inr (.inl j) => {DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell j),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell (j+1)),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (T.support j)}
  | .inr (.inr b) => {DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 9,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 0,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (if b then finish T.first T.width else T.first)}

def rows (T : Frame) := Finset.univ.image (vertices T)

def identify (f : Finset Site) : Option (Slot ⊕ (Fin 9 ⊕ Slot)) := do
  if let some t := (List.finRange 16).find? (fun k => decide (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer k∈f ∧ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (nextOwner k)∈f)) then
    return .inl t
  if let some u := (List.finRange 9).find? (fun k => decide (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell k)∈f ∧ DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell (k+1))∈f)) then
    return .inr (.inl u)
  let t ← (List.finRange 16).find? (fun k => decide (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer k∈f))
  return .inr (.inr t)

private theorem sideId : ∀ (s : Small) (t : Slot),
    let f : Finset Site := {DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner s,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer t,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (nextOwner t)}
    identify f=some (.inl t) ∧ f.card=3 := by native_decide
private theorem supportId : ∀ (j : Fin 9) (t : Slot),
    let f : Finset Site := {DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell j),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell (j+1)),DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer t}
    identify f=some (.inr (.inl j)) ∧ f.card=3 := by native_decide
private theorem bridgeId : ∀ t : Slot,
    let f : Finset Site := {DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 9,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 0,DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer t}
    identify f=some (.inr (.inr t)) ∧ f.card=3 := by native_decide
private def key (T : Frame) : Row→Slot ⊕ (Fin 9 ⊕ Slot)
  | .inl j => .inl j
  | .inr (.inl j) => .inr (.inl j)
  | .inr (.inr b) => .inr (.inr (if b then finish T.first T.width else T.first))

theorem shape (T : Frame) (w : 2≤T.width.val) :
    (rows T).card=27 ∧ ∀ a,(vertices T a).card=3 := by
  have ok (a : Row) : identify (vertices T a)=some (key T a) ∧ (vertices T a).card=3 := by
    rcases a with t|(j|b)
    · exact sideId _ _
    · exact supportId _ _
    · exact bridgeId _
  have diff := (by decide : ∀ (j : Slot) (m : Fin 6),2≤m.val → finish j m≠j) T.first T.width w
  have inj : Function.Injective (vertices T) := by
    intro a b eq
    have k := Option.some.inj ((ok a).1.symm.trans ((congrArg identify eq).trans (ok b).1))
    rcases a with a|(a|a) <;> rcases b with b|(b|b) <;>
      simp only [key, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at k ⊢
    all_goals first | exact k | (cases a <;> cases b <;> simp_all [Ne.symm diff])
  exact ⟨by rw [rows,Finset.card_image_of_injective _ inj,Finset.card_univ]; decide,fun a => (ok a).2⟩

theorem rotate_cast {b : ℕ} (h : b=9) (j : Fin 9) :
    finRotate b (finCongr h.symm j)=finCongr h.symm (j+1) := by
  subst b
  exact (by decide : ∀ j : Fin 9,finRotate 9 j=j+1) j

theorem embedding {n : ℕ} (v : Fin 9→Fin n) (x : Fin n) (o : Slot→Fin n)
    (vi : Function.Injective v) (oi : Function.Injective o) (vx : ∀ j,v j≠x)
    (vo : ∀ j k,v j≠o k) (xo : ∀ k,x≠o k) :
    ∃ l : Site ↪ Fin n,(∀ k,l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer k)=o k) ∧ (∀ j,l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell j))=v j) ∧
      l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 9)=x := by
  let inner := fun s : Small => (code s).elim v (fun _ => x)
  let f := fun s : Site => (slotCode s).elim inner o
  have I (s) : f (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner s)=inner s := by simp [f,inside]
  have O (s) : f (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer s)=o s := by simp [f,outside]
  have V (j) : inner (shell j)=v j := by simp [inner,in_code]
  have X : inner 9=x := by simp [inner,out_code]
  have inj : Function.Injective inner := by
    intro a b h
    rcases domain a with rfl|⟨j,rfl⟩ <;> rcases domain b with rfl|⟨k,rfl⟩
    · rfl
    · exact (vx _ ((V k).symm.trans (h.symm.trans X))).elim
    · exact (vx _ ((V j).symm.trans (h.trans X))).elim
    · exact congrArg shell (vi ((V j).symm.trans (h.trans (V k))))
  have sep (s k) : inner s≠o k := by
    rcases domain s with rfl|⟨j,rfl⟩
    · simpa only [X] using xo k
    · simpa only [V] using vo j k
  refine ⟨⟨f,?_⟩,O,fun j => (I _).trans (V j),(I _).trans X⟩
  intro a b h
  rcases parts a with ⟨j,rfl⟩|⟨j,rfl⟩ <;> rcases parts b with ⟨k,rfl⟩|⟨k,rfl⟩
  · exact congrArg DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (inj ((I _).symm.trans (h.trans (I _))))
  · exact (sep j k ((I _).symm.trans (h.trans (O _)))).elim
  · exact (sep k j ((I _).symm.trans (h.symm.trans (O _)))).elim
  · exact congrArg DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (oi ((O _).symm.trans (h.trans (O _))))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {hb : (positiveOwners d).card=16} {Q : Finset (Fin n)}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {x : Fin n}

/-- Directly extract the entire physical exterior from the original
retained disk. There is no word-matching or incidence premise. -/
theorem original (A : Autonomous d mark r D.labels Q) (Z : OuterRows D Q hb P x) (hs : P.size=9)
    (alone : rest (positiveOwners d) Q={x}) (H : NoChord D) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) :
    ∃ T : Frame,∃ Y : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Realization D hb (rows T),2≤T.width.val ∧
      Y.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 0)=Z.y ∧ Y.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 9)=x ∧
      (∃ c : Fin 9,∀ j : Fin 9,Y.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (shell j))=P.vertices (finCongr hs.symm (c+j))) ∧
      (∀ i,T.side i=9 ↔ i∈innerPairs (window T.first T.width.val)) ∧
      (∀ f,f∈D.labels.1 ↔ f∈onBlock D.labels.1 Q ∨ ∃ a : Row,(vertices T a).image Y.l=f) ∧
      (Finset.univ.image T.support).card=(Finset.univ.image P.supporter).card ∧
      ∀ k∈window T.first T.width.val,k≠T.first → k≠finish T.first T.width → ∀ l,T.support l≠k := by
  let o := ownerAt D hb
  let e := finCongr hs.symm
  obtain ⟨first,width,hm,run,leaf,ends,middle⟩ := leaf_endpoints A Z alone H M hu
  have xr : x∈rest (positiveOwners d) Q := alone.symm ▸ Finset.mem_singleton_self x
  have xq : x∉Q := fun h => (Finset.mem_sdiff.mp xr).2 (Finset.mem_union_left _ h)
  have xo : x∉positiveOwners d := fun h => (Finset.mem_sdiff.mp xr).2 (Finset.mem_union_right _ h)
  have parent := (parent_faces A alone Z.parent).1
  obtain ⟨a,_,pa⟩ := Finset.mem_image.mp (P.vertex_set.symm ▸ parent)
  let c : Fin 9 := e.symm a
  let idx := fun j : Fin 9 => e (c+j)
  let v := fun j => P.vertices (idx j)
  have zero : v 0=Z.y := by simpa [v,idx,c,e] using pa
  have nxt (j : Fin 9) : finRotate P.size (idx j)=idx (j+1) := by
    simpa [idx,e,add_assoc] using rotate_cast hs (c+j)
  have allIdx (k : Fin P.size) : ∃ j,idx j=k := by
    refine ⟨e.symm k-c,?_⟩
    rw [show idx (e.symm k-c)=e (e.symm k) by dsimp [idx]; congr 1; abel,e.apply_symm_apply]
  have vQ (k : Fin 9) : v k∈Q := (Finset.mem_filter.mp (P.inside_mem (idx k))).2 (P.inside_edge _).1
  have own (t : Slot) : o t∈positiveOwners d := (rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t)
  obtain ⟨l,os,ss,xs⟩ := embedding v x o
    (fun j k eq => add_left_cancel (e.injective (P.vertices.injective eq))) (rim16 D hb).1
    (fun j eq => xq (by rw [←eq]; exact vQ j))
    (fun j k eq => Finset.disjoint_left.mp A.nonowners (vQ j) (by rw [eq]; exact own k))
    (fun k eq => xo (by rw [eq]; exact own k))
  have inner0 : l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 0)=Z.y := (ss 0).trans zero
  have chooseOwner (j : Fin 9) : ∃ t,o t=P.supporter (idx j) := by
    have mem : P.supporter (idx j)∈Finset.univ.image o := by
      dsimp only [o]
      rw [(rim16 D hb).2.1]
      exact P.genuine_owner (idx j)
    obtain ⟨t,_,eq⟩ := Finset.mem_image.mp mem
    exact ⟨t,eq⟩
  choose support supportEq using chooseOwner
  have sideChoice (i : Slot) : ∃ z,l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner z)=Z.w i := by
    rcases site_cases x alone (Z.w i) with wq|wo|wx
    · have ne : Z.w i≠o i := fun eq => Z.inner i (eq.symm ▸ own i)
      have adj := adjacent_of_face (Z.actual i) ne (by simp [rimTriple]) (by simp [rimTriple,o])
      have sh : Z.w i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) :=
        Finset.mem_filter.mpr ⟨wq,o i,own i,mem_neighbors.mp adj⟩
      obtain ⟨k,_,v'⟩ := Finset.mem_image.mp (P.vertex_set.symm ▸ sh)
      obtain ⟨j,rfl⟩ := allIdx k
      exact ⟨shell j,(ss j).trans v'⟩
    · exact (Z.inner i wo).elim
    · exact ⟨9,xs.trans wx.symm⟩
  choose side sideEq using sideChoice
  let T : Frame := ⟨side,support,first,width⟩
  have atRim (k : Slot) : (vertices T (.inl k)).image l=rimTriple D hb Z.w k := by
    simp only [vertices,Finset.image_insert,Finset.image_singleton,T,sideEq,os,rimTriple,o]
  have atShell (j : Fin 9) : (vertices T (.inr (.inl j))).image l=supportTri P (idx j) := by
    simp only [vertices,Finset.image_insert,Finset.image_singleton,T,ss,os,supportEq,supportTri,nxt,v]
  have atEnd (b : Bool) : (vertices T (.inr (.inr b))).image l=
      ({x,Z.y,o (if b then finish first width else first)}:Finset (Fin n)) := by
    simp only [vertices,Finset.image_insert,Finset.image_singleton,T,xs,inner0,os]
  have endID (b : Bool) : o (if b then finish first width else first)=Z.a ∨
      o (if b then finish first width else first)=Z.b := by
    have mem : o (if b then finish first width else first)∈({o first,o (finish first width)}:Finset (Fin n)) :=
      by cases b <;> simp
    simpa using (ends.symm ▸ mem : o (if b then finish first width else first)∈({Z.a,Z.b}:Finset (Fin n)))
  have real' (k : Row) : (vertices T k).image l∈D.labels.1 := by
    rcases k with i|(j|b)
    · rw [atRim]; exact Z.actual _
    · rw [atShell]; exact P.outside _
    · rw [atEnd]
      rcases endID b with eq|eq <;> rw [eq]
      · exact Z.bridgeA
      · exact Z.bridgeB
  let Y : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Realization D hb (rows T) := ⟨l,os,fun f hf => by
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hf
    exact real' k⟩
  refine ⟨T,Y,hm,inner0,xs,⟨c,ss⟩,?_,?_,?_,?_⟩
  · intro i
    rw [←leaf i]
    constructor
    · intro h; rw [←sideEq i]; exact (congrArg (fun z => l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner z)) h).trans xs
    · intro h
      have sites : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (side i)=DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 9 :=
        l.injective ((sideEq i).trans (h.trans xs.symm))
      apply Fin.ext
      change (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner (side i)).val=(DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.inner 9).val
      exact congrArg (fun s : Site => s.val) sites
  · intro f
    constructor
    · intro h
      have wrap (b : Fin n) (mem : b∈({Z.a,Z.b}:Finset (Fin n))) :
          ∃ k : Row,(vertices T k).image l=({x,Z.y,b}:Finset (Fin n)) := by
        have m : b∈({o first,o (finish first width)}:Finset (Fin n)) := by
          dsimp only [o]
          rw [←ends]
          exact mem
        have got : b=o first ∨ b=o (finish first width) := by simpa using m
        rcases got with eq|eq
        · exact ⟨.inr (.inr false),by rw [atEnd,eq]; rfl⟩
        · exact ⟨.inr (.inr true),by rw [atEnd,eq]; rfl⟩
      rcases (Z.all_faces f).mp h with block|⟨a,rfl⟩|⟨k,rfl⟩|rfl|rfl
      · exact Or.inl block
      · obtain ⟨j,rfl⟩ := allIdx a; exact Or.inr ⟨.inr (.inl j),atShell j⟩
      · exact Or.inr ⟨.inl k,atRim k⟩
      · exact Or.inr (wrap _ (by simp))
      · exact Or.inr (wrap _ (by simp))
    · rintro (h|⟨a,rfl⟩)
      · exact (Finset.mem_filter.mp h).1
      · exact real' a
  · have eq : (Finset.univ.image support).image o=Finset.univ.image P.supporter := by
      ext b
      rw [Finset.image_image]
      constructor
      · rintro h
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_image.mpr ⟨idx j,Finset.mem_univ _,(supportEq j).symm⟩
      · rintro h
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨j,rfl⟩ := allIdx a
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,supportEq j⟩
    rw [←eq,Finset.card_image_of_injective _ (rim16 D hb).1]
  · intro k hk h₁ h₂ j eq
    have match' : o k=P.supporter (idx j) := eq ▸ supportEq j
    have ne : P.supporter (idx j)≠v j := fun ex =>
      Finset.disjoint_left.mp A.nonowners (vQ j) (ex ▸ P.genuine_owner (idx j))
    have N := adjacent_of_face (P.outside (idx j)) ne (by simp) (by simp [v])
    rw [←match'] at N
    rcases middle k hk h₁ h₂ (v j) N with bad|eq
    · exact Finset.disjoint_left.mp A.nonowners (vQ j) bad
    · exact xq (eq ▸ vQ j)

/-- The 81 face incidences and 32 physical boundary switches share
their original labels with the finite row interface. -/
theorem rods {T : Frame} (Y : DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.Realization D hb (rows T)) (hc : covers n d r) :
    ∃ w : Row→Point,(∀ a,∀ i∈vertices T a, sqDist (d (Y.l i)) (w a)≤r^2) ∧
      ∀ k : Slot,sqDist (knot D hb (k+1)) (d (Y.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer k)))≤r^2 ∧
        sqDist (knot D hb (k+1)) (d (Y.l (DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Window.outer (k+1))))≤r^2 := by
  have face (a : Row) := Y.faces (vertices T a) (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  have each (a : Row) : ∃ w : Point,∀ i∈vertices T a,sqDist (d (Y.l i)) w≤r^2 := by
    obtain ⟨w,_,inc⟩ := D.face_rods hc (face a)
    exact ⟨w,fun i hi => (inc (Y.l i) (Finset.mem_image_of_mem _ hi)).1⟩
  choose w paid using each
  refine ⟨w,paid,fun k => ?_⟩
  rw [Y.rim,Y.rim]
  constructor
  · have h := pow_le_pow_left₀ (length_nonneg _) (two_rods D hb hc k).2 2
    rw [length_sq] at h
    exact h
  · have h := pow_le_pow_left₀ (length_nonneg _) (two_rods D hb hc (k+1)).1 2
    rw [length_sq] at h
    exact h

end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace
