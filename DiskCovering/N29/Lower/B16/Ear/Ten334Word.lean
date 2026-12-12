module

public import DiskCovering.N29.Lower.B16.Ear.Ten334Data
public import DiskCovering.N29.Lower.B16.Ear.TenColored
meta import DiskCovering.N29.Lower.B16.Ear.Ten334Data
meta import DiskCovering.N29.Lower.B16.Ear.TenColored

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.B16.Classification.SixteenSingleEar (Compressed original)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.FifteenOuter B15.Classification.FifteenOuter B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster
open DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar (Slot)
open scoped BigOperators

abbrev Word := Fin 10→Fin 3
def key (w : Word) (j : Fin 10) : Finset (Fin 3):={w (j-1),w j}
def separate (w : Word) := ∀ j k : Fin 10,w (j-1)≠w j → w (k-1)≠w k → key w j=key w k → j=k
def counts (w : Word) (c : Fin 3):=(Finset.univ.filter (fun j=>w j=c)).card
def fits (w : Word) := ∀ c,counts w c=3 ∨ counts w c=4
def compatible (w : Word) (s : Fin 10) (u : Fin 3→Fin 3) := ∀ j,w (s+j)=u (pattern.get j)
instance (w : Word) : Decidable (fits w):=by unfold fits;infer_instance
instance (w : Word) : Decidable (separate w):=by unfold separate;infer_instance
instance (w : Word) (s : Fin 10) (u : Fin 3→Fin 3) : Decidable (compatible w s u):=by unfold compatible;infer_instance
def allow (w : Word) := decide (fits w ∧ separate w)
def findPose (w : Word) := (List.finRange 10).any (fun s=>
  (List.finRange 3).any (fun a=>(List.finRange 3).any (fun b=>(List.finRange 3).any
    (fun c=>decide (a≠b ∧ a≠c ∧ b≠c ∧ compatible w s ![a,b,c])))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem source_words : ∀ w : Word,allow w=true → findPose w=true := by
  unfold allow fits separate findPose compatible key counts
  native_decide

open scoped Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {Q : Finset (Fin n)}
variable {D : PhysicalDiagram d m r} {hb : (positiveOwners d).card=16} {i : Slot}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {R : Compressed D hb i}

def slotAt (ten : P.size=10) : Fin 10≃Fin P.size:=finCongr ten.symm
theorem rotate_at (ten : P.size=10) (j : Fin 10) : finRotate P.size (slotAt ten j)=slotAt ten (j+1):=by
  have calc' : ∀ (s : ℕ) (h:s=10) (z : Fin 10),finRotate s (finCongr h.symm z)=finCongr h.symm (z+1):=by
    rintro _ rfl;decide
  exact calc' P.size ten j

structure Tour (H : Observed D Q hb P i R) (ten : P.size=10) where
  word : Word
  shellFace : ∀ j,P.inside (slotAt ten j)=
    {P.vertices (slotAt ten j),P.vertices (slotAt ten (j+1)),H.site (word j)}
  sizes : fits word
  turns : separate word

theorem disjoint_sites (H : Observed D Q hb P i R) (a : Fin 3) (s : Fin P.size) : H.site a≠P.vertices s:=by
  have mem:=H.labels ▸ Finset.mem_image_of_mem H.site (Finset.mem_univ a)
  exact fun eq=>(Finset.mem_sdiff.mp mem).2 (eq.symm ▸ P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))

theorem pair_all (H : Observed D Q hb P i R) (all : ∀ j,adj H j (j+1)) (a b : Fin 3) (diff : a≠b) : adj H a b:=by
  have cycles : ∀ x y : Fin 3,x≠y → y=x+1 ∨ x=y+1:=by decide
  rcases cycles a b diff with h|h
  · simpa only [h] using all a
  · rw [h]
    exact neighbor_symm (all b)

attribute [local irreducible] backed in
theorem traveled (ten : P.size=10) (H : Observed D Q hb P i R) (O : Ordered H)
    (row : originalRow H O=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow) (closed : adj H O.right O.left) : Nonempty (Tour H ten) := by
  obtain ⟨K⟩:=paint H O ten row
  let e:=slotAt ten
  let v:=fun j : Fin 10=>P.vertices (e j)
  let w:=fun j : Fin 10=>K.ink (e j)
  have vi : Function.Injective v:=P.vertices.injective.comp e.injective
  have outside (j : Fin 10) (a : Fin 3) : v j≠H.site a:=(disjoint_sites H a (e j)).symm
  have actual (j : Fin 10) : P.inside (e j)=({v j,v (j+1),H.site (w j)}:Finset (Fin n)):=by
    have m:=(P.inside_mem (e j))
    have x:H.site (w j)∈P.inside (e j):=(Finset.mem_filter.mp ((K.marked (e j)).symm ▸ Finset.mem_singleton_self (w j) : w j∈incid H (P.inside (e j)))).2
    have ends:=P.inside_edge (e j);rw [rotate_at ten j] at ends
    have dif : j≠j+1:=((show ∀ j : Fin 10,j≠j+1 by decide) j)
    exact (pos_three (Finset.mem_filter.mp m).1 ends.1 ends.2 x (vi.ne dif) (disjoint_sites H _ _).symm (disjoint_sites H _ _).symm).symm
  have all:=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.full_link H O closed
  have original:=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.actual_triple H all
  have mass (a : Fin 3) : counts w a=backed H a:=by
    have lhs : (Finset.univ.filter fun j : Fin 10=>w j=a).map e.toEmbedding=
        Finset.univ.filter (fun j : Fin P.size=>K.ink j=a):=by
      ext k;constructor
      · intro h;obtain ⟨j,m,rfl⟩:=Finset.mem_map.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp m).2⟩
      · intro h;refine Finset.mem_map.mpr ⟨e.symm k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply k⟩
        simpa [w] using (Finset.mem_filter.mp h).2
    have c:=congrArg Finset.card lhs
    rw [Finset.card_map,K.multiplicity] at c;exact c
  have onto : Function.Surjective (orderedKey O):=by
    have inject : Function.Injective (orderedKey O):=by
      intro x y eq;fin_cases x <;> fin_cases y <;> simp [orderedKey,O.lm,O.lr,O.mr,O.lm.symm,O.lr.symm,O.mr.symm] at eq ⊢
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inject,rfl⟩).2
  refine ⟨⟨w,actual,?_,?_⟩⟩
  · intro c;obtain ⟨j,rfl⟩:=onto c;rw [mass]
    rcases (show ∀ k : Fin 3, k=0 ∨ k=1 ∨ k=2 by decide) j with rfl | rfl | rfl
    · have count : (originalRow H O).w0=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow.w0 := congrArg DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Row.w0 row
      change backed H (orderedKey O 0)=3 at count
      exact Or.inl count
    · have count : (originalRow H O).w1=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow.w1 := congrArg DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Row.w1 row
      change backed H (orderedKey O 1)=3 at count
      exact Or.inl count
    · have count : (originalRow H O).w2=DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.lastRow.w2 := congrArg DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Row.w2 row
      change backed H (orderedKey O 2)=4 at count
      exact Or.inr count
  intro j k dj dk equal
  by_contra ne
  let a:=w (j-1);let b:=w j
  have dxy : H.site a≠H.site b:=H.injective.ne dj
  let F:=DiskCovering.N29.Lower.B16.Classification.SixteenCore.pairFaces (onBlock D.labels.1 Q) (H.site a) (H.site b)
  have cardF : F.card=2 := by
    have edge : H.site b∈neighbors D.labels.1 (H.site a) := pair_all H all _ _ dj
    rw [H.pairs _ _ dj,ite_eq_left edge]
  have tip (t : Fin 10) : v t∈Q := by
    have mem : v t∈Finset.univ.image P.vertices :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (e t))
    rw [P.vertex_set] at mem
    exact (Finset.mem_filter.mp (show v t∈DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 from mem)).1
  have ds (u : Fin 3) : H.site u∈Q:=(Finset.mem_sdiff.mp (H.labels ▸ Finset.mem_image_of_mem H.site (Finset.mem_univ u))).1
  have spoke (t : Fin 10) (x : Fin 3) (xm : x∈key w t) : H.site x∈neighbors D.labels.1 (v t):=by
    obtain prev|this:=Finset.mem_insert.mp xm
    · rw [prev]
      have face:=(Finset.mem_filter.mp (P.inside_mem (e (t-1)))).1
      rw [actual,sub_add_cancel] at face
      exact adjacent_of_face face (disjoint_sites H _ _).symm (by simp) (by simp)
    · rw [Finset.mem_singleton.mp this]
      have face:=(Finset.mem_filter.mp (P.inside_mem (e t))).1
      rw [actual] at face
      exact adjacent_of_face face (disjoint_sites H _ _).symm (by simp) (by simp)
  let atShell (t : Fin 10) : Finset (Fin n):={H.site a,H.site b,v t}
  have seen (t : Fin 10) (tied : key w j=key w t) : atShell t∈F:=by
    have am : a∈key w t:=tied ▸ Finset.mem_insert_self _ _
    have bm : b∈key w t:=tied ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have face:=original_three D (pair_all H all _ _ dj) (neighbor_symm (spoke t b bm)) (spoke t a am)
    have sub : atShell t⊆Q := by
      simp only [atShell,Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨ds a,ds b,tip t⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨face,sub⟩,by simp [atShell],by simp [atShell]⟩
  have deep (x : Fin 3) : H.site x∈DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.tripleFace H:=by fin_cases x <;> simp [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.tripleFace]
  have first : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.tripleFace H∈F:=Finset.mem_filter.mpr ⟨original,deep _,deep _⟩
  have dis (t : Fin 10) : DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.tripleFace H≠atShell t:=by
    intro hit
    have h:v t∈DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.tripleFace H:=hit ▸ (show v t∈atShell t by simp [atShell])
    simp [DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.tripleFace,v,(disjoint_sites H 0 (e t)).symm,(disjoint_sites H 1 (e t)).symm,(disjoint_sites H 2 (e t)).symm] at h
  have diff : atShell j≠atShell k:=by
    intro hit
    have h : v j∈atShell k:=hit ▸ (show v j∈atShell j by simp [atShell])
    simp [atShell,outside,vi.ne ne] at h
  have incl : ({DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.Bond.tripleFace H,atShell j,atShell k}:Finset (Finset (Fin n)))⊆F:=by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro first ⟨seen j rfl,seen k equal⟩
  have three:=Finset.card_le_card incl
  simp [dis,diff,cardF] at three
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply.PricedCore
