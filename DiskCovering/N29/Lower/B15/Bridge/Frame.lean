module

public import DiskCovering.N29.Lower.B15.Bridge.Prefix
meta import DiskCovering.N29.Lower.B15.Bridge.Prefix

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.FifteenOuter DiskCovering.N29.Lower.Classification.FifteenOuter
open scoped Classical

def shadow (a b i j : Shell) : Bool :=
  rimPair i j || decide (({i,j}:Finset Shell)={a,b})

theorem perimeter : ∀ i j : Shell, (∃ t : Shell,({i,j}:Finset Shell)={t,finRotate 10 t}) ↔ rimPair i j=true := by decide +kernel
theorem no_rim_triangle : ∀ i j k : Shell,¬(rimPair i j=true ∧ rimPair j k=true ∧ rimPair k i=true) := by decide +kernel

/-- A single added chord can create a triangular face using shell sites only
when it skips exactly one site. The rotation is on the actual ten-cycle. -/
theorem pick_rotation : ∀ a b : Shell,a≠b → rimPair a b=false →
    (∃ i j k : Shell,i≠j ∧ j≠k ∧ k≠i ∧ shadow a b i j=true ∧ shadow a b j k=true ∧ shadow a b k i=true) →
    ∃ s : Shell,∀ i j : Shell,shadow a b (s+i) (s+j)=ss true i j := by native_decide

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)}

theorem rimEdges_iff {k : Nat} (h : k=10) (w : Fin k ↪ Fin n) (i j : Shell) :
    let v := (finCongr h.symm).toEmbedding.trans w
    ({v i,v j}:Finset (Fin n))∈cyclicEdges w ↔ rimPair i j=true := by
  subst k
  change ({w i,w j}:Finset (Fin n))∈cyclicEdges w ↔ _
  rw [←perimeter]
  constructor
  · intro h
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp h
    refine ⟨z,Finset.image_injective w.injective ?_⟩
    simpa only [Finset.image_insert,Finset.image_singleton] using eq.symm
  · rintro ⟨t,e⟩
    refine Finset.mem_image.mpr ⟨t,Finset.mem_univ _,?_⟩
    simpa only [Finset.image_insert,Finset.image_singleton] using congrArg (Finset.image w) e.symm

theorem boundary_pair (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10) (i j : Shell) :
    ({boundary P hk i,boundary P hk j}:Finset (Fin n))∈shellEdges D Q ↔
      boundary P hk j∈neighbors D.labels.1 (boundary P hk i) := by
  let v := boundary P hk
  have shell (i : Shell) : v i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) :=
    shellImage P hk ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
  constructor
  · intro m;exact mem_neighbors.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
  · intro m
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_neighbors.mp m,?_⟩,?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_filter.mp (shell i)).1,
        Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp (shell j)).1⟩
    · apply Finset.disjoint_left.mpr
      intro z hz deep
      rcases (show z=v i ∨ z=v j by simpa using hz) with rfl|rfl
      · exact (Finset.mem_sdiff.mp deep).2 (shell i)
      · exact (Finset.mem_sdiff.mp deep).2 (shell j)

theorem shell_triangle (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10)
    (C : Core D Q) (h : ({C.a,C.b,C.c}:Finset (Fin n))∈onBlock D.labels.1 Q) :
    let v := boundary P hk
    ∃ i j k : Shell,i≠j ∧ j≠k ∧ k≠i ∧
      v j∈neighbors D.labels.1 (v i) ∧ v k∈neighbors D.labels.1 (v j) ∧ v i∈neighbors D.labels.1 (v k) := by
  let v := boundary P hk
  have one : (outerFaces (onBlock D.labels.1 Q) C.a C.b C.c).card=1 := by
    rcases C.chain with yes|no
    · exact yes.2.1
    · exact (no.1 h).elim
  obtain ⟨f,eq⟩ := Finset.card_eq_one.mp one
  have member : f∈outerFaces (onBlock D.labels.1 Q) C.a C.b C.c := by rw [eq];simp
  obtain ⟨inBlock,na,nb,nc⟩ := Finset.mem_filter.mp member
  obtain ⟨real,inside⟩ := Finset.mem_filter.mp inBlock
  obtain ⟨x,y,z,xy,xz,yz,tri⟩ := Finset.card_eq_three.mp (D.incidences.faces _ real).1
  have access (w : Fin n) (hw : w∈f) : ∃ i : Shell,v i=w := by
    have s : w∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) := by
      by_contra outside
      have deepMem : w∈deep D Q := Finset.mem_sdiff.mpr ⟨inside hw,outside⟩
      rw [C.labels] at deepMem
      rcases (show w=C.a ∨ w=C.b ∨ w=C.c by simpa using deepMem) with rfl|rfl|rfl
      · exact na hw
      · exact nb hw
      · exact nc hw
    rw [←shellImage P hk] at s
    obtain ⟨i,_,iw⟩ := Finset.mem_image.mp s
    exact ⟨i,iw⟩
  have xm : x∈f := by rw [tri];simp
  have ym : y∈f := by rw [tri];simp
  have zm : z∈f := by rw [tri];simp
  obtain ⟨i,rfl⟩ := access x xm
  obtain ⟨j,rfl⟩ := access y ym
  obtain ⟨k,rfl⟩ := access z zm
  exact ⟨i,j,k,fun eq => xy (congrArg v eq),fun eq => yz (congrArg v eq),fun eq => xz.symm (congrArg v eq),
    adjacent_of_face real xy xm ym,adjacent_of_face real yz ym zm,adjacent_of_face real xz.symm zm xm⟩

/-- First normalize the shell labels. A filled deep triangle forces the extra
chord from an original shell triangle; on the deep path there is no chord. -/
theorem shell_frame (P : ShellPatch (positiveOwners d) Q D.labels.1) (hk : P.size=10)
    (C : Core D Q) (drawing : Drawing C P hk) :
    let tri := decide (({C.a,C.b,C.c}:Finset (Fin n))∈onBlock D.labels.1 Q)
    ∃ s : Shell,∀ i j : Shell,ss tri i j=true ↔
      boundary P hk (s+j)∈neighbors D.labels.1 (boundary P hk (s+i)) := by
  let v := boundary P hk
  let E := shellEdges D Q
  let R := cyclicEdges P.vertices
  have rimRule (i j : Shell) : ({v i,v j}:Finset (Fin n))∈R ↔ rimPair i j=true := rimEdges_iff hk P.vertices i j
  have edgeRule (i j : Shell) : ({v i,v j}:Finset (Fin n))∈E ↔ v j∈neighbors D.labels.1 (v i) := boundary_pair P hk i j
  by_cases has : ({C.a,C.b,C.c}:Finset (Fin n))∈onBlock D.labels.1 Q
  · simp only [has,decide_true]
    obtain ⟨i,j,k,ij,jk,ki,ab,bc,ca⟩ := shell_triangle P hk C has
    have nonrim : ∃ a b : Shell,a≠b ∧ rimPair a b=false ∧ ({v a,v b}:Finset (Fin n))∈E := by
      by_cases h₁ : rimPair i j=true
      · by_cases h₂ : rimPair j k=true
        · exact ⟨k,i,ki,Bool.eq_false_iff.mpr (fun eq => no_rim_triangle i j k ⟨h₁,h₂,eq⟩),(edgeRule k i).mpr ca⟩
        · exact ⟨j,k,jk,Bool.eq_false_iff.mpr h₂,(edgeRule j k).mpr bc⟩
      · exact ⟨i,j,ij,Bool.eq_false_iff.mpr h₁,(edgeRule i j).mpr ab⟩
    obtain ⟨a,b,ane,notRim,real⟩ := nonrim
    have onlyChord : ({v a,v b}:Finset (Fin n))∈E \ R := Finset.mem_sdiff.mpr
      ⟨real,fun m => (Bool.eq_false_iff.mp notRim) ((rimRule a b).mp m)⟩
    have shadowRule (i j : Shell) : shadow a b i j=true ↔ v j∈neighbors D.labels.1 (v i) := by
      rw [←edgeRule,shadow,Bool.or_eq_true_iff,decide_eq_true_eq]
      constructor
      · rintro (on|same)
        · exact (rim P hk).1 ((rimRule i j).mpr on)
        · have map := congrArg (Finset.image v) same
          simp only [Finset.image_insert,Finset.image_singleton] at map
          exact map.symm ▸ real
      · intro m
        by_cases on : ({v i,v j}:Finset (Fin n))∈R
        · exact Or.inl ((rimRule i j).mp on)
        · apply Or.inr
          have same := Finset.card_le_one.mp drawing.chords _ (Finset.mem_sdiff.mpr ⟨m,on⟩) _ onlyChord
          apply Finset.image_injective v.injective
          simpa only [Finset.image_insert,Finset.image_singleton] using same
    obtain ⟨s,grid⟩ := pick_rotation a b ane notRim ⟨i,j,k,ij,jk,ki,(shadowRule i j).mpr ab,
      (shadowRule j k).mpr bc,(shadowRule k i).mpr ca⟩
    exact ⟨s,fun i j => by rw [←grid i j];exact shadowRule _ _⟩
  · refine ⟨0,fun i j => ?_⟩
    simp only [has,decide_false,ss,Bool.false_and,Bool.or_false,zero_add]
    rw [←edgeRule,show E = R from drawing.path has]
    exact (rimRule i j).symm

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeCore.Source
