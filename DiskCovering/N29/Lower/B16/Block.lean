module

public import DiskCovering.N29.Lower.B15.Profiles
public import DiskCovering.N29.Lower.B16.K10.Area

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenBlock
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners rimEdges)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord Residual.Bridge.Receiver.BridgeLeaf
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- Complete exterior alternatives. An isolated nonowner can occur here
only across an owner chord, and all its incident faces are owner-side faces. -/
def Exterior (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) : Prop :=
  Q=Finset.univ \ positiveOwners d ∨
  ∃ x : Fin n, rest (positiveOwners d) Q={x} ∧
    ((neighbors D.labels.1 x⊆positiveOwners d ∧
      sideFaces D.labels.1 (positiveOwners d) x=D.labels.1.filter (fun f => x∈f) ∧
      4≤(sideFaces D.labels.1 (positiveOwners d) x).card ∧
      ∃ e∈diskEdges D.labels.1,e⊆positiveOwners d ∧ e∉rimEdges D.labels.2) ∨
    ∃ y : Fin n, y∈Q ∧ Q.filter (fun j => j∈neighbors D.labels.1 x)={y} ∧
      y∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1) ∧
      3≤((positiveOwners d).filter (fun j => j∈neighbors D.labels.1 x)).card ∧
      2≤(sideFaces D.labels.1 (positiveOwners d) x).card ∧
      (sideFaces D.labels.1 (positiveOwners d) x).card+2=(neighbors D.labels.1 x).card ∧
      ∃ a∈positiveOwners d,∃ b∈positiveOwners d,a≠b ∧
        ({x,y,a}:Finset (Fin n))∈D.labels.1 ∧ ({x,y,b}:Finset (Fin n))∈D.labels.1)

theorem exterior (A : Autonomous d mark r D.labels Q) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (hb : (positiveOwners d).card=16) (hn : n=28 ∨ n=29) (lo : 12≤Q.card) : Exterior D Q := by
  let O := positiveOwners d
  have cardO : O.card=16 := hb
  have dis : Disjoint Q O := A.nonowners
  have budget : (rest O Q).card+(Q.card+16)=n := by
    simpa only [rest,Finset.card_union_of_disjoint dis,cardO,Finset.card_univ,Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Q∪O))
  have nmax : n≤29 := hn.elim (fun h => h ▸ (by decide : 28≤29)) (fun h => h ▸ le_rfl)
  by_cases zero : (rest O Q).card=0
  · left
    apply Finset.eq_of_subset_of_card_le
    · exact fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,Finset.disjoint_left.mp A.nonowners hj⟩
    · have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ O)
      simp only [Finset.card_univ,Fintype.card_fin,cardO] at h
      change (Finset.univ \ O).card≤Q.card
      omega
  · obtain ⟨x,alone⟩ := Finset.card_eq_one.mp (show (rest O Q).card=1 by omega)
    have hx : x∈rest O Q := alone.symm ▸ Finset.mem_singleton_self x
    have xO : x∉O := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ h)
    have one := unique_attachment A hx
    let B := Q.filter (fun j => j∈neighbors D.labels.1 x)
    refine Or.inr ⟨x,alone,?_⟩
    by_cases empty : B=∅
    · have only (j) (hj : j∈neighbors D.labels.1 x) : j∈O := by
        rcases site_cases x alone j with q|o|rfl
        · have mem : j∈B := Finset.mem_filter.mpr ⟨q,hj⟩
          simp [empty] at mem
        · exact o
        · exact (not_self _ _ hj).elim
      have allFaces : sideFaces D.labels.1 O x=D.labels.1.filter (fun f => x∈f) := by
        ext f
        simp only [sideFaces,Finset.mem_filter]
        constructor
        · exact fun h => ⟨h.1,h.2.1⟩
        · rintro ⟨hf,hx'⟩
          exact ⟨hf,hx',fun j hj => only j (adjacent_of_face hf (Finset.mem_erase.mp hj).1.symm hx' (Finset.mem_erase.mp hj).2)⟩
      obtain ⟨four,degree⟩ := original_degree D xO
      have chord : ∃ e∈diskEdges D.labels.1,e⊆O ∧ e∉rimEdges D.labels.2 := by
        by_contra! nc
        obtain ⟨y,_,parent⟩ := general_parent A P (by rw [hb]; decide) (fun e he sub => nc e he sub) alone
        change B={y} at parent
        simp [empty] at parent
      exact Or.inl ⟨only,allFaces,by rw [allFaces,degree]; exact four,chord⟩
    · have qpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
      obtain ⟨y,parent⟩ := Finset.card_eq_one.mp (show B.card=1 by change B.card≤1 at one; omega)
      have yQ := (Finset.mem_filter.mp (show y∈B from parent.symm ▸ Finset.mem_singleton_self y)).1
      obtain ⟨shell,degree,bridge⟩ := parent_faces A alone parent
      obtain ⟨owners,sides⟩ := three_owners_two_sides A alone
      exact Or.inr ⟨y,yQ,parent,shell,owners,sides,degree,bridge⟩

/-- In every exterior alternative all neighbors of a true deep vertex
belong to Q. Hence its original weak star, including its angle sum, lies in Q. -/
theorem closed_stars (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (exterior : Exterior D Q) {z : Fin n} (hz : z∈B15.Classification.FifteenOuter.deep D Q) :
    4≤(neighbors D.labels.1 z).card ∧
    ((onBlock D.labels.1 Q).filter (fun f => z∈f)).card=(neighbors D.labels.1 z).card ∧
    ∑ f∈(onBlock D.labels.1 Q).filter (fun f => z∈f),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z=2*Real.pi := by
  obtain ⟨zQ,ns⟩ := Finset.mem_sdiff.mp hz
  have zO := Finset.disjoint_left.mp A.nonowners zQ
  have inside (j) (hj : j∈neighbors D.labels.1 z) : j∈Q := by
    have no : j∉positiveOwners d := fun h => ns (Finset.mem_filter.mpr ⟨zQ,j,h,mem_neighbors.mp hj⟩)
    rcases exterior with full|⟨x,alone,shape⟩
    · rw [full]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,no⟩
    rcases site_cases x alone j with q|o|jx
    · exact q
    · exact (no o).elim
    · have hx := neighbor_symm (jx ▸ hj)
      rcases shape with ⟨only,_⟩|⟨y,_,parent,shell,_⟩
      · exact (zO (only hx)).elim
      · have mem : z∈Q.filter (fun j => j∈neighbors D.labels.1 x) := Finset.mem_filter.mpr ⟨zQ,hx⟩
        rw [parent,Finset.mem_singleton] at mem
        exact (ns (mem.symm ▸ shell)).elim
  have same : (onBlock D.labels.1 Q).filter (fun f => z∈f)=D.labels.1.filter (fun f => z∈f) := by
    ext f
    simp only [onBlock,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hf,hz'⟩
      refine ⟨⟨hf,fun j hj => ?_⟩,hz'⟩
      by_cases eq : z=j
      · exact eq ▸ zQ
      · exact inside j (adjacent_of_face hf eq hz' hj)
  rw [same]
  exact ⟨(original_degree D zO).1,(original_degree D zO).2,DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z zO⟩

/-- Actual (Q, shell, central faces, deep vertices) in the seven cases. -/
def profiles : List (ℕ×ℕ×ℕ×ℕ) := [(12,9,13,3),(12,10,12,2),(12,11,11,1),
  (13,9,15,4),(13,10,14,3),(13,11,13,2),(13,12,12,1)]

private theorem profile_of_counts {q s f deep : ℕ} (b : 12≤q ∧ q≤13) (lo : 9≤s) (hi : s<q)
    (vertices : deep+s=q) (faces : f+s+2=2*q) : (q,s,f,deep)∈profiles := by
  have faces' : f=2*q-s-2 := by omega
  have vertices' : deep=q-s := by omega
  subst f
  subst deep
  rcases (show q=12 ∨ q=13 by omega) with rfl|rfl <;>
    rcases (show s=9 ∨ s=10 ∨ s=11 ∨ s=12 by omega) with rfl|rfl|rfl|rfl <;>
    first | decide +kernel | omega

theorem shape (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (b : 12≤Q.card ∧ Q.card≤13) (lo : 9≤P.size) (hi : P.size<Q.card) :
    (Q.card,P.size,(onBlock D.labels.1 Q).card,(B15.Classification.FifteenOuter.deep D Q).card)∈profiles := by
  have sh : ownerShell Q (positiveOwners d) (diskEdges D.labels.1)⊆Q := Finset.filter_subset _ _
  have c := Finset.card_sdiff_add_card_eq_card sh
  rw [←P.size_eq] at c
  change (B15.Classification.FifteenOuter.deep D Q).card+P.size=Q.card at c
  exact profile_of_counts b lo hi c P.face_count

structure Original (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop where
  size : 12≤Q.card ∧ Q.card≤13
  actual : (Q.card,P.size,(onBlock D.labels.1 Q).card,(B15.Classification.FifteenOuter.deep D Q).card)∈profiles
  outer : Exterior D Q
  star : ∀ z∈B15.Classification.FifteenOuter.deep D Q,4≤(neighbors D.labels.1 z).card ∧
    ((onBlock D.labels.1 Q).filter (fun f => z∈f)).card=(neighbors D.labels.1 z).card ∧
    ∑ f∈(onBlock D.labels.1 Q).filter (fun f => z∈f),DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z=2*Real.pi

theorem Original.incident_in {P : ShellPatch (positiveOwners d) Q D.labels.1}
    (B : Original D P) (A : Autonomous d mark r D.labels Q) {z : Fin n}
    (hz : z∈B15.Classification.FifteenOuter.deep D Q) {f : Finset (Fin n)} (hf : f∈D.labels.1) (zm : z∈f) : f⊆Q := by
  have c := (B.star z hz).2.1
  have no : z∉positiveOwners d := Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp hz).1
  have eq : (onBlock D.labels.1 Q).filter (fun g => z∈g)=D.labels.1.filter (fun g => z∈g) := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨hm,hz'⟩ := Finset.mem_filter.mp hg
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,hz'⟩
    · rw [c,(original_degree D no).2]
  have mem : f∈D.labels.1.filter (fun g => z∈g) := Finset.mem_filter.mpr ⟨hf,zm⟩
  rw [←eq] at mem
  have central : f∈onBlock D.labels.1 Q := (Finset.mem_filter.mp mem).1
  exact (Finset.mem_filter.mp central).2

theorem original (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hb : (positiveOwners d).card=16)
    (hn : n=28 ∨ n=29) (b : 12≤Q.card ∧ Q.card≤13) (lo : 9≤P.size) (hi : P.size<Q.card) :
    Original D P := by
  have outer := exterior A P hb hn b.1
  exact ⟨b,shape P b lo hi,outer,fun _ hz => closed_stars A M outer hz⟩

end
end DiskCovering.N29.Lower.B16.Classification.SixteenBlock
