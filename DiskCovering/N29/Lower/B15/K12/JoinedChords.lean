module

public import DiskCovering.N29.Lower.B15.K12.JoinedRows
public import DiskCovering.N29.Lower.B15.Four.IncidenceCount
meta import DiskCovering.N29.Lower.B15.K12.JoinedRows

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame total)
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch cyclicEdges diskEdges onBlock ownerShell positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord Four.Classification.OwnerAnnulus.Fifteen.Ten.Census
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def internal (P : ShellPatch (positiveOwners d) Q D.labels.1) :=
  innerEdges (onBlock (diskEdges D.labels.1) Q) (shell Q (positiveOwners d) D.labels.1)\cyclicEdges P.vertices

/-- Each physical internal shell chord corresponds in the Euler count to one
pure SSS triangle. No choice of a canonical triangulation enters this count. -/
theorem internal_eq (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size=12) (hq : Q.card=14)
    (rows : FanRows D Q) : (internal P).card=(pureFaces D Q).card := by
  obtain ⟨x,y,ne,labs,_,capCount,_⟩:=rows
  let S:=shell Q (positiveOwners d) D.labels.1
  let E:=onBlock (diskEdges D.labels.1) Q
  let F:=onBlock D.labels.1 Q
  have inner : S⊆Q:=Finset.filter_subset _ _
  have fQ (f) (h : f∈F) : f⊆Q:=(Finset.mem_filter.mp h).2
  have sz (f) (h : f∈F) : f.card=3:=(D.incidences.faces f (Finset.mem_filter.mp h).1).1
  have shellSite (i) : P.vertices i∈S := by
    change P.vertices i∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←P.vertex_set]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have circle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size:=size.symm ▸
    (by unfold DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame Function.Injective;native_decide : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame 12)
  let rim:=cyclicEdges P.vertices
  have sub : rim⊆innerEdges E S:=by
    intro e h;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    let j:=finRotate P.size i
    have ij : P.vertices i≠P.vertices j:=P.vertices.injective.ne (circle.1 i).1
    have edge:=mem_neighbors.mp (adjacent_of_face (Finset.mem_filter.mp (P.inside_mem i)).1 ij
      (P.inside_edge i).1 (P.inside_edge i).2)
    have both : ({P.vertices i,P.vertices j}:Finset (Fin n))⊆S:=Finset.insert_subset_iff.mpr ⟨shellSite i,Finset.singleton_subset_iff.mpr (shellSite j)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨edge,both.trans inner⟩,both⟩
  have szR : rim.card=12 := by
    have inj : Function.Injective (fun i=>({P.vertices i,P.vertices (finRotate P.size i)}:Finset (Fin n))) := by
      intro i j eq;apply circle.2.1;apply Finset.image_injective P.vertices.injective
      simpa only [DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.ends,Finset.image_insert,Finset.image_singleton] using eq
    change (Finset.univ.image (fun i=>({P.vertices i,P.vertices (finRotate P.size i)}:Finset (Fin n)))).card=12
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,size]
  have countR : boundaryPart E P.vertices S=rim:=by
    ext e;change (e∈(innerEdges E S).filter fun k=>k∈rim) ↔ e∈rim
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨sub h,h⟩⟩
  have b0 : bin F S 0=∅:=by
    rw [complement_bin inner fQ sz (i:=0) (j:=3) (by decide)]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f h
    have z:=(Finset.mem_filter.mp h).2
    have b:=Finset.card_le_card (Finset.inter_subset_right : f∩(Q\S)⊆Q\S)
    change (f∩(Q\S)).card=3 at z
    change Q\S={x,y} at labs
    rw [labs,Finset.card_pair ne] at b
    rw [labs] at z;omega
  have b1 : bin F S 1=caps D Q x y:=by
    rw [complement_bin inner fQ sz (i:=1) (j:=2) (by decide)]
    ext f;simp only [bin,caps,Finset.mem_filter]
    apply and_congr_right;intro _
    rw [labs]
    constructor
    · intro h
      have eq:=Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : f∩{x,y}⊆{x,y}) (by rw [h,Finset.card_pair ne])
      exact ⟨(Finset.mem_inter.mp (eq.symm ▸ Finset.mem_insert_self x {y})).1,
        (Finset.mem_inter.mp (eq.symm ▸ Finset.mem_insert_of_mem (b := x) (Finset.mem_singleton_self y))).1⟩
    · rintro ⟨a,b⟩
      have sub' : ({x,y}:Finset (Fin n))⊆f:=Finset.insert_subset_iff.mpr ⟨a,Finset.singleton_subset_iff.mpr b⟩
      rw [Finset.inter_eq_right.mpr sub',Finset.card_pair ne]
  have b3 : bin F S 3=pureFaces D Q:=by
    ext f;simp only [bin,pureFaces,Finset.mem_filter]
    apply and_congr_right;intro h
    constructor
    · intro n
      have eq:=Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : f∩S⊆f) (by rw [sz f h,n])
      exact eq ▸ (Finset.inter_subset_right : f∩S⊆S)
    · intro s;rw [Finset.inter_eq_left.mpr s,sz f h]
  have rect:=bins S sz
  rw [b0,b1,b3,Finset.card_empty,capCount] at rect
  have inc:=incidence_sum (v:=fun i=>P.vertices i) S P.incidence
  change (∑ f∈F,pairsIn S f)+(boundaryPart E P.vertices S).card=2*(innerEdges E S).card at inc
  rw [rect.2,countR,szR] at inc
  have nf : F.card=14:=by have q:=P.face_count;change F.card+P.size+2=2*Q.card at q;omega
  have total:=rect.1
  change ((innerEdges E S)\rim).card=_
  rw [Finset.card_sdiff_of_subset sub,szR];omega

theorem internal_range (P : ShellPatch (positiveOwners d) Q D.labels.1) (size : P.size=12)
    (hq : Q.card=14) (rows : FanRows D Q) :
    (internal P).card=(pureFaces D Q).card ∧ 1≤(internal P).card ∧ (internal P).card≤5 := by
  have eq:=internal_eq P size hq rows
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b⟩:=rows
  exact ⟨eq,eq.symm ▸ a,eq.symm ▸ b⟩

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair
