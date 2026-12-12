module

public import DiskCovering.N29.Lower.B16.Sole.CentralEdges

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners tripleArea)
open B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} (P : ShellPatch (positiveOwners d) Q D.labels.1)
variable (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
variable {s : ℝ} (sp : 0<s) (unit : s*r≤1) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
include A M sp unit pos

private theorem single (j : Fin 4) (star : Bool) (sz : P.size=12) (k : Fin P.size) {x : Fin n}
    (xf : x∈P.inside k) (away : ∀ z,x≠P.vertices z) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d (P.inside k)+outsideFee P s T k-
      (if star then (mu j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (P.inside k) x else 0)≤
      (charge j (if star then 1 else 3):ℝ) := by
  let i : Fin 8:=if star then 1 else 3
  have h:=faceTriangle M sp unit T pos j i (Finset.mem_filter.mp (P.inside_mem k)).1 xf
    (P.inside_edge k).1 (P.inside_edge k).2 (away k) (away _) (P.vertices.injective.ne ((sz.symm ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.frame12).1 k).1)
  have out:=outside P A M sp unit T pos j i (by cases star <;> simp [i]) sz k
  cases star <;> norm_num [i,chord,charge,extra,sideRole] at out h ⊢ <;> linarith only [out,h]

private theorem adjacent_pair (j : Fin 4) (sz : P.size=12) (i : Fin P.size)
    (both : P.inside (finRotate P.size i)=P.inside i) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d (P.inside i)+(outsideFee P s T i+outsideFee P s T (finRotate P.size i))≤(charge j 4:ℝ) := by
  let k:=finRotate P.size i
  have frame:=sz.symm ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.frame12
  have ik:=P.vertices.injective.ne (frame.1 i).1
  have il:=P.vertices.injective.ne (frame.1 i).2
  have kl:=P.vertices.injective.ne (frame.1 k).1
  have h:=faceTriangle M sp unit T pos j 4 (Finset.mem_filter.mp (P.inside_mem i)).1
    (both ▸ (P.inside_edge k).2) (P.inside_edge i).1 (P.inside_edge i).2 il.symm kl.symm ik
  have u:=outside P A M sp unit T pos j 4 (Or.inr (Or.inr rfl)) sz i
  have v:=outside P A M sp unit T pos j 4 (Or.inr (Or.inr rfl)) sz k
  dsimp only [k] at v
  norm_num [charge,extra,sideRole,chord,finRotate_apply] at u v h ⊢
  linarith only [u,v,h]

theorem face (j : Fin 4) (sz : P.size=12) {x : Fin n} (C : Circle D Q x) {f : Finset (Fin n)}
    (mf : f∈F D Q) : faceCost P s T f-(if x∈f then (mu j:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x else 0)≤
      (charge j (if x∈f then starRole (arity P f) else pureRole (arity P f)):ℝ) := by
  let E:=slots P f
  have off:=(Finset.mem_sdiff.mp (C.sole.symm ▸ Finset.mem_singleton_self x)).2
  have away (k : Fin P.size) : x≠P.vertices k := by
    intro eq
    apply off
    rw [eq]
    change P.vertices k∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
    rw [←P.vertex_set]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hf:=(Finset.mem_filter.mp mf).1
  have num:=counts P sz x off mf
  have size : arity P f=E.card:=rfl
  change DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f+(∑ i∈E,outsideFee P s T i)-_≤_
  by_cases zero : E.card=0
  · rw [Finset.card_eq_zero.mp zero,Finset.sum_empty,add_zero,size,zero]
    by_cases mem : x∈f
    · simpa [mem,starRole,charge,extra] using plain M sp unit T pos j true hf mem
    · obtain ⟨a,am⟩:=Finset.card_pos.mp (show 0<f.card by rw [(D.incidences.faces _ hf).1];decide)
      simpa [mem,pureRole,charge,extra] using plain M sp unit T pos j false hf am
  by_cases one : E.card=1
  · obtain ⟨k,eq⟩:=Finset.card_eq_one.mp one
    have same : P.inside k=f :=(Finset.mem_filter.mp (eq.symm ▸ Finset.mem_singleton_self k : k∈E)).2
    rw [size,one,eq,Finset.sum_singleton]
    by_cases mem : x∈f
    · simpa [mem,starRole,same] using single P A M sp unit T pos j true sz k (same.symm ▸ mem) away
    · let b:=P.vertices k
      let c:=P.vertices (finRotate P.size k)
      have bc : b≠c:=P.vertices.injective.ne ((sz.symm ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.frame12).1 k).1
      have more : ¬f⊆{b,c}:=fun sub=>by have lim:=(Finset.card_le_card sub).trans Finset.card_le_two;rw [(D.incidences.faces f hf).1] at lim;omega
      obtain ⟨a,am,miss⟩:=Finset.not_subset.mp more
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at miss
      have h:=faceTriangle M sp unit T pos j 3 hf am (same ▸ (P.inside_edge k).1) (same ▸ (P.inside_edge k).2) miss.1 miss.2 bc
      have u:=outside P A M sp unit T pos j 3 (Or.inr (Or.inl rfl)) sz k
      norm_num [mem,pureRole,charge,extra,sideRole,chord,b,c,finRotate_apply] at h u ⊢
      linarith only [h,u]
  · have two : E.card=2:=by omega
    have mem : x∉f:=fun m=>by have:=num.2 m;omega
    obtain ⟨i,k,ne,eq⟩:=Finset.card_eq_two.mp two
    have im : i∈E:=eq.symm ▸ (Finset.mem_insert_self i {k})
    have km : k∈E:=eq.symm ▸ (Finset.mem_insert_of_mem (b := i) (Finset.mem_singleton_self k))
    have a:=(Finset.mem_filter.mp im).2
    have b:=(Finset.mem_filter.mp km).2
    have adj:=adjacent P hf (sz.symm ▸ DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.NinePrice.frame12) ne a b
    rw [size,two,eq,Finset.sum_insert (by simpa using ne : i∉({k}:Finset (Fin P.size))),Finset.sum_singleton]
    simp only [mem,ite_false,sub_zero,pureRole,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide]
    rcases adj with dir|dir
    · subst i
      have h:=adjacent_pair P A M sp unit T pos j sz k (a.trans b.symm)
      rw [b] at h;linarith only [h]
    · subst k
      have h:=adjacent_pair P A M sp unit T pos j sz i (b.trans a.symm)
      rw [a] at h;exact h
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
