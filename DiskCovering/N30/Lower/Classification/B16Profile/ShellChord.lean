module

public import DiskCovering.N30.Lower.Classification.B16Profile.ShellEars
public import DiskCovering.N30.Lower.Classification.B16Profile.DeepPair

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchIncidence
open B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.ShortCaps

private theorem near_triple_mem (k : ℕ) (hk : k=10 ∨ k=11) :
    ∀ a b c : Fin k,a≠b → a≠c → b≠c →
      (3≤(b-a).val → (b-a).val≤k-3 → False) → (3≤(c-a).val → (c-a).val≤k-3 → False) →
      (3≤(c-b).val → (c-b).val≤k-3 → False) →
      ∃ i : Fin k,(a=(finRotate k).symm i ∨ a=i ∨ a=finRotate k i) ∧
        (b=(finRotate k).symm i ∨ b=i ∨ b=finRotate k i) ∧
        (c=(finRotate k).symm i ∨ c=i ∨ c=finRotate k i) := by
  rcases hk with rfl|rfl <;> decide +kernel

open scoped Classical

private theorem near_triple (k : ℕ) (hk : k=10 ∨ k=11) :
    ∀ a b c : Fin k,a≠b → a≠c → b≠c →
      (3≤(b-a).val → (b-a).val≤k-3 → False) → (3≤(c-a).val → (c-a).val≤k-3 → False) →
      (3≤(c-b).val → (c-b).val≤k-3 → False) → ∃ i : Fin k,({a,b,c}:Finset _)=tripleVertices k i := by
  intro a b c ab ac bc ha hb hc
  obtain ⟨i,ia,ib,ic⟩:=near_triple_mem k hk a b c ab ac bc ha hb hc
  refine ⟨i,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · simpa [tripleVertices] using ia
    · simpa [tripleVertices] using ib
    · simpa [tripleVertices] using ic
  · have h3 : ({a,b,c} : Finset (Fin k)).card=3:=by
      rw [Finset.card_insert_of_notMem (by simp [ab,ac]),Finset.card_pair bc]
    rw [h3]
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem walk_closed {α : Type} (G : SimpleGraph α) (S : α→Prop)
    (closed : ∀ x y,S x → G.Adj x y → S y) {a b : α} (w : G.Walk a b) : S a→S b := by
  induction w with
  | nil => exact id
  | cons edge _ ih => exact fun ha=>ih (closed _ _ ha edge)

/-- A true triangle on three consecutive shell labels fills the entire core star
at its middle label. Both rim rods have exactly one inner incident face. -/
theorem consecutive_tip (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size) (f : M.diagram.Face)
    (eq : f.val=(tripleVertices P.size i).image P.vertex) :
    i∈tips M P ∧ P.insideFace i=f := by
  let D:=M.diagram
  let v:=P.vertex i
  let l:=(finRotate P.size).symm i
  let r:=finRotate P.size i
  let S:=fun x : Fin D.m=>x=P.vertex l ∨ x=P.vertex r
  have rot : finRotate P.size l=i:=(finRotate P.size).apply_symm_apply i
  have ff : f.val={P.vertex l,v,P.vertex r}:=by simpa [tripleVertices,l,r,v] using eq
  have fv : v∈f.val:=by rw [ff]; simp
  have fl : P.vertex l∈f.val:=by rw [ff]; simp
  have fr : P.vertex r∈f.val:=by rw [ff]; simp
  have orig (s : Fin P.size) : P.vertex s∈originalBlock M.root:=(Finset.mem_inter.mp (P.vertex_mem s)).1
  have inside : f.val⊆originalBlock M.root:=by
    rw [ff,Finset.insert_subset_iff,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨orig l,orig i,orig r⟩
  have unique (a : Fin P.size) (fa : P.vertex a∈f.val) (fb : P.vertex (finRotate P.size a)∈f.val)
      {g : D.Face} (sg : g.val⊆originalBlock M.root) (ga : P.vertex a∈g.val)
      (gb : P.vertex (finRotate P.size a)∈g.val) : g=f := by
    let X:=pairFaces D.center (originalBlock M.root) (P.vertex a) (P.vertex (finRotate P.size a))
    have count : X.card=1:=pair_card_one_of_rim D.normalizedCover (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P a)
    exact Finset.card_le_one.mp count.le g (mem_pairFaces.mpr ⟨sg,ga,gb⟩) f (mem_pairFaces.mpr ⟨inside,fa,fb⟩)
  let G:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.link D.center (originalBlock M.root) v
  have propagate (x y : Fin D.m) (hx : S x) (edge : G.Adj x y) : S y:=by
    obtain ⟨_,_,yv,g,vg,xg,yg,sg⟩:=edge
    have same : g=f:=by
      rcases hx with xl|xr
      · apply unique l fl (rot.symm ▸ fv) sg (xl ▸ xg)
        simpa only [rot] using vg
      · exact unique i fv fr sg vg (xr ▸ xg)
    rw [same,ff] at yg
    rcases Finset.mem_insert.mp yg with yes|no
    · exact Or.inl yes
    · exact Or.inr (Finset.mem_singleton.mp ((Finset.mem_insert.mp no).resolve_left yv))
  have neighbor {x : Fin D.m} (xm : x∈originalBlock M.root) (ex : VoronoiAdjacent D.center v x) : S x:=by
    have adj:=DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f (P.consecutive_ne D.normalizedCover i) fv fr
    have deep : deepSites D.center⊆originalBlock M.root:=by rw [whole]; exact Finset.sdiff_subset
    obtain ⟨w⟩:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.original_link_reachable D.normalizedCover M.root M.deep deep
      (orig i) (orig r) xm adj ex
    exact walk_closed G S propagate w (Or.inr rfl)
  have all {g : D.Face} (gv : v∈g.val) (sg : g.val⊆originalBlock M.root) : g=f:=by
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le _ (by rw [g.card,f.card])
    intro x xg
    by_cases h : x=v
    · exact h.symm ▸ fv
    have H:=neighbor (sg xg) (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D g (Ne.symm h) gv xg)
    exact H.elim (fun a=>a.symm ▸ fl) (fun a=>a.symm ▸ fr)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,all (rim_inside M P i).1 (P.inside_subset i)⟩
  apply Finset.card_le_one.mpr
  intro g hg t ht
  have t_eq {a : D.Face} (ha : a∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center v∩layer D (Q D) 3) : a=f:=
    all ((mem_star _ _).mp (Finset.mem_inter.mp ha).1)
      (whole.symm ▸ (core_iff D a).mp (Finset.mem_inter.mp ha).2)
  exact (t_eq hg).trans (t_eq ht).symm

theorem shell_faces_are_tips (whole : originalBlock M.root=Q M.diagram) (hk : P.size=10 ∨ P.size=11)
    (short : ∀ x y : Fin P.size,3≤(y-x).val → (y-x).val≤P.size-3 →
      ¬VoronoiAdjacent M.diagram.center (P.vertex x) (P.vertex y)) :
    shellTriangles M.diagram⊆(tips M P).image P.insideFace := by
  let D:=M.diagram
  intro f hf
  have inS:=(Finset.mem_filter.mp hf).2
  have found (x : Fin D.m) (hx : x∈f.val) : ∃ i : Fin P.size,P.vertex i=x:=by
    have both : x∈originalBlock M.root∩shellSites D.center :=
      Finset.mem_inter.mpr ⟨whole.symm ▸ (Finset.mem_filter.mp (inS hx)).1,inS hx⟩
    rw [←P.vertex_image] at both
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp both; exact ⟨i,eq⟩
  obtain ⟨a,ea⟩:=found _ (f.labels_mem 0)
  obtain ⟨b,eb⟩:=found _ (f.labels_mem 1)
  obtain ⟨c,ec⟩:=found _ (f.labels_mem 2)
  have dis {x y : Fin P.size} {s t : Fin 3} (ex : P.vertex x=f.labels s) (ey : P.vertex y=f.labels t)
      (st : s≠t) : x≠y:=fun e=>st (f.labels.injective (ex.symm.trans ((congrArg P.vertex e).trans ey)))
  let T : Finset (Fin P.size):={a,b,c}
  have fe : T.image P.vertex=f.val:=by
    simp only [T,Finset.image_insert,Finset.image_singleton,ea,eb,ec]
    symm
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.face_vertices_of_three D.normalizedCover f
      (f.labels.injective.ne (by decide : (0:Fin 3)≠1)) (f.labels.injective.ne (by decide : (0:Fin 3)≠2))
      (f.labels.injective.ne (by decide : (1:Fin 3)≠2)) (f.labels_mem 0) (f.labels_mem 1) (f.labels_mem 2)
  have near (x : Fin P.size) (hx : x∈T) (y : Fin P.size) (hy : y∈T)
      (lo : 3≤(y-x).val) (hi : (y-x).val≤P.size-3) : False:=by
    have dif : x≠y:=by rintro rfl; simp [Fin.sub_def,Nat.sub_add_cancel x.isLt.le] at lo
    exact short x y lo hi (DiskCovering.N30.Lower.Classification.NineShellEars.face_adjacent D f (P.vertex.injective.ne dif)
      (fe ▸ Finset.mem_image_of_mem P.vertex hx) (fe ▸ Finset.mem_image_of_mem P.vertex hy))
  obtain ⟨i,ei⟩:=near_triple P.size hk a b c (dis ea eb (by decide)) (dis ea ec (by decide))
    (dis eb ec (by decide)) (near a (by simp [T]) b (by simp [T])) (near a (by simp [T]) c (by simp [T]))
    (near b (by simp [T]) c (by simp [T]))
  rw [show T=tripleVertices P.size i from ei] at fe
  obtain ⟨tip,same⟩:=consecutive_tip M P whole i f fe.symm
  exact Finset.mem_image.mpr ⟨i,tip,same⟩

/-- Every eleven-shell 29/16 diagram must have a true shell-shell edge that skips
at least two other labels on *both* sides of the original shell cycle. -/
theorem long_chord (hn : M.diagram.m=29) (hb : M.diagram.B=16) (hk : P.size=11) :
    ∃ i j : Fin P.size,3≤(j-i).val ∧ (j-i).val≤8 ∧ VoronoiAdjacent M.diagram.center (P.vertex i) (P.vertex j) := by
  let D:=M.diagram
  obtain ⟨_,_,whole,_⟩:=DiskCovering.N30.Lower.Classification.OriginalShape.sixteen_29 M hn hb
  obtain ⟨_,_,_,_,_,_,_,three⟩:=eleven M hn hb P hk
  have two:=at_most_two M P hn hb whole (Or.inr hk)
  by_contra! short
  have sub:=shell_faces_are_tips M P whole (Or.inr hk) (fun x y lo hi=>
    short x y lo (le_trans hi (by omega)))
  have payer:=(Finset.card_le_card sub).trans Finset.card_image_le
  omega

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
