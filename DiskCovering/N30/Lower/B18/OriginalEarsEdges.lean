module

public import DiskCovering.N30.Lower.B18.OriginalEarsTariff

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation Classification.BoundaryFacePrices
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

abbrev exterior (i : Fin D.B) := Finset.univ\steps D i 3

/-- An SOO either uses a surviving original switch or the cut chord. -/
theorem subscribers (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i : Fin D.B}
    (P : TripleChord D i) {f : D.Face} (hf : f∈layer D (Q D) 1) :
    (∃ j∈exterior D i,face D j=f) ∨ (vertex D i 0∈f.val ∧ vertex D i 3∈f.val) := by
  have eq:=all_two D hb hn hU P
  have no : f∉Classification.OwnerChord.cap D P:=fun h=>mixed D f hf ((pure_iff D f).mpr (eq.symm ▸ h))
  have insideMiss (r : ℕ) (lo : 0<r) (hi : r<3) : vertex D i r∉f.val:=fun h=>
    no (inside_star D P (Classification.OwnerChord.internal_eighteen D hb (by decide) (by decide) P) (by omega) lo hi f h)
  obtain ⟨a,b,ne,ha,hb'⟩:=owners D f hf
  have one (u v : Fin D.B) (hu : O D u∈f.val) (hv : O D v∈f.val) (e : path D u 1=v) :
      ∃ j∈exterior D i,face D j=f:=by
    have next : N D u=v:=(path_step D u 0).symm.trans e
    have hv' : O D (N D u)∈f.val:=next.symm ▸ hv
    refine ⟨u,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩,
      common_outer_impossible D u (boundary_labels D u).1 (boundary_labels D u).2.1 hu hv'⟩
    intro mem
    obtain ⟨r,hr,er⟩:=Finset.mem_image.mp mem
    have r3:=Finset.mem_range.mp hr
    subst u
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
    · exact insideMiss 1 (by decide) (by decide) (by simpa only [vertex,path_step D i 0] using hv')
    · exact insideMiss 1 (by decide) (by decide) hu
    · exact insideMiss 2 (by decide) (by decide) hu
  have longer (u v : Fin D.B) (ab : O D u≠O D v) (hu : O D u∈f.val) (hv : O D v∈f.val) (k : ℕ)
      (lo : 2≤k) (hi : k≤3) (e : path D u k=v) : vertex D i 0∈f.val ∧ vertex D i 3∈f.val:=by
    subst v
    have edge:=original_pair D ab hu hv
    obtain ⟨g,cap,gu,gv⟩:=Classification.OwnerChord.chord_face D (by omega : k≤D.B) edge
      (Classification.OwnerChord.internal_eighteen D hb lo (by omega) edge)
    have pure:=cap_pure D hb hn hU lo hi edge cap
    have same : g∈Classification.OwnerChord.cap D P:=eq ▸ (pure_iff D g).mp pure
    have ends {z : Fin D.m} (zg : z∈g.val) (zf : z∈f.val) : z=vertex D i 0 ∨ z=vertex D i 3:=by
      obtain ⟨r,r3,er⟩:=(cap_sites D hb hn hU (by decide) (by decide) P same).1 z zg
      subst z
      by_cases e0 : r=0
      · exact Or.inl (congrArg (vertex D i) e0)
      by_cases e3 : r=3
      · exact Or.inr (congrArg (vertex D i) e3)
      exact (insideMiss r (by omega) (by omega) zf).elim
    rcases ends gu hu with A|A <;> rcases ends gv hv with B|B
    · exact (ab (A.trans B.symm)).elim
    · exact ⟨A ▸ hu,B ▸ hv⟩
    · exact ⟨B ▸ hv,A ▸ hu⟩
    · exact (ab (A.trans B.symm)).elim
  obtain ⟨k,lo,hi,turn⟩:=Classification.OwnerChord.span_three D hb hn hU (original_pair D ne ha hb')
  by_cases unit : k=1
  · subst k
    exact Or.inl (turn.elim (one a b ha hb') (one b a hb' ha))
  · exact Or.inr (turn.elim (longer a b ne ha hb' k (by omega) hi)
      (longer b a ne.symm hb' ha k (by omega) hi))

theorem cut_unique (hb : D.B=18) (hn : D.m≤30) (hU : D.rho<upperRadius) {i : Fin D.B} (P : TripleChord D i)
    {f g : D.Face} (ff : f∈layer D (Q D) 1) (gg : g∈layer D (Q D) 1)
    (fa : vertex D i 0∈f.val) (fb : vertex D i 3∈f.val)
    (ga : vertex D i 0∈g.val) (gb : vertex D i 3∈g.val) : f=g:=by
  obtain ⟨e,mem,ea,eb⟩:=Classification.OwnerChord.chord_face D (by omega : 3≤D.B) P (Classification.OwnerChord.internal_eighteen D hb (by decide) (by decide) P)
  have pure:=cap_pure D hb hn hU (by decide) (by decide) P mem
  have ef : e≠f:=fun h=>mixed D f ff (h ▸ pure)
  have eg : e≠g:=fun h=>mixed D g gg (h ▸ pure)
  have pair (x : D.Face) (a : vertex D i 0∈x.val) (b : vertex D i 3∈x.val) :=
    (directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover x) (vertex D i 0) (vertex D i 3)).mpr
      ⟨P.1,positiveTriangle_vertices x ▸ a,positiveTriangle_vertices x ▸ b⟩
  rcases pair e ea eb with E|E <;> rcases pair f fa fb with F|F <;> rcases pair g ga gb with G|G
  all_goals
    first
    | exact directed_edge_unique D.normalizedCover f g _ F G
    | exact (ef (directed_edge_unique D.normalizedCover e f _ E F)).elim
    | exact (eg (directed_edge_unique D.normalizedCover e g _ E G)).elim

end
end DiskCovering.N30.Lower.B18.OriginalEars
