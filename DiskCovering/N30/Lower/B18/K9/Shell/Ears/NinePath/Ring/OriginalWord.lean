module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.OriginalPrices

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan B15.PositiveCells.ShellFan B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
variable {whole : originalBlock M.root=Q M.diagram} {span : MixedSpan M.diagram}
variable {A : TwoCuts M.diagram span} (C : Slots M P whole A)

def leftPort : Port M P whole:=⟨C.shell,C.l⟩
def rightPort : Port M P whole:=⟨finRotate P.size C.shell,C.r⟩

private theorem adjacent : C.shell≠finRotate P.size C.shell:=fun h=>P.consecutive_ne M.diagram.normalizedCover _ (congrArg P.vertex h)

theorem marks (two : ears M.diagram=2) : Planar.B18Actual.RunGeometry.marked M P whole={leftPort C,rightPort C}:=by
  symm
  have hL : leftPort C∈Planar.B18Actual.RunGeometry.marked M P whole:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.left_step⟩
  have hR : rightPort C∈Planar.B18Actual.RunGeometry.marked M P whole:=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,C.right_step⟩
  apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hL (Finset.singleton_subset_iff.mpr hR))
  rw [Planar.B18Actual.RunGeometry.ear_count_of_span M P whole span,two,Finset.card_pair (show leftPort C≠rightPort C from
    fun e=>adjacent C (congrArg Sigma.fst e))]

theorem original_jump (two : ears M.diagram=2) (s : Fin P.size) (j : Fin (width M P whole s)) :
    jump M P whole s j=1+(if s=C.shell ∧ j.val+1=width M P whole s then 1 else 0)+
      (if s=finRotate P.size C.shell ∧ j.val=0 then 1 else 0):=by
  let port : Port M P whole:=⟨s,j⟩
  have L : port=leftPort C ↔ s=C.shell ∧ j.val+1=width M P whole s:=by
    constructor
    · intro e
      have h : s=C.shell:=congrArg Sigma.fst e
      subst s
      have same : j=C.l:=by simpa only [port,leftPort,Sigma.mk.inj_iff,heq_eq_eq,true_and] using e
      exact ⟨rfl,same.symm ▸ C.last_index⟩
    · rintro ⟨h,atEnd⟩;subst s
      have eq : j=C.l:=Fin.ext (by have :=C.last_index;omega)
      exact congrArg (Sigma.mk C.shell) eq
  have R : port=rightPort C ↔ s=finRotate P.size C.shell ∧ j.val=0:=by
    constructor
    · intro e
      have h : s=finRotate P.size C.shell:=congrArg Sigma.fst e
      subst s
      have same : j=C.r:=by simpa only [port,rightPort,Sigma.mk.inj_iff,heq_eq_eq,true_and] using e
      exact ⟨rfl,same.symm ▸ C.first_index⟩
    · rintro ⟨h,atStart⟩;subst s
      exact congrArg (Sigma.mk _) (Fin.ext (atStart.trans C.first_index.symm) : j=C.r)
  have diff : port≠leftPort C ∨ port≠rightPort C:=by
    by_cases e : port=leftPort C
    · exact Or.inr (fun h=>adjacent C (((L.mp e).1).symm.trans (R.mp h).1))
    · exact Or.inl e
  have eq : jump M P whole s j=2 ↔ port=leftPort C ∨ port=rightPort C:=by
    rw [←Finset.mem_singleton (a:=rightPort C) (b:=port),←Finset.mem_insert,←marks C two]
    simp [port,Planar.B18Actual.RunGeometry.marked]
  rcases jump_shape_of_span M P whole span s j with ⟨one,_,_⟩|⟨dbl,_,_⟩
  · have miss:=not_or.mp (fun h=>by have :=eq.mpr h;omega)
    rw [one,ite_eq_right (mt L.mpr miss.1),ite_eq_right (mt R.mpr miss.2)]
  · rcases eq.mp dbl with e|e
    · rw [dbl,ite_eq_left (L.mp e),ite_eq_right (mt R.mpr (diff.resolve_left (not_not.mpr e)))]
    · rw [dbl,ite_eq_left (R.mp e),ite_eq_right (mt L.mpr (diff.resolve_right (not_not.mpr e)))]

def plain (s : Fin P.size) : ℕ:=width M P whole s-(if s=C.shell then 1 else 0)-(if s=finRotate P.size C.shell then 1 else 0)

theorem width_word (s : Fin P.size) : width M P whole s=plain C s+(if s=C.shell then 1 else 0)+
    (if s=finRotate P.size C.shell then 1 else 0):=by
  by_cases hs : s=C.shell
  · subst s
    simp only [plain,ite_true,ite_eq_right (adjacent C),Nat.sub_zero,add_zero]
    have :=C.l.isLt;omega
  by_cases hn : s=finRotate P.size C.shell
  · subst s
    simp only [plain,ite_eq_right hs,ite_true,Nat.sub_zero,add_zero]
    have :=C.r.isLt;omega
  simp only [plain,ite_eq_right hs,ite_eq_right hn,Nat.sub_zero,add_zero]

theorem step_word (two : ears M.diagram=2) (s : Fin P.size) :
    Planar.B18Actual.RunGeometry.steps M P whole s=plain C s+2*(if s=C.shell then 1 else 0)+
      2*(if s=finRotate P.size C.shell then 1 else 0):=by
  rw [Planar.B18Actual.RunGeometry.sum_steps]
  simp_rw [original_jump C two]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  have L : (∑j : Fin (width M P whole s),if s=C.shell ∧ j.val+1=width M P whole s then 1 else 0)=
      (if s=C.shell then (1:ℕ) else 0):=by
    by_cases h : s=C.shell
    · subst s
      have eq (j : Fin (width M P whole C.shell)) : j.val+1=width M P whole C.shell ↔ j=C.l:=
        ⟨fun e=>Fin.ext (by have :=C.last_index;omega),fun e=>e.symm ▸ C.last_index⟩
      simp [eq]
    · simp only [h,false_and,ite_false,Finset.sum_const_zero]
  have R : (∑j : Fin (width M P whole s),if s=finRotate P.size C.shell ∧ j.val=0 then 1 else 0)=
      (if s=finRotate P.size C.shell then (1:ℕ) else 0):=by
    by_cases h : s=finRotate P.size C.shell
    · subst s
      have eq (j : Fin (width M P whole (finRotate P.size C.shell))) : j.val=0 ↔ j=C.r:=
        ⟨fun e=>Fin.ext (e.trans C.first_index.symm),fun e=>e.symm ▸ C.first_index⟩
      simp [eq]
    · simp only [h,false_and,ite_false,Finset.sum_const_zero]
  rw [L,R]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_id]
  rw [width_word C s]
  omega

theorem fourteen (hb : M.diagram.B=18) (two : ears M.diagram=2) : ∑s,plain C s=14:=by
  have total:=(runs_of_span M P whole span).total
  simp_rw [←Planar.B18Actual.RunGeometry.sum_steps,step_word C two] at total
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at total
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,hb] at total
  omega

theorem range (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2) (s : Fin P.size) :
    plain C s≤ if s=C.shell ∨ s=finRotate P.size C.shell then 2 else 4:=by
  have lim:=(Planar.B18Actual.RunGeometry.prefix_cap_of_span M P whole ⟨by omega,hb.le⟩ hm.le span s _ le_rfl).1
  change Planar.B18Actual.RunGeometry.steps M P whole s≤4 at lim
  rw [step_word C two] at lim
  by_cases h : s=C.shell
  · rw [ite_eq_left h,ite_eq_right (h ▸ adjacent C)] at lim
    rw [ite_eq_left (Or.inl h)]; omega
  · by_cases g : s=finRotate P.size C.shell
    · rw [ite_eq_right h,ite_eq_left g] at lim
      rw [ite_eq_left (Or.inr g)]; omega
    · rw [ite_eq_right h,ite_eq_right g] at lim
      rw [ite_eq_right (not_or.mpr ⟨h,g⟩)]; omega

/-- The two extra original owner steps are at adjoining ends. There are
fourteen ordinary steps, with the original width bound at every shell. -/
theorem original_word (hm : M.diagram.m=30) (hb : M.diagram.B=18) (two : ears M.diagram=2)
    (hk : P.size=9) (t : M.diagram.Face) (center : t.val=deepSites M.diagram.center)
    (A : TwoCuts M.diagram span) : ∃C : Slots M P whole A,
    Charges C ∧ Ports M P whole ∧ (∑s,plain C s)=14 ∧ (∀s,plain C s≤ if s=C.shell ∨ s=finRotate P.size C.shell then 2 else 4) ∧
    ∀s j,jump M P whole s j=1+(if s=C.shell ∧ j.val+1=width M P whole s then 1 else 0)+
      (if s=finRotate P.size C.shell ∧ j.val=0 then 1 else 0):=by
  obtain ⟨W⟩:=cut_positions M P whole hm hb two hk t center A
  exact ⟨W,original_prices W hm hb two,ports M P whole span,fourteen W hb two,range W hm hb two,original_jump W two⟩

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
