module

public import DiskCovering.N27.Lower.B16.Classification.B16EightFaceTemplateChecks

@[expose] public section

/-! Soundness of the finite template predicates and the central-block embedding. -/
namespace DiskCovering.N27.Classification.B16EightFaceTemplates
open B16EightLayerData B16EightCentralGrammar Residual

theorem classify_triangle (s : Fin 8) (a b c : Fin 27)
    (hab : edge a b=true) (hbc : edge b c=true) (hca : edge c a=true)
    (hp : ShellPairs s (tri a b c)) : tri a b c∈templates s := by
  have hs := (Finset.checkAll_eq_true _ _).mp classify_checked s (Finset.mem_univ _)
  have ha := (Finset.checkAll_eq_true _ _).mp hs a (Finset.mem_univ _)
  have hb := (Finset.checkAll_eq_true _ _).mp ha b (Finset.mem_univ _)
  have hc := (Finset.checkAll_eq_true _ _).mp hb c (Finset.mem_univ _)
  exact (of_decide_eq_true hc) hab hbc hca hp

theorem deep_face_inBlock (s : Fin 8) (d : Fin 3) (f : Finset (Fin 27))
    (hf : f∈templates s) (hd : deep d∈f) : inBlock f :=
  (of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp (deepMembersChecked s d) f hf)) hd

theorem block_injective : Function.Injective block := by
  intro a b h
  apply Fin.ext
  have hh := congrArg Fin.val h
  change 16+a.val=16+b.val at hh
  omega

@[simp] theorem mem_embed (a : Fin 11) (f : Finset (Fin 11)) : block a∈embed f ↔ a∈f :=
  by
    constructor
    · intro h
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp h
      exact block_injective hba ▸ hb
    · intro h
      exact Finset.mem_image.mpr ⟨a,h,rfl⟩

theorem embed_injective : Function.Injective embed := by
  intro f g h
  ext a
  rw [← mem_embed,← mem_embed,h]

@[simp] theorem block_shell (j : Fin 8) : block (B16EightCentralGrammar.shell j)=shell j := rfl
@[simp] theorem block_deep (d : Fin 3) : block (B16EightCentralGrammar.deep d)=deep d := by
  apply Fin.ext
  change 16+(8+d.val)=24+d.val
  omega

theorem embed_inner (s : Fin 8) (j : Fin 8) :
    embed (B16EightCentralGrammar.innerFace s j)=inner s j := by
  simp [embed,B16EightCentralGrammar.innerFace,B16EightCentralGrammar.triangle,inner,tri]

theorem embed_bridge (j : Fin 8) (p : Fin 3) :
    embed (B16EightCentralGrammar.bridgeFace j p)=bridge j p := by
  simp [embed,B16EightCentralGrammar.bridgeFace,B16EightCentralGrammar.triangle,bridge,tri]

theorem embed_central :
    embed (B16EightCentralGrammar.triangle (B16EightCentralGrammar.deep 0)
      (B16EightCentralGrammar.deep 1) (B16EightCentralGrammar.deep 2))=central := by
  simp [embed,B16EightCentralGrammar.triangle,central,tri]

end DiskCovering.N27.Classification.B16EightFaceTemplates
