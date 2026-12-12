module

public import DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator
public import DiskCovering.N27.Lower.Classification.ShellCycleCoordinates
public import DiskCovering.N27.Lower.Exact.BoundaryDihedral
public import DiskCovering.Exact.Certificate.FinsetMembershipIndex

@[expose] public section

/-! Transport of the complete finite one-deep grammar under a single
shell-ring relabeling.  Integer keys speed finite membership queries;
each accepted query is still compared with its full original face set.
The deep label is fixed, and all shell faces use the same permutation. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepCentralReindex
open DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator DiskCovering.Exact DiskCovering.N27.Lower.Exact DiskCovering.Exact.Certificate DiskCovering.Exact.Interval DiskCovering.N27.Lower.Classification.ShellCycleCoordinates
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def extend {n k : ℕ} (e : Fin n ≃ Fin k) : Label n ≃ Label k where
  toFun := Fin.addCases (fun j => shellLabel (e j)) (fun _ : Fin 1 => deepLabel k)
  invFun := Fin.addCases (fun j => shellLabel (e.symm j)) (fun _ : Fin 1 => deepLabel n)
  left_inv := by
    intro a
    refine Fin.addCases ?_ ?_ a
    · intro j
      simp only [shellLabel,Fin.addCases_left,Equiv.symm_apply_apply]
    · intro j
      have hj : j=(0 : Fin 1) := Subsingleton.elim _ _
      subst j
      simp only [deepLabel,Fin.addCases_right]
  right_inv := by
    intro a
    refine Fin.addCases ?_ ?_ a
    · intro j
      simp only [shellLabel,Fin.addCases_left,Equiv.apply_symm_apply]
    · intro j
      have hj : j=(0 : Fin 1) := Subsingleton.elim _ _
      subst j
      simp only [deepLabel,Fin.addCases_right]

@[simp] theorem extend_shell {n k : ℕ} (e : Fin n ≃ Fin k) (j : Fin n) :
    extend e (shellLabel j)=shellLabel (e j) := by
  simp only [extend,Equiv.coe_fn_mk,shellLabel,Fin.addCases_left]

@[simp] theorem extend_deep {n k : ℕ} (e : Fin n ≃ Fin k) :
    extend e (deepLabel n)=deepLabel k := by
  simp only [extend,Equiv.coe_fn_mk,deepLabel,Fin.addCases_right]

def transport {n k : ℕ} (e : Fin n ≃ Fin k) (T : Complex n) : Complex k :=
  T.image (fun f => f.image (extend e))

def code {n : ℕ} (T : Complex n) : ℕ :=
  ∑ f∈T,2^(∑ j∈f,2^j.val)

def check (n : ℕ) (_hn : n≤12) : Bool := decide (3≤n)

theorem checked_nine : check 9 (by decide)=true := by decide
theorem checked_ten : check 10 (by decide)=true := by decide
theorem checked_eleven : check 11 (by decide)=true := by decide

private theorem gapsList_nodup {n : ℕ} (N : Finset (Fin n)) :
    (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.gapsList N).Nodup := by
  classical
  unfold DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.gapsList
  have hdisj : ∀ a₁ a₂ : Fin n, a₁ ≠ a₂ →
      ∀ x ∈ ((List.finRange n).filter (fun b => decide ((a₁, b) ∈ DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N))).map
          (fun b => (a₁, b)),
        x ∉ ((List.finRange n).filter (fun b => decide ((a₂, b) ∈ DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N))).map
          (fun b => (a₂, b)) := by
    intro a₁ a₂ hne x hx₁ hx₂
    rw [List.mem_map] at hx₁ hx₂
    obtain ⟨b₁, _, rfl⟩ := hx₁
    obtain ⟨b₂, _, he⟩ := hx₂
    exact hne (Prod.ext_iff.mp he).1.symm
  have hall : ∀ (l : List (Fin n)), l.Nodup →
      (l.flatMap fun a =>
        ((List.finRange n).filter (fun b => decide ((a, b) ∈ DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N))).map
          (fun b => (a, b))).Nodup := by
    intro l hl
    induction l with
    | nil => simp
    | cons a rest ih =>
        rw [List.flatMap_cons, List.nodup_append]
        obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
        refine ⟨?_, ih hrest, ?_⟩
        · exact ((List.nodup_finRange n).filter _).map (fun _ _ h => (Prod.ext_iff.mp h).2)
        · intro x hx₁ y hx₂ hxy
          subst y
          rw [List.mem_flatMap] at hx₂
          obtain ⟨a₂, ha₂, hmem⟩ := hx₂
          exact hdisj a a₂ (fun he => ha (he ▸ ha₂)) x hx₁ hmem
  exact hall (List.finRange n) (List.nodup_finRange n)

private theorem mem_assemble_func {n : ℕ} (hn : n ≤ 12) (N : Finset (Fin n)) :
    ∀ {L : List (Fin n × Fin n)}, L.Nodup → ∀ {T : Complex n},
      T ∈ DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.assemble hn N L →
      ∃ f : Fin n × Fin n → Complex n,
        (∀ ab ∈ L, f ab ∈ DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonChoices hn ab.1 ab.2) ∧
        T = DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.star N ∪ L.toFinset.biUnion f := by
  classical
  intro L hL
  induction L with
  | nil =>
      intro T hT
      simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.assemble, Finset.mem_singleton] at hT
      refine ⟨fun _ => ∅, fun ab hab => False.elim (List.not_mem_nil hab), ?_⟩
      simp [hT]
  | cons ab rest ih =>
      intro T hT
      obtain ⟨hnotin, hrest⟩ := List.nodup_cons.mp hL
      simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.assemble, Finset.mem_image] at hT
      obtain ⟨⟨F, U⟩, hFU, rfl⟩ := hT
      obtain ⟨hF, hU⟩ := Finset.mem_product.mp hFU
      obtain ⟨f', hf', hUeq⟩ := ih hrest hU
      let f : Fin n × Fin n → Complex n := fun p => if p = ab then F else f' p
      refine ⟨f, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · simpa only [f, ite_eq_left rfl] using hF
        · have hne : p ≠ ab := fun he => hnotin (he ▸ hp')
          simpa only [f, ite_eq_right hne] using hf' p hp'
      · have hbi : rest.toFinset.biUnion f = rest.toFinset.biUnion f' := by
          apply Finset.biUnion_congr rfl
          intro p hp
          have hne : p ≠ ab := fun he => hnotin (he ▸ List.mem_toFinset.mp hp)
          simp [f, hne]
        rw [hUeq, List.toFinset_cons, Finset.biUnion_insert, hbi]
        simp only [f, ite_eq_left rfl]
        rw [Finset.union_left_comm]

private theorem mem_choices_func {n : ℕ} (hn : n ≤ 12) (N : Finset (Fin n))
    {T : Complex n} (hT : T ∈ DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.choices hn N) :
    ∃ f : Fin n × Fin n → Complex n,
      (∀ ab ∈ DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N,
        f ab ∈ DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonChoices hn ab.1 ab.2) ∧
      T = DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.star N ∪ (DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N).biUnion f := by
  classical
  obtain ⟨f, hf, hTeq⟩ := mem_assemble_func hn N (gapsList_nodup N) hT
  have hto : (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.gapsList N).toFinset = DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N := by
    ext ab
    rw [List.mem_toFinset, DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.mem_gapsList]
  refine ⟨f, fun ab hab => hf ab ((DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.mem_gapsList N ab).mpr hab), ?_⟩
  simpa only [hto] using hTeq

private theorem compatible_symm {f g : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle}
    (h : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Compatible f g) : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Compatible g f := by
  intro e he d hd hc
  rcases hc with hc | hc
  · exact h d hd e he (Or.inr hc)
  · exact h d hd e he (Or.inl hc)

private theorem compatible_left_right {l m h : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex}
    {f g : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle}
    (hf : f ⊆ DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval l m) (hg : g ⊆ DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval m h) :
    DiskCovering.N27.Lower.Classification.OneDeepPolygon.Compatible f g := by
  intro e he d hd hc
  have he' := (Finset.mem_filter.mp he).2
  have hd' := (Finset.mem_filter.mp hd).2
  have he2 : e.2 ≤ m := (Finset.mem_Icc.mp (hf he'.2.2)).2
  have hd1 : m ≤ d.1 := (Finset.mem_Icc.mp (hg hd'.2.1)).1
  have hle : e.2.val ≤ d.1.val := le_trans he2 hd1
  simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.Cross, Fin.lt_def] at hc
  rcases hc with hc | hc <;> omega

private theorem root_triangle_edges {l m h : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex}
    (hlm : l < m) (hmh : m < h) {e : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Edge}
    (he : e ∈ DiskCovering.N27.Lower.Classification.OneDeepPolygon.edges ({l, m, h} : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle)) :
    e = (l, m) ∨ e = (l, h) ∨ e = (m, h) := by
  have he' := (Finset.mem_filter.mp he).2
  have hlt : e.1.val < e.2.val := he'.1
  have hlm' : l.val < m.val := hlm
  have hmh' : m.val < h.val := hmh
  have h1 : e.1 = l ∨ e.1 = m ∨ e.1 = h := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using he'.2.1
  have h2 : e.2 = l ∨ e.2 = m ∨ e.2 = h := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using he'.2.2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with h2 | h2 | h2
  · rw [h2] at hlt; omega
  · left; exact Prod.ext rfl h2
  · right; left; exact Prod.ext rfl h2
  · rw [h2] at hlt; omega
  · rw [h2] at hlt; omega
  · right; right; exact Prod.ext rfl h2
  · rw [h2] at hlt; omega
  · rw [h2] at hlt; omega
  · rw [h2] at hlt; omega

private theorem compatible_root_left {l m h : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex}
    (hlm : l < m) (hmh : m < h) {f : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle}
    (hf : f ⊆ DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval l m) :
    DiskCovering.N27.Lower.Classification.OneDeepPolygon.Compatible ({l, m, h} : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle) f := by
  intro e he d hd hc
  have hd' := (Finset.mem_filter.mp hd).2
  have hd1 : l ≤ d.1 := (Finset.mem_Icc.mp (hf hd'.2.1)).1
  have hd2 : d.2 ≤ m := (Finset.mem_Icc.mp (hf hd'.2.2)).2
  have hlt : d.1.val < d.2.val := hd'.1
  have hl' : l.val ≤ d.1.val := hd1
  have hm' : d.2.val ≤ m.val := hd2
  have hlm' : l.val < m.val := hlm
  have hmh' : m.val < h.val := hmh
  simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.Cross, Fin.lt_def] at hc
  rcases root_triangle_edges hlm hmh he with rfl | rfl | rfl <;>
    rcases hc with hc | hc <;> dsimp at hc <;> omega

private theorem compatible_root_right {l m h : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex}
    (hlm : l < m) (hmh : m < h) {f : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle}
    (hf : f ⊆ DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval m h) :
    DiskCovering.N27.Lower.Classification.OneDeepPolygon.Compatible ({l, m, h} : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle) f := by
  intro e he d hd hc
  have hd' := (Finset.mem_filter.mp hd).2
  have hd1 : m ≤ d.1 := (Finset.mem_Icc.mp (hf hd'.2.1)).1
  have hd2 : d.2 ≤ h := (Finset.mem_Icc.mp (hf hd'.2.2)).2
  have hlt : d.1.val < d.2.val := hd'.1
  have hm' : m.val ≤ d.1.val := hd1
  have hh' : d.2.val ≤ h.val := hd2
  have hlm' : l.val < m.val := hlm
  have hmh' : m.val < h.val := hmh
  simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.Cross, Fin.lt_def] at hc
  rcases root_triangle_edges hlm hmh he with rfl | rfl | rfl <;>
    rcases hc with hc | hc <;> dsimp at hc <;> omega

private theorem compatible_root_self {l m h : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex}
    (hlm : l < m) (hmh : m < h) :
    DiskCovering.N27.Lower.Classification.OneDeepPolygon.Compatible ({l, m, h} : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle) {l, m, h} := by
  intro e he d hd hc
  have hlm' : l.val < m.val := hlm
  have hmh' : m.val < h.val := hmh
  simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.Cross, Fin.lt_def] at hc
  rcases root_triangle_edges hlm hmh he with rfl | rfl | rfl <;>
    rcases root_triangle_edges hlm hmh hd with rfl | rfl | rfl <;>
    rcases hc with hc | hc <;> dsimp at hc <;> omega

private theorem valid_of_mem_triangulations (fuel : ℕ) :
    ∀ (l h : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex), l ≤ h →
      ∀ (F : Finset DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle),
        F ∈ DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations fuel l h → DiskCovering.N27.Lower.Classification.OneDeepPolygon.Valid l h F := by
  classical
  induction fuel with
  | zero =>
      intro l h hlh F hF
      by_cases hs : h.val ≤ l.val + 1
      · simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations, ite_eq_left hs, Finset.mem_singleton] at hF
        subst F
        refine ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h), fun e => ?_⟩
        simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary, Finset.sum_empty, DiskCovering.N27.Lower.Classification.OneDeepPolygon.polygonBoundary]
        by_cases h1 : l ≤ e.1 ∧ e.2.val = e.1.val + 1 ∧ e.2 ≤ h <;>
          by_cases h2 : l < h ∧ e = (l, h)
        · simp only [ite_eq_left h1, ite_eq_left h2]
          decide
        · exfalso
          apply h2
          have ha : l.val ≤ e.1.val := h1.1
          have hb : e.2.val = e.1.val + 1 := h1.2.1
          have hc : e.2.val ≤ h.val := h1.2.2
          have hlt_lh : l < h := by show l.val < h.val; omega
          exact ⟨hlt_lh, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
        · exfalso
          apply h1
          have hlt : l.val < h.val := h2.1
          have he1 : e.1 = l := congrArg Prod.fst h2.2
          have he2 : e.2 = h := congrArg Prod.snd h2.2
          refine ⟨by rw [he1], ?_, by rw [he2]⟩
          rw [he1, he2]
          omega
        · simp [h1, h2]
      · simp [DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations, hs] at hF
  | succ fuel ih =>
      intro l h hlh F hF
      by_cases hs : h.val ≤ l.val + 1
      · simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations, ite_eq_left hs, Finset.mem_singleton] at hF
        subst F
        refine ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
          fun _ h => False.elim (Finset.notMem_empty _ h), fun e => ?_⟩
        simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary, Finset.sum_empty, DiskCovering.N27.Lower.Classification.OneDeepPolygon.polygonBoundary]
        by_cases h1 : l ≤ e.1 ∧ e.2.val = e.1.val + 1 ∧ e.2 ≤ h <;>
          by_cases h2 : l < h ∧ e = (l, h)
        · simp only [ite_eq_left h1, ite_eq_left h2]
          decide
        · exfalso
          apply h2
          have ha : l.val ≤ e.1.val := h1.1
          have hb : e.2.val = e.1.val + 1 := h1.2.1
          have hc : e.2.val ≤ h.val := h1.2.2
          have hlt_lh : l < h := by show l.val < h.val; omega
          exact ⟨hlt_lh, Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))⟩
        · exfalso
          apply h1
          have hlt : l.val < h.val := h2.1
          have he1 : e.1 = l := congrArg Prod.fst h2.2
          have he2 : e.2 = h := congrArg Prod.snd h2.2
          refine ⟨by rw [he1], ?_, by rw [he2]⟩
          rw [he1, he2]
          omega
        · simp [h1, h2]
      · simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations, ite_eq_right hs, Finset.mem_biUnion, Finset.mem_Ioo,
          Finset.mem_image] at hF
        obtain ⟨m, hm, ⟨F₁, F₂⟩, hF12, rfl⟩ := hF
        obtain ⟨hlm, hmh⟩ := hm
        obtain ⟨hF₁, hF₂⟩ := Finset.mem_product.mp hF12
        have hv1 := ih l m (le_of_lt hlm) F₁ hF₁
        have hv2 := ih m h (le_of_lt hmh) F₂ hF₂
        have hI1 : DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval l m ⊆ DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval l h := by
          intro x hx
          have hx' := Finset.mem_Icc.mp hx
          exact Finset.mem_Icc.mpr ⟨hx'.1, le_trans hx'.2 (le_of_lt hmh)⟩
        have hI2 : DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval m h ⊆ DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval l h := by
          intro x hx
          have hx' := Finset.mem_Icc.mp hx
          exact Finset.mem_Icc.mpr ⟨le_trans (le_of_lt hlm) hx'.1, hx'.2⟩
        have hrootMem : ({l, m, h} : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle) ∈ DiskCovering.N27.Lower.Classification.OneDeepPolygon.allTriangles := by
          rw [DiskCovering.N27.Lower.Classification.OneDeepPolygon.mem_allTriangles]
          have hne1 : l ≠ m := ne_of_lt hlm
          have hne2 : l ≠ h := ne_of_lt (lt_trans hlm hmh)
          have hne3 : m ≠ h := ne_of_lt hmh
          simp [Finset.card_insert_of_notMem, hne1, hne2, hne3]
        have hrootSub : ({l, m, h} : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle) ⊆ DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval l h := by
          intro x hx
          have hlm' : l.val < m.val := hlm
          have hmh' : m.val < h.val := hmh
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;>
            exact Finset.mem_Icc.mpr ⟨Fin.le_def.mpr (by omega), Fin.le_def.mpr (by omega)⟩
        have hnot3a := DiskCovering.N27.Lower.Classification.OneDeepPolygon.splitRootOutside_decided l m h hlm hmh
        have hnot : ({l, m, h} : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle) ∉ F₁ ∪ F₂ := by
          intro hm
          rcases Finset.mem_union.mp hm with hm | hm
          · exact hnot3a.1 (hv1.1 _ hm).2
          · exact hnot3a.2 (hv2.1 _ hm).2
        have hdis : Disjoint F₁ F₂ := by
          apply Finset.disjoint_left.mpr
          intro f hf₁ hf₂
          have h3b := (Finset.checkAll_eq_true _ _).mp
            (DiskCovering.N27.Lower.Classification.OneDeepPolygon.splitDisjoint_decided l m h hlm hmh) f (hv1.1 f hf₁).1
          exact of_decide_eq_true h3b ⟨(hv1.1 f hf₁).2, (hv2.1 f hf₂).2⟩
        refine ⟨?_, ?_, ?_⟩
        · intro f hf
          rcases Finset.mem_insert.mp hf with rfl | hf
          · exact ⟨hrootMem, hrootSub⟩
          · rcases Finset.mem_union.mp hf with hf | hf
            · exact ⟨(hv1.1 f hf).1, (hv1.1 f hf).2.trans hI1⟩
            · exact ⟨(hv2.1 f hf).1, (hv2.1 f hf).2.trans hI2⟩
        · intro f hf g hg
          rcases Finset.mem_insert.mp hf with rfl | hf <;>
            rcases Finset.mem_insert.mp hg with rfl | hg
          · exact compatible_root_self hlm hmh
          · rcases Finset.mem_union.mp hg with hg | hg
            · exact compatible_root_left hlm hmh (hv1.1 g hg).2
            · exact compatible_root_right hlm hmh (hv2.1 g hg).2
          · rcases Finset.mem_union.mp hf with hf | hf
            · exact compatible_symm (compatible_root_left hlm hmh (hv1.1 f hf).2)
            · exact compatible_symm (compatible_root_right hlm hmh (hv2.1 f hf).2)
          · rcases Finset.mem_union.mp hf with hf | hf <;>
              rcases Finset.mem_union.mp hg with hg | hg
            · exact hv1.2.1 f hf g hg
            · exact compatible_left_right (hv1.1 f hf).2 (hv2.1 g hg).2
            · exact compatible_symm (compatible_left_right (hv1.1 g hg).2 (hv2.1 f hf).2)
            · exact hv2.2.1 f hf g hg
        · intro e
          simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary, Finset.sum_insert hnot, Finset.sum_union hdis]
          change DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangleBoundary {l, m, h} e +
              (DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary F₁ e + DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary F₂ e) = _
          rw [hv1.2.2 e, hv2.2.2 e, ← add_assoc]
          exact (DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary_decided.2.1 l m h hlm hmh e).symm

private def flipVertex (m : ℕ) (hm : m ≤ 12) (v : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex) :
    DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex :=
  ⟨m - v.val, by have := v.isLt; omega⟩

private theorem flipVertex_flip (m : ℕ) (hm : m ≤ 12) {v : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex}
    (hv : v.val ≤ m) : flipVertex m hm (flipVertex m hm v) = v := by
  apply Fin.ext
  dsimp [flipVertex]
  omega

private theorem flipVertex_lt_iff (m : ℕ) (hm : m ≤ 12) {v w : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex}
    (hv : v.val ≤ m) (hw : w.val ≤ m) :
    flipVertex m hm v < flipVertex m hm w ↔ w < v := by
  simp only [flipVertex, Fin.lt_def]
  omega

private theorem mem_triangulations_flip (m : ℕ) (hm : m ≤ 12)
    (F : Finset DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle)
    (hF : F ∈ DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations 12 0 ⟨m, by omega⟩) :
    F.image (Finset.image (flipVertex m hm)) ∈
      DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations 12 0 ⟨m, by omega⟩ := by
  classical
  let mV : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex := ⟨m, by omega⟩
  have hvalid := valid_of_mem_triangulations 12 0 mV (by simp [mV]) F hF
  have hinj : Set.InjOn (flipVertex m hm) (DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval 0 mV) := by
    intro v hv w hw he
    have hv' : v.val ≤ m := (Finset.mem_Icc.mp hv).2
    have hw' : w.val ≤ m := (Finset.mem_Icc.mp hw).2
    have hev : m - v.val = m - w.val := congrArg Fin.val he
    exact Fin.ext (by omega)
  let F' : Finset DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle := F.image (Finset.image (flipVertex m hm))
  have hF'elem : ∀ f' ∈ F', f' ∈ DiskCovering.N27.Lower.Classification.OneDeepPolygon.allTriangles ∧
      f' ⊆ DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval 0 mV := by
    intro f' hf'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
    have hsub := (hvalid.1 f hf).2
    refine ⟨?_, ?_⟩
    · rw [DiskCovering.N27.Lower.Classification.OneDeepPolygon.mem_allTriangles,
        Finset.card_image_of_injOn (hinj.mono hsub)]
      exact (DiskCovering.N27.Lower.Classification.OneDeepPolygon.mem_allTriangles f).mp (hvalid.1 f hf).1
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Icc.mpr ⟨Fin.zero_le _, by show m - u.val ≤ m; omega⟩
  let rev (e : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Edge) : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Edge :=
    (flipVertex m hm e.2, flipVertex m hm e.1)
  have hedge_flip (f : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Triangle) (hf : f ⊆ DiskCovering.N27.Lower.Classification.OneDeepPolygon.interval 0 mV)
      (e : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Edge) :
      e ∈ DiskCovering.N27.Lower.Classification.OneDeepPolygon.edges (f.image (flipVertex m hm)) ↔
        e.1.val ≤ m ∧ e.2.val ≤ m ∧ rev e ∈ DiskCovering.N27.Lower.Classification.OneDeepPolygon.edges f := by
    simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.edges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, rev]
    constructor
    · rintro ⟨hlt, ⟨u, hu, huEq⟩, ⟨v, hv, hvEq⟩⟩
      have hu' : u.val ≤ m := (Finset.mem_Icc.mp (hf hu)).2
      have hv' : v.val ≤ m := (Finset.mem_Icc.mp (hf hv)).2
      have he1 : e.1.val ≤ m := by rw [← huEq]; dsimp [flipVertex]; omega
      have he2 : e.2.val ≤ m := by rw [← hvEq]; dsimp [flipVertex]; omega
      have hflip1 : flipVertex m hm e.1 = u := by rw [← huEq]; exact flipVertex_flip m hm hu'
      have hflip2 : flipVertex m hm e.2 = v := by rw [← hvEq]; exact flipVertex_flip m hm hv'
      refine ⟨he1, he2, (flipVertex_lt_iff m hm he2 he1).mpr hlt, ?_, ?_⟩
      · rw [hflip2]; exact hv
      · rw [hflip1]; exact hu
    · rintro ⟨he1, he2, hlt, hmem2, hmem1⟩
      refine ⟨?_, ⟨_, hmem1, flipVertex_flip m hm he1⟩, ⟨_, hmem2, flipVertex_flip m hm he2⟩⟩
      have hlt' : m - e.2.val < m - e.1.val := hlt
      show e.1.val < e.2.val
      omega
  have hnc : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Noncrossing F' := by
    intro f' hf' g' hg' e he d hd hc
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hg'
    obtain ⟨he1, he2, heF⟩ := (hedge_flip f (hvalid.1 f hf).2 e).mp he
    obtain ⟨hd1, hd2, hdG⟩ := (hedge_flip g (hvalid.1 g hg).2 d).mp hd
    apply hvalid.2.1 f hf g hg (rev e) heF (rev d) hdG
    simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.Cross, Fin.lt_def, rev, flipVertex] at hc ⊢
    rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · right; exact ⟨by omega, by omega, by omega⟩
    · left; exact ⟨by omega, by omega, by omega⟩
  have hinjF : Set.InjOn (Finset.image (flipVertex m hm)) F := by
    intro f hf g hg hfg
    have he1 : (f.image (flipVertex m hm)).image (flipVertex m hm) = f := by
      ext u
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        rwa [flipVertex_flip m hm (Finset.mem_Icc.mp ((hvalid.1 f hf).2 hv)).2]
      · intro hu
        exact ⟨_, ⟨u, hu, rfl⟩, flipVertex_flip m hm (Finset.mem_Icc.mp ((hvalid.1 f hf).2 hu)).2⟩
    have he2 : (g.image (flipVertex m hm)).image (flipVertex m hm) = g := by
      ext u
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        rwa [flipVertex_flip m hm (Finset.mem_Icc.mp ((hvalid.1 g hg).2 hv)).2]
      · intro hu
        exact ⟨_, ⟨u, hu, rfl⟩, flipVertex_flip m hm (Finset.mem_Icc.mp ((hvalid.1 g hg).2 hu)).2⟩
    rw [← he1, hfg, he2]
  have hbound : ∀ e, DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary F' e = DiskCovering.N27.Lower.Classification.OneDeepPolygon.polygonBoundary 0 mV e := by
    intro e
    by_cases hi : DiskCovering.N27.Lower.Classification.OneDeepPolygon.InsideEdge 0 mV e
    · have he1 : e.1.val ≤ m := (Finset.mem_Icc.mp hi.2.1).2
      have he2 : e.2.val ≤ m := (Finset.mem_Icc.mp hi.2.2).2
      have hb : DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary F' e = DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary F (rev e) := by
        simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary, F']
        rw [Finset.sum_image hinjF]
        apply Finset.sum_congr rfl
        intro f hf
        simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangleBoundary, hedge_flip f (hvalid.1 f hf).2 e, he1, he2, true_and]
      rw [hb, hvalid.2.2 (rev e)]
      simp only [DiskCovering.N27.Lower.Classification.OneDeepPolygon.polygonBoundary]
      have hlt : e.1.val < e.2.val := hi.1
      have ha1 : (0 ≤ (rev e).1 ∧ (rev e).2.val = (rev e).1.val + 1 ∧ (rev e).2 ≤ mV) ↔
          (0 ≤ e.1 ∧ e.2.val = e.1.val + 1 ∧ e.2 ≤ mV) := by
        simp only [Fin.le_def, rev, flipVertex]
        dsimp [mV]
        omega
      have ha2 : (0 < mV ∧ rev e = (0, mV)) ↔ (0 < mV ∧ e = (0, mV)) := by
        simp only [Prod.ext_iff, Fin.ext_iff, Fin.lt_def, rev, flipVertex]
        dsimp [mV]
        omega
      have hite1 : (if 0 ≤ (rev e).1 ∧ (rev e).2.val = (rev e).1.val + 1 ∧ (rev e).2 ≤ mV
          then (1 : ZMod 2) else 0) =
          (if 0 ≤ e.1 ∧ e.2.val = e.1.val + 1 ∧ e.2 ≤ mV then 1 else 0) := by
        simp only [ha1]
      have hite2 : (if 0 < mV ∧ rev e = (0, mV) then (1 : ZMod 2) else 0) =
          (if 0 < mV ∧ e = (0, mV) then 1 else 0) := by
        simp only [ha2]
      rw [hite1, hite2]
    · rw [DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary_zero_outside (fun f' hf' => (hF'elem f' hf').2) hi,
        DiskCovering.N27.Lower.Classification.OneDeepPolygon.boundary_decided.1 0 mV e hi]
  exact DiskCovering.N27.Lower.Classification.OneDeepPolygon.triangulations_complete 12 0 mV F' (by simpa [mV] using hm)
    ⟨hF'elem, hnc, hbound⟩

private theorem for_point {n : ℕ} (e : Fin n ≃ Fin n)
    (hstep : ∀ i, e (finRotate n i) = finRotate n (e i)) (a : Fin n) (k : ℕ) :
    e (DiskCovering.N27.Lower.Classification.ShellArcData.point a k) = DiskCovering.N27.Lower.Classification.ShellArcData.point (e a) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [DiskCovering.N27.Lower.Classification.ShellArcData.point_succ, hstep, ih, DiskCovering.N27.Lower.Classification.ShellArcData.point_succ]

private theorem for_pos {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n) (e : Fin n ≃ Fin n)
    (hstep : ∀ i, e (finRotate n i) = finRotate n (e i)) (a b : Fin n) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position (e a) (e b) = DiskCovering.N27.Lower.Classification.ShellArcData.position a b := by
  have hn0 : 0 < n := by omega
  let k := DiskCovering.N27.Lower.Classification.ShellArcData.position a b
  have hk : k < n := Nat.mod_lt _ hn0
  have hpt : DiskCovering.N27.Lower.Classification.ShellArcData.point (e a) k = e b := by
    rw [← for_point e hstep a k]
    exact congrArg e (DiskCovering.N27.Lower.Classification.ShellArcData.point_position hn hn3 a b)
  calc
    DiskCovering.N27.Lower.Classification.ShellArcData.position (e a) (e b)
        = DiskCovering.N27.Lower.Classification.ShellArcData.position (e a) (DiskCovering.N27.Lower.Classification.ShellArcData.point (e a) k) := by rw [hpt]
    _ = k := DiskCovering.N27.Lower.Classification.ShellArcData.position_point hn (e a) ⟨k, hk⟩

private theorem back_point_step {n : ℕ} (e : Fin n ≃ Fin n)
    (hstep : ∀ i, e i = finRotate n (e (finRotate n i))) (d : ℕ) (x : Fin n) :
    DiskCovering.N27.Lower.Classification.ShellArcData.point (e (DiskCovering.N27.Lower.Classification.ShellArcData.point x d)) d = e x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
      rw [DiskCovering.N27.Lower.Classification.ShellArcData.point_succ, hstep x, ← ih (finRotate n x)]
      have hrot : DiskCovering.N27.Lower.Classification.ShellArcData.point (finRotate n x) d = DiskCovering.N27.Lower.Classification.ShellArcData.point x (d + 1) := by
        simp [DiskCovering.N27.Lower.Classification.ShellArcData.point, Function.iterate_succ_apply]
      rw [hrot, ← DiskCovering.N27.Lower.Classification.ShellArcData.point_succ]

private theorem back_point_sub {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n) (e : Fin n ≃ Fin n)
    (hstep : ∀ i, e i = finRotate n (e (finRotate n i)))
    (a b : Fin n) {k : ℕ} (hk : k ≤ DiskCovering.N27.Lower.Classification.ShellArcData.position a b) :
    DiskCovering.N27.Lower.Classification.ShellArcData.point (e b) (DiskCovering.N27.Lower.Classification.ShellArcData.position a b - k) =
      e (DiskCovering.N27.Lower.Classification.ShellArcData.point a k) := by
  have hb : DiskCovering.N27.Lower.Classification.ShellArcData.point (DiskCovering.N27.Lower.Classification.ShellArcData.point a k) (DiskCovering.N27.Lower.Classification.ShellArcData.position a b - k) = b := by
    rw [DiskCovering.N27.Lower.Classification.ShellArcData.point_add_sub a hk]
    exact DiskCovering.N27.Lower.Classification.ShellArcData.point_position hn hn3 a b
  have h := back_point_step e hstep (DiskCovering.N27.Lower.Classification.ShellArcData.position a b - k) (DiskCovering.N27.Lower.Classification.ShellArcData.point a k)
  simpa only [hb] using h

private theorem back_pos {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n) (e : Fin n ≃ Fin n)
    (hstep : ∀ i, e i = finRotate n (e (finRotate n i))) (a b : Fin n) :
    DiskCovering.N27.Lower.Classification.ShellArcData.position (e b) (e a) = DiskCovering.N27.Lower.Classification.ShellArcData.position a b := by
  have hn0 : 0 < n := by omega
  let L := DiskCovering.N27.Lower.Classification.ShellArcData.position a b
  have hL : L < n := Nat.mod_lt _ hn0
  have hpt : DiskCovering.N27.Lower.Classification.ShellArcData.point (e b) L = e a := by
    simpa only [Nat.sub_zero, DiskCovering.N27.Lower.Classification.ShellArcData.point_zero] using
      back_point_sub hn hn3 e hstep a b (Nat.zero_le L)
  calc
    DiskCovering.N27.Lower.Classification.ShellArcData.position (e b) (e a)
        = DiskCovering.N27.Lower.Classification.ShellArcData.position (e b) (DiskCovering.N27.Lower.Classification.ShellArcData.point (e b) L) := by rw [hpt]
    _ = L := DiskCovering.N27.Lower.Classification.ShellArcData.position_point hn (e b) ⟨L, hL⟩

private theorem back_between_iff {n : ℕ} (hn : n ≤ 12) (hn3 : 3 ≤ n) (e : Fin n ≃ Fin n)
    (hstep : ∀ i, e i = finRotate n (e (finRotate n i))) (a b w : Fin n) :
    DiskCovering.N27.Lower.Classification.ShellArcData.between (e b) (DiskCovering.N27.Lower.Classification.ShellArcData.position (e b) (e a)) (e w) ↔
      DiskCovering.N27.Lower.Classification.ShellArcData.between a (DiskCovering.N27.Lower.Classification.ShellArcData.position a b) w := by
  let L := DiskCovering.N27.Lower.Classification.ShellArcData.position a b
  have hL : DiskCovering.N27.Lower.Classification.ShellArcData.position (e b) (e a) = L := back_pos hn hn3 e hstep a b
  have hpt_a : DiskCovering.N27.Lower.Classification.ShellArcData.point a L = b := DiskCovering.N27.Lower.Classification.ShellArcData.point_position hn hn3 a b
  have hpt_eb : DiskCovering.N27.Lower.Classification.ShellArcData.point (e b) L = e a := by
    simpa only [Nat.sub_zero, DiskCovering.N27.Lower.Classification.ShellArcData.point_zero] using
      back_point_sub hn hn3 e hstep a b (Nat.zero_le L)
  have hverts : e w ∈ DiskCovering.N27.Lower.Classification.ShellArcData.vertices (e b) L ↔ w ∈ DiskCovering.N27.Lower.Classification.ShellArcData.vertices a L := by
    simp only [DiskCovering.N27.Lower.Classification.ShellArcData.vertices, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, hjw⟩
      have hj' : j ≤ L := by omega
      have hsub := back_point_sub hn hn3 e hstep a b hj'
      have hw : e (DiskCovering.N27.Lower.Classification.ShellArcData.point a (L - j)) = e w := by
        calc
          e (DiskCovering.N27.Lower.Classification.ShellArcData.point a (L - j))
              = DiskCovering.N27.Lower.Classification.ShellArcData.point (e b) (L - (L - j)) := by
                  exact (back_point_sub hn hn3 e hstep a b (Nat.sub_le _ _)).symm
          _ = DiskCovering.N27.Lower.Classification.ShellArcData.point (e b) j := by rw [Nat.sub_sub_self hj']
          _ = e w := hjw
      exact ⟨L - j, by omega, e.injective hw⟩
    · rintro ⟨k, hk, rfl⟩
      have hk' : k ≤ L := by omega
      exact ⟨L - k, by omega, back_point_sub hn hn3 e hstep a b hk'⟩
  have hmem_ew := DiskCovering.N27.Lower.Classification.ShellArcData.mem_vertices_iff hn hn3 (e b) ⟨L, Nat.mod_lt _ (by omega)⟩ (e w)
  have hmem_w := DiskCovering.N27.Lower.Classification.ShellArcData.mem_vertices_iff hn hn3 a ⟨L, Nat.mod_lt _ (by omega)⟩ w
  rw [hL]
  change (DiskCovering.N27.Lower.Classification.ShellArcData.between (e b) (⟨L, Nat.mod_lt _ (by omega)⟩ : Fin n).val (e w) ↔
    DiskCovering.N27.Lower.Classification.ShellArcData.between a (⟨L, Nat.mod_lt _ (by omega)⟩ : Fin n).val w)
  rw [hpt_eb] at hmem_ew
  rw [hpt_a] at hmem_w
  change e w ∈ DiskCovering.N27.Lower.Classification.ShellArcData.vertices (e b) L ↔ _ at hmem_ew
  change w ∈ DiskCovering.N27.Lower.Classification.ShellArcData.vertices a L ↔ _ at hmem_w
  have hewa : (e w = e a) ↔ w = a := e.injective.eq_iff
  have hewb : (e w = e b) ↔ w = b := e.injective.eq_iff
  by_cases hwa : w = a
  · subst w
    constructor <;> intro h
    · exact False.elim ((DiskCovering.N27.Lower.Classification.ShellArcData.between_ne_endpoints hn hn3 (e b) ⟨L, Nat.mod_lt _ (by omega)⟩ (e a) h).2 (by rw [hpt_eb]))
    · exact False.elim ((DiskCovering.N27.Lower.Classification.ShellArcData.between_ne_endpoints hn hn3 a ⟨L, Nat.mod_lt _ (by omega)⟩ a h).1 rfl)
  · by_cases hwb : w = b
    · subst w
      constructor <;> intro h
      · exact False.elim ((DiskCovering.N27.Lower.Classification.ShellArcData.between_ne_endpoints hn hn3 (e b) ⟨L, Nat.mod_lt _ (by omega)⟩ (e b) h).1 rfl)
      · exact False.elim ((DiskCovering.N27.Lower.Classification.ShellArcData.between_ne_endpoints hn hn3 a ⟨L, Nat.mod_lt _ (by omega)⟩ b h).2 (by rw [hpt_a]))
    · have hewa' : e w ≠ e a := e.injective.ne hwa
      have hewb' : e w ≠ e b := e.injective.ne hwb
      constructor <;> intro h
      · have hv : e w ∈ DiskCovering.N27.Lower.Classification.ShellArcData.vertices (e b) L := hmem_ew.mpr (Or.inr (Or.inr h))
        rcases hmem_w.mp (hverts.mp hv) with h1 | h1 | h1
        · exact absurd h1 hwa
        · exact absurd h1 hwb
        · exact h1
      · have hv : w ∈ DiskCovering.N27.Lower.Classification.ShellArcData.vertices a L := hmem_w.mpr (Or.inr (Or.inr h))
        rcases hmem_ew.mp (hverts.mpr hv) with h1 | h1 | h1
        · exact absurd h1 hewb'
        · exact absurd h1 hewa'
        · exact h1

private theorem transport_star {n : ℕ} (e : Fin n ≃ Fin n)
    (hgap : ∀ N : Finset (Fin n), ∀ a b : Fin n,
      DiskCovering.N27.Lower.Classification.OneDeepCentralData.InducedAdjacent (N.image e) (e a) (e b) ↔
        DiskCovering.N27.Lower.Classification.OneDeepCentralData.InducedAdjacent N a b)
    (N : Finset (Fin n)) :
    transport e (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.star N) =
      DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.star (N.image e) := by
  classical
  rw [DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.star_induced, DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.star_induced,
    transport, Finset.image_image]
  ext f
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨ab, hab, rfl⟩
    refine ⟨(e ab.1, e ab.2), (hgap N ab.1 ab.2).mpr hab, ?_⟩
    simp only [Finset.image_insert, Finset.image_singleton, extend_deep, extend_shell]
  · rintro ⟨pq, hpq, rfl⟩
    have hadj : DiskCovering.N27.Lower.Classification.OneDeepCentralData.InducedAdjacent N (e.symm pq.1) (e.symm pq.2) := by
      apply (hgap N _ _).mp
      simpa only [Equiv.apply_symm_apply] using hpq
    refine ⟨(e.symm pq.1, e.symm pq.2), hadj, ?_⟩
    simp only [Finset.image_insert, Finset.image_singleton, extend_deep, extend_shell,
      Equiv.apply_symm_apply]

theorem ring_mem {n : ℕ} (hn : n≤12) (hn3 : 3≤n) (_hc : check n hn=true)
    (e : Fin n ≃ Fin n)
    (hstep : ∀ i,e (finRotate n i)=finRotate n (e i) ∨
      e i=finRotate n (e (finRotate n i)))
    {T : Complex n} (hT : T∈DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all hn 4) :
    transport e T∈DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all hn 4 := by
  classical
  simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and] at hT
  obtain ⟨N, hNcard, hTN⟩ := hT
  obtain ⟨f, hf, rfl⟩ := mem_choices_func hn N hTN
  let N' : Finset (Fin n) := N.image e
  have hN'card : 4 ≤ N'.card := by
    rwa [Finset.card_image_of_injective _ e.injective]
  have htr_union : transport e (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.star N ∪
        (DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N).biUnion f) =
      transport e (DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.star N) ∪
        (DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N).biUnion (fun ab => transport e (f ab)) := by
    rw [transport, Finset.image_union]
    congr 1
    ext x
    simp only [transport, Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨g, ⟨ab, hab, hg⟩, rfl⟩; exact ⟨ab, hab, g, hg, rfl⟩
    · rintro ⟨ab, hab, g, hg, rfl⟩; exact ⟨g, ⟨ab, hab, hg⟩, rfl⟩
  rw [htr_union]
  rcases DiskCovering.N27.Lower.Classification.ShellCycleCoordinates.coherent hn3 e hstep with hfor | hback
  · have hopen (a b : Fin n) :
        DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc N' (e a) (e b) =
          (DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc N a b).image e := by
      ext v
      simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc, Finset.mem_filter, Finset.mem_image, N']
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hbw⟩
        refine ⟨w, ⟨hw, ?_⟩, rfl⟩
        simpa only [DiskCovering.N27.Lower.Classification.ShellArcData.between, for_pos hn hn3 e hfor] using hbw
      · rintro ⟨w, ⟨hw, hbw⟩, rfl⟩
        refine ⟨⟨w, hw, rfl⟩, ?_⟩
        simpa only [DiskCovering.N27.Lower.Classification.ShellArcData.between, for_pos hn hn3 e hfor] using hbw
    have hind : ∀ M : Finset (Fin n), ∀ a b : Fin n,
        DiskCovering.N27.Lower.Classification.OneDeepCentralData.InducedAdjacent (M.image e) (e a) (e b) ↔
          DiskCovering.N27.Lower.Classification.OneDeepCentralData.InducedAdjacent M a b := by
      intro M a b
      have hopenM : ∀ u v : Fin n,
          DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc (M.image e) (e u) (e v) =
            (DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc M u v).image e := by
        intro u v
        ext z
        simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hbw⟩
          exact ⟨w, ⟨hw, by simpa only [DiskCovering.N27.Lower.Classification.ShellArcData.between, for_pos hn hn3 e hfor] using hbw⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hbw⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, by simpa only [DiskCovering.N27.Lower.Classification.ShellArcData.between, for_pos hn hn3 e hfor] using hbw⟩
      simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralData.InducedAdjacent,
        e.injective.mem_finset_image, e.injective.ne_iff, hopenM, Finset.image_eq_empty]
    have hgapeq : DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N' =
        (DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N).image (fun ab => (e ab.1, e ab.2)) := by
      ext pq
      rcases pq with ⟨p, q⟩
      obtain ⟨a, rfl⟩ := e.surjective p
      obtain ⟨b, rfl⟩ := e.surjective q
      simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, N', e.injective.ne_iff,
        hopen, Finset.image_eq_empty, Prod.ext_iff, e.injective.eq_iff]
      constructor
      · rintro ⟨⟨w₁, hw₁, hw₁e⟩, ⟨w₂, hw₂, hw₂e⟩, hne, hemp⟩
        rw [hw₁e] at hw₁
        rw [hw₂e] at hw₂
        exact ⟨(a, b), ⟨hw₁, hw₂, hne, hemp⟩, rfl, rfl⟩
      · rintro ⟨⟨a', b'⟩, ⟨ha', hb', hne, hemp⟩, hae, hbe⟩
        rw [← hae, ← hbe]
        exact ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, hne, hemp⟩
    let f' : Fin n × Fin n → Complex n := fun pq => transport e (f (e.symm pq.1, e.symm pq.2))
    have hbi : (DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N).biUnion (fun ab => transport e (f ab)) =
        (DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N').biUnion f' := by
      ext x
      simp only [Finset.mem_biUnion, hgapeq, Finset.mem_image, f']
      constructor
      · rintro ⟨ab, hab, hx⟩
        exact ⟨(e ab.1, e ab.2), ⟨ab, hab, rfl⟩, by simpa only [Equiv.symm_apply_apply] using hx⟩
      · rintro ⟨pq, ⟨ab, hab, rfl⟩, hx⟩
        exact ⟨ab, hab, by simpa only [Equiv.symm_apply_apply] using hx⟩
    rw [transport_star e hind N, hbi]
    refine DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all_complete hn 4 N' hN'card f' ?_
    intro pq hpq
    rw [hgapeq, Finset.mem_image] at hpq
    obtain ⟨ab, hab, rfl⟩ := hpq
    have hfab := hf ab hab
    simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonChoices, Finset.mem_image] at hfab ⊢
    obtain ⟨F, hF, hFeq⟩ := hfab
    refine ⟨F, ?_, ?_⟩
    · have hht : DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.height hn (DiskCovering.N27.Lower.Classification.ShellArcData.endpoint (e ab.1) (e ab.2)) =
          DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.height hn (DiskCovering.N27.Lower.Classification.ShellArcData.endpoint ab.1 ab.2) := by
        apply Fin.ext
        exact for_pos hn hn3 e hfor ab.1 ab.2
      simpa only [hht] using hF
    · simp only [f', Equiv.symm_apply_apply, Prod.mk.eta]
      rw [← hFeq, transport, DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonImage,
        DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonImage, Finset.image_image]
      apply Finset.image_congr
      intro face _
      simp only [Function.comp_apply, Finset.image_image]
      apply Finset.image_congr
      intro i _
      simp only [Function.comp_apply, DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonMap, extend_shell,
        for_point e hfor]
  · have hopen_back : ∀ M : Finset (Fin n), ∀ a b : Fin n,
        DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc (M.image e) (e b) (e a) =
          (DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc M a b).image e := by
      intro M a b
      ext v
      simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralData.openArc, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hbw⟩
        exact ⟨w, ⟨hw, (back_between_iff hn hn3 e hback a b w).mp hbw⟩, rfl⟩
      · rintro ⟨w, ⟨hw, hbw⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, (back_between_iff hn hn3 e hback a b w).mpr hbw⟩
    have hind : ∀ M : Finset (Fin n), ∀ a b : Fin n,
        DiskCovering.N27.Lower.Classification.OneDeepCentralData.InducedAdjacent (M.image e) (e a) (e b) ↔
          DiskCovering.N27.Lower.Classification.OneDeepCentralData.InducedAdjacent M a b := by
      intro M a b
      simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralData.InducedAdjacent, e.injective.mem_finset_image,
        e.injective.ne_iff]
      have h1 := congrArg (· = ∅) (hopen_back M b a)
      have h2 := congrArg (· = ∅) (hopen_back M a b)
      simp only [Finset.image_eq_empty] at h1 h2
      rw [h1, h2, or_comm]
    have hgapeq : DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N' =
        (DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N).image (fun ab => (e ab.2, e ab.1)) := by
      ext pq
      simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_image, N']
      constructor
      · rintro ⟨hp, hq, hne, hemp⟩
        obtain ⟨b, hb, hbe⟩ := hp
        obtain ⟨a, ha, hae⟩ := hq
        rw [← hbe, ← hae] at hne hemp
        refine ⟨(a, b), ⟨ha, hb, fun h => hne (congrArg e h.symm), ?_⟩, Prod.ext hbe hae⟩
        have h1 := hopen_back N a b
        rw [hemp] at h1
        exact Finset.image_eq_empty.mp h1.symm
      · rintro ⟨⟨a, b⟩, ⟨ha, hb, hne, hemp⟩, rfl⟩
        refine ⟨⟨b, hb, rfl⟩, ⟨a, ha, rfl⟩, e.injective.ne hne.symm, ?_⟩
        rw [hopen_back N a b, hemp, Finset.image_empty]
    let f' : Fin n × Fin n → Complex n := fun pq => transport e (f (e.symm pq.2, e.symm pq.1))
    have hbi : (DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N).biUnion (fun ab => transport e (f ab)) =
        (DiskCovering.N27.Lower.Classification.OneDeepCentralData.gaps N').biUnion f' := by
      ext x
      simp only [Finset.mem_biUnion, hgapeq, Finset.mem_image, f']
      constructor
      · rintro ⟨ab, hab, hx⟩
        exact ⟨(e ab.2, e ab.1), ⟨ab, hab, rfl⟩, by simpa only [Equiv.symm_apply_apply] using hx⟩
      · rintro ⟨pq, ⟨ab, hab, rfl⟩, hx⟩
        exact ⟨ab, hab, by simpa only [Equiv.symm_apply_apply] using hx⟩
    rw [transport_star e hind N, hbi]
    refine DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all_complete hn 4 N' hN'card f' ?_
    intro pq hpq
    rw [hgapeq, Finset.mem_image] at hpq
    obtain ⟨ab, hab, rfl⟩ := hpq
    have hfab := hf ab hab
    simp only [DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonChoices, Finset.mem_image] at hfab ⊢
    obtain ⟨F, hF, hFeq⟩ := hfab
    let m : ℕ := DiskCovering.N27.Lower.Classification.ShellArcData.position ab.1 ab.2
    have hm : m ≤ 12 := by
      have : m < n := Nat.mod_lt _ (by omega)
      omega
    have hmV : (⟨m, by omega⟩ : DiskCovering.N27.Lower.Classification.OneDeepPolygon.Vertex) =
        DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.height hn (DiskCovering.N27.Lower.Classification.ShellArcData.endpoint ab.1 ab.2) := rfl
    have hht : DiskCovering.N27.Lower.Classification.OneDeepArcCoordinates.height hn (DiskCovering.N27.Lower.Classification.ShellArcData.endpoint (e ab.2) (e ab.1)) =
        ⟨m, by omega⟩ := by
      apply Fin.ext
      exact back_pos hn hn3 e hback ab.1 ab.2
    have hF' := mem_triangulations_flip m hm F (hmV ▸ hF)
    have hvalid := valid_of_mem_triangulations 12 0 ⟨m, by omega⟩
      (by simp) F (hmV ▸ hF)
    refine ⟨F.image (Finset.image (flipVertex m hm)), ?_, ?_⟩
    · simpa only [hht] using hF'
    · simp only [f', Equiv.symm_apply_apply, Prod.mk.eta]
      rw [← hFeq, transport, DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonImage,
        DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonImage, Finset.image_image, Finset.image_image]
      apply Finset.image_congr
      intro face hface
      have hsub := (hvalid.1 face hface).2
      simp only [Function.comp_apply, Finset.image_image]
      apply Finset.image_congr
      intro i hi
      have him : i.val ≤ m := (Finset.mem_Icc.mp (hsub hi)).2
      simp only [Function.comp_apply, DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.polygonMap, extend_shell, flipVertex]
      exact congrArg DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.shellLabel
        (back_point_sub hn hn3 e hback ab.1 ab.2 him)

theorem inverse_steps {n : ℕ} (hn : 3≤n) (e : Fin n ≃ Fin n)
    (hstep : ∀ i,e (finRotate n i)=finRotate n (e i) ∨
      e i=finRotate n (e (finRotate n i))) (i : Fin n) :
    e.symm (finRotate n i)=finRotate n (e.symm i) ∨
      e.symm i=finRotate n (e.symm (finRotate n i)) := by
  rcases coherent hn e hstep with hfor | hback
  · left
    apply e.injective
    rw [hfor,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · right
    apply e.injective
    have h := hback (e.symm (finRotate n i))
    rw [Equiv.apply_symm_apply] at h
    apply (finRotate n).injective
    rw [Equiv.apply_symm_apply]
    exact h

theorem ring_mem_equiv {k n : ℕ} (hk : k≤12) (hn : n≤12)
    (hn3 : 3≤n) (hkn : k=n) (hc : check k hk=true)
    (e : Fin k ≃ Fin n)
    (hstep : ∀ i,e (finRotate k i)=finRotate n (e i) ∨
      e i=finRotate n (e (finRotate k i)))
    {T : Complex n} (hT : T∈DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all hn 4) :
    transport e.symm T∈DiskCovering.N27.Lower.Classification.OneDeepCentralGenerator.all hk 4 := by
  subst n
  exact ring_mem hk hn3 hc e.symm (inverse_steps hn3 e hstep) hT

end DiskCovering.N27.Lower.Classification.OneDeepCentralReindex
