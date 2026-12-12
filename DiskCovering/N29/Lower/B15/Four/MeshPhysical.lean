module

public import DiskCovering.N29.Lower.B15.Four.Mesh96

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim tripleArea)

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

theorem physical {u v w roof : ℤ} (ok : accepts u v w roof=true) {s : ℝ} (sp : 0<s)
    (unit : s*r≤1) (M : CappedMinimum 29 n r d) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) {g : Finset (Fin n)} (gm : g∈D.labels.1)
    {i j k : Fin n} (im : i∈g) (jm : j∈g) (km : k∈g) (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g+(u:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i/100+
      (v:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g j/100+(w:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g k/100≤(roof:ℝ)/10^9 := by
  apply charged_of u v w ((roof:ℝ)/10^9) _ sp unit M T pos gm im jm km ij ik jk
  intro a b c ha hb hc sum
  have paid:=sound ok ha.1 hb.1 hc.1 sum
  dsimp only [term,f] at paid ⊢
  linarith only [paid]

/-- Use the original 96-grid cap on its actually occurring joint role. -/
theorem sharpened (p : Fin 7) {s : ℝ} (sp : 0<s) (unit : s*r≤1) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {g : Finset (Fin n)}
    (gm : g∈D.labels.1) {i j k : Fin n} (im : i∈g) (jm : j∈g) (km : k∈g)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    let w:=roles.get p
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d g+(w.1:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g i/100+
      (w.2.1:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g j/100+(w.2.2.1:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g k/100≤(w.2.2.2:ℝ)/640000000 := by
  by_cases h : p=3
  · subst p
    have checked:=physical first_check sp unit M T pos gm im jm km ij ik jk
    have role : roles.get 3 = (0, 15, 75, 1545880159) := by decide +kernel
    dsimp only
    rw [role]
    norm_num [firstCap] at checked ⊢
    linarith only [checked]
  · exact charged p sp unit M T pos gm im jm km ij ik jk

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh
