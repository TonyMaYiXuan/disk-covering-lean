module

public import DiskCovering.N22.Lower.Certificates.ArcCatalog
meta import DiskCovering.N22.Lower.Certificates.ArcCatalog

@[expose] public section

/-! The finite gate selection and the real closed-cell cover are kept
separate. Selecting a row never asserts that a geometric normal form exists.
Once actual faces, actual endpoints and their original arc blocks are given,
the consumers below need no free simplex or analytic phase hypotheses. -/

namespace DiskCovering.N22.Lower.Certificates.ArcSelections

open DiskCovering.N22.Lower.Certificates.ActualNetworkTransport DiskCovering.N22.Lower.Certificates.ArcCertificateTransport

universe u

private def casesFast {n : Nat} {motive : Fin (n+1) → Sort u}
    (zero : motive 0) (succ : (i : Fin n) → motive i.succ) (i : Fin (n+1)) : motive i :=
  if h : i.val = 0 then (show (0 : Fin (n+1)) = i from Fin.ext h.symm) ▸ zero
  else
    let j : Fin n := ⟨i.val - 1, by have hi := i.isLt; omega⟩
    (show j.succ = i from Fin.ext (by dsimp [j]; omega)) ▸ succ j

@[local csimp] private theorem cases_eq_fast : @Fin.cases = @casesFast := by
  funext n motive zero succ i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => rfl

def get (c : DiskCovering.N22.Lower.Certificates.Catalog.Case) : Scheme (DiskCovering.N22.Lower.Certificates.Catalog.get c) := by
  cases c with
  | d1Distinct i =>
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct0 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct1 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct2 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct3 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct4 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct5 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct6 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct7 (fun i => ?_) i
      exact Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct8 (fun i => Fin.elim0 i) i
  | d1Repeated i =>
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated0 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated1 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated2 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated3 (fun i => ?_) i
      exact Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated4 (fun i => Fin.elim0 i) i
  | d3Defect i =>
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect0 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect1 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect2 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect3 (fun i => ?_) i
      exact Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect4 (fun i => Fin.elim0 i) i
  | d3EarFan => exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3EarFan
  | d3TwoFans i =>
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans1Cell0 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell0 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell1 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell0 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell1 (fun i => ?_) i
      refine Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell2 (fun i => ?_) i
      exact Fin.cases DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell3 (fun i => Fin.elim0 i) i

theorem get_checked (c : DiskCovering.N22.Lower.Certificates.Catalog.Case) : check (get c)=true := by
  cases c with
  | d1Distinct i =>
      fin_cases i
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct0_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct1_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct2_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct3_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct4_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct5_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct6_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct7_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Distinct8_checked
  | d1Repeated i =>
      fin_cases i
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated0_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated1_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated2_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated3_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d1Repeated4_checked
  | d3Defect i =>
      fin_cases i
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect0_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect1_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect2_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect3_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3Defect4_checked
  | d3EarFan => exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3EarFan_checked
  | d3TwoFans i =>
      fin_cases i
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans1Cell0_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell0_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell1_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell0_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell1_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell2_checked
      · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell3_checked

theorem d1Distinct_box (row : Fin 9) : (get (.d1Distinct row)).box=[] := by
  fin_cases row <;> rfl

theorem d1Repeated_box (row : Fin 5) : (get (.d1Repeated row)).box=[] := by
  fin_cases row <;> rfl

theorem d3Defect_box (row : Fin 5) : (get (.d3Defect row)).box=[] := by
  fin_cases row <;> rfl

noncomputable section

theorem d1Distinct_excludes {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover} (row : Fin 9)
    (A : ActualData D (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)))
    (L : Layout D.B (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).coordinates
      (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Distinct row)).pins)
    (hL : incidenceCheck A (get (.d1Distinct row)) L=true) : False :=
  excludes_empty_cell A (get (.d1Distinct row)) L (get_checked _)
    hL (d1Distinct_box row)

theorem d1Repeated_excludes {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover} (row : Fin 5)
    (A : ActualData D (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)))
    (L : Layout D.B (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).coordinates
      (DiskCovering.N22.Lower.Certificates.Catalog.get (.d1Repeated row)).pins)
    (hL : incidenceCheck A (get (.d1Repeated row)) L=true) : False :=
  excludes_empty_cell A (get (.d1Repeated row)) L (get_checked _)
    hL (d1Repeated_box row)

theorem d3Defect_excludes {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover} (row : Fin 5)
    (A : ActualData D (DiskCovering.N22.Lower.Certificates.Catalog.get (.d3Defect row)))
    (L : Layout D.B (DiskCovering.N22.Lower.Certificates.Catalog.get (.d3Defect row)).coordinates
      (DiskCovering.N22.Lower.Certificates.Catalog.get (.d3Defect row)).pins)
    (hL : incidenceCheck A (get (.d3Defect row)) L=true) : False :=
  excludes_empty_cell A (get (.d3Defect row)) L (get_checked _)
    hL (d3Defect_box row)

-- Expose the fixed Fin sizes so the finite quantifiers have decidable instances.
private theorem twoFans2_labels :
    (∀ f j,DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans2Cell1.face.face f j=
      DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans2Cell0.face.face f j) ∧
    (∀ e,DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans2Cell1.face.boundary e=
      DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans2Cell0.face.boundary e) := by
  change (∀ (f : Fin 20) (j : Fin 3),DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell1.faceTransport.face f j=
      DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell0.faceTransport.face f j) ∧
    (∀ e : Fin 22,DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell1.faceTransport.boundary e=
      DiskCovering.N22.Lower.Certificates.D3TwoFans2Cell0.faceTransport.boundary e)
  native_decide

private theorem twoFans3_labels1 :
    (∀ f j,DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell1.face.face f j=
      DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0.face.face f j) ∧
    (∀ e,DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell1.face.boundary e=
      DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0.face.boundary e) := by
  change (∀ (f : Fin 20) (j : Fin 3),DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell1.faceTransport.face f j=
      DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0.faceTransport.face f j) ∧
    (∀ e : Fin 22,DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell1.faceTransport.boundary e=
      DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0.faceTransport.boundary e)
  native_decide

private theorem twoFans3_labels2 :
    (∀ f j,DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell2.face.face f j=
      DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0.face.face f j) ∧
    (∀ e,DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell2.face.boundary e=
      DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0.face.boundary e) := by
  change (∀ (f : Fin 20) (j : Fin 3),DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell2.faceTransport.face f j=
      DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0.faceTransport.face f j) ∧
    (∀ e : Fin 22,DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell2.faceTransport.boundary e=
      DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0.faceTransport.boundary e)
  native_decide

private theorem twoFans3_labels3 :
    (∀ f j,DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell3.face.face f j=
      DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0.face.face f j) ∧
    (∀ e,DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell3.face.boundary e=
      DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0.face.boundary e) := by
  change (∀ (f : Fin 20) (j : Fin 3),DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell3.faceTransport.face f j=
      DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0.faceTransport.face f j) ∧
    (∀ e : Fin 22,DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell3.faceTransport.boundary e=
      DiskCovering.N22.Lower.Certificates.D3TwoFans3Cell0.faceTransport.boundary e)
  native_decide

/-- Changing the closed angle cell keeps every actual site, face and pin.
Only the numerical energy weights and Gram certificate change. -/
def twoFans2Cell1Data {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover}
    (A : ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans2Cell0) :
    ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans2Cell1 where
  site := A.site
  face := A.face
  pin := A.pin
  face_mem := by
    intro f j
    rw [twoFans2_labels.1 f j]
    exact A.face_mem f j
  endpoint := by
    intro e
    rw [twoFans2_labels.2 e]
    exact A.endpoint e

def twoFans3Cell1Data {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover}
    (A : ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0) :
    ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell1 where
  site := A.site
  face := A.face
  pin := A.pin
  face_mem := by
    intro f j
    rw [twoFans3_labels1.1 f j]
    exact A.face_mem f j
  endpoint := by
    intro e
    rw [twoFans3_labels1.2 e]
    exact A.endpoint e

def twoFans3Cell2Data {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover}
    (A : ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0) :
    ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell2 where
  site := A.site
  face := A.face
  pin := A.pin
  face_mem := by
    intro f j
    rw [twoFans3_labels2.1 f j]
    exact A.face_mem f j
  endpoint := by
    intro e
    rw [twoFans3_labels2.2 e]
    exact A.endpoint e

def twoFans3Cell3Data {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover}
    (A : ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0) :
    ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell3 where
  site := A.site
  face := A.face
  pin := A.pin
  face_mem := by
    intro f j
    rw [twoFans3_labels3.1 f j]
    exact A.face_mem f j
  endpoint := by
    intro e
    rw [twoFans3_labels3.2 e]
    exact A.endpoint e

private theorem blockArc_two_upper {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover}
    {T : CheckedInterface} (A : ActualData D T) (S : Scheme T)
    (L : Layout D.B T.coordinates T.pins)
    (hL : incidenceCheck A S L=true) (hcount : ∀ i,S.capCount i≤2) :
    ∀ i,0≤blockArc L i ∧ blockArc L i≤2*(DiskCovering.N22.Lower.Classification.boundaryArcCap : ℝ) := by
  intro i
  refine ⟨blockArc_nonneg (D:=D) L i,?_⟩
  have h := blockArc_upper A S L hL i
  have hc : (S.capCount i : ℝ)≤2 := by exact_mod_cast hcount i
  have hA : (0:ℝ)≤(DiskCovering.N22.Lower.Classification.boundaryArcCap : ℝ) := by
    norm_num [DiskCovering.N22.Lower.Classification.boundaryArcCap]
  nlinarith

theorem twoFans1_excludes {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover}
    (A : ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans1Cell0) (L : Layout D.B 16 16)
    (hL : incidenceCheck A DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans1Cell0 L=true) : False :=
  DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans1Cell0_excludes A L hL

/-- Both closed cells, including their common boundary, are consumed from
one and the same physical retained network and original arc partition. -/
theorem twoFans2_excludes {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover}
    (A : ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans2Cell0) (L : Layout D.B 16 16)
    (hL : incidenceCheck A DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell0 L=true) : False := by
  have hcount : ∀ i,DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell0.capCount i≤2 := by native_decide
  have hb := blockArc_two_upper A DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell0 L hL hcount
  obtain ⟨cell,hcell,hsat⟩ := DiskCovering.N22.Lower.Certificates.AngleCells.twoFanCells_cover 2 (Or.inr (Or.inl rfl))
    (DiskCovering.N22.Lower.Classification.boundaryArcCap : ℝ) (blockArc L) hb
  rw [DiskCovering.N22.Lower.Certificates.AngleCells.distance_two_binding] at hcell
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hcell
  rcases hcell with rfl | rfl
  · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell0_excludes A L hL hsat
  · have hL' : incidenceCheck (twoFans2Cell1Data A) DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell1 L=true := hL
    exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans2Cell1_excludes (twoFans2Cell1Data A) L hL' hsat

theorem twoFans3_excludes {D : DiskCovering.N22.Lower.Classification.StrictVoronoiCover}
    (A : ActualData D DiskCovering.N22.Lower.Certificates.Catalog.d3TwoFans3Cell0) (L : Layout D.B 16 16)
    (hL : incidenceCheck A DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell0 L=true) : False := by
  have hcount : ∀ i,DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell0.capCount i≤2 := by native_decide
  have hb := blockArc_two_upper A DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell0 L hL hcount
  obtain ⟨cell,hcell,hsat⟩ := DiskCovering.N22.Lower.Certificates.AngleCells.twoFanCells_cover 3 (Or.inr (Or.inr rfl))
    (DiskCovering.N22.Lower.Classification.boundaryArcCap : ℝ) (blockArc L) hb
  rw [DiskCovering.N22.Lower.Certificates.AngleCells.distance_three_binding] at hcell
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hcell
  rcases hcell with rfl | rfl | rfl | rfl
  · exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell0_excludes A L hL hsat
  · have hL' : incidenceCheck (twoFans3Cell1Data A) DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell1 L=true := hL
    exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell1_excludes (twoFans3Cell1Data A) L hL' hsat
  · have hL' : incidenceCheck (twoFans3Cell2Data A) DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell2 L=true := hL
    exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell2_excludes (twoFans3Cell2Data A) L hL' hsat
  · have hL' : incidenceCheck (twoFans3Cell3Data A) DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell3 L=true := hL
    exact DiskCovering.N22.Lower.Certificates.ArcCatalog.d3TwoFans3Cell3_excludes (twoFans3Cell3Data A) L hL' hsat

end
end DiskCovering.N22.Lower.Certificates.ArcSelections
