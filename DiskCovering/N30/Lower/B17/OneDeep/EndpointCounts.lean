module

public import DiskCovering.N30.Lower.B17.OneDeep.WindowResponse

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.GroupWindow
open Root (radius)
open DiskCovering.Geometry.Basic (length sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B17.OneDeep.EdgeGroups DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)
variable {Q : Finset (Fin D.m)} (P : Data D.center Q) (z : Fin D.m)

def share (o : Fin D.B) (i : Fin P.size) : ℕ:=
  if P.vertex i∈neighbors D.center z then legs D P o i else 0

/-- Summing the original neighbor ends of this owner's SSO faces counts each
NN twice and each mixed edge once. -/
theorem ends_by_owner (o : Fin D.B) :
    (∑ i,share D P z o i)=2*group D P z o .neighbors+group D P z o .mixed:=by
  let pin (i : Fin P.size):ℕ:=if owner D P i=o then 1 else 0
  let neigh (i : Fin P.size):=near D P z i
  let prev:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P
  let rot:=finRotate P.size
  have cancel (i : Fin P.size) : prev (rot i)=i:=rot.symm_apply_apply i
  have expand (i : Fin P.size) : share D P z o i=neigh i*pin i+neigh i*pin (prev i):=by
    by_cases h : P.vertex i∈neighbors D.center z <;> simp [share,neigh,near,pin,prev,legs,h]
  have shift : (∑ i,neigh i*pin (prev i))=∑ i,neigh (rot i)*pin i:=by
    have eq:=Equiv.sum_comp rot (fun i=>neigh i*pin (prev i))
    simpa only [cancel] using eq.symm
  have group_form (c : Kind) :
      group D P z o c=∑ i,pin i*flag D P z c i:=by
    simp only [group,B16.OneDeep.edges,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : owner D P i=o <;> simp [pin,e]
  simp only [expand,Finset.sum_add_distrib,shift,group_form,Finset.mul_sum]
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h:=DiskCovering.N30.Lower.B17.OneDeep.EdgeGroups.ends D P z i
  change neigh i*pin i+neigh (rot i)*pin i=2*(pin i*flag D P z .neighbors i)+pin i*flag D P z .mixed i
  calc _=(near D P z i+near D P z (finRotate P.size i))*pin i:=by dsimp [neigh,rot];ring
       _=_:=by rw [←h];ring

theorem peak_le_two (o : Fin D.B) : peak D P z o≤2:=by
  apply Finset.sup_le
  intro i _
  by_cases hn : P.vertex i∈neighbors D.center z
  · rw [ite_eq_left hn]
    unfold legs
    split <;> split <;> decide
  · simp [hn]

theorem peak_le_neighbors (o : Fin D.B) : peak D P z o≤2*group D P z o .neighbors+group D P z o .mixed:=by
  rw [←ends_by_owner]
  apply Finset.sup_le
  intro i _
  exact Finset.single_le_sum (f:=share D P z o) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)

theorem peak_single (o : Fin D.B) (one : (B16.OneDeep.edges D P o).card≤1) : peak D P z o≤1:=by
  apply Finset.sup_le
  intro i _
  by_cases hn : P.vertex i∈neighbors D.center z
  · rw [ite_eq_left hn]
    let j:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i
    have conj : ¬(owner D P i=o ∧ owner D P j=o):=by
      rintro ⟨a,b⟩
      have hi : i∈B16.OneDeep.edges D P o:=by simp [B16.OneDeep.edges,a]
      have hj : j∈B16.OneDeep.edges D P o:=by simp [B16.OneDeep.edges,b]
      have eq:=Finset.card_le_one.mp one i hi j hj
      have next : finRotate P.size j=i:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous P i
      exact P.consecutive_ne D.normalizedCover j (congrArg P.vertex (eq.symm.trans next.symm))
    change (if owner D P i=o then 1 else 0)+(if owner D P j=o then 1 else 0)≤1
    by_cases a : owner D P i=o <;> by_cases b : owner D P j=o <;> simp_all
  · simp [hn]

/-- Twice the price multiplier for the single radius-three source window.
It depends only on the actual group's edge count and its NN and NE counts. -/
def limit (o : Fin D.B) : ℕ:=
  min (if (B16.OneDeep.edges D P o).card≤1 then 1 else 2)
    (2*group D P z o .neighbors+group D P z o .mixed)

theorem peak_le_limit (o : Fin D.B) : peak D P z o≤limit D P z o:=by
  refine le_min ?_ (peak_le_neighbors D P z o)
  split
  next h => exact peak_single D P z o h
  next _ => exact peak_le_two D P z o

section Physical
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P₀ : Data M.diagram.center (originalBlock M.root)) {v : Fin M.diagram.m}

/-- The fractional source inequality with the original triple (NN,EE,NE)
multiplier and the two endpoint values of the radius-three window. -/
theorem counted_mass (full : originalBlock M.root=M.diagram.interiorSites)
    (single : deepSites M.diagram.center={v}) (q : Fin M.diagram.B→ℝ) (bounds : ∀o,q o∈Set.Icc (0:ℝ) 1)
    (b c h : ℝ) (hc : 0<c) (hh : 0≤h) (rad : sqNorm (scaledSite M.diagram v)≤h^2)
    (dens : 0≤densityMinimum b c h) :
    let D:=M.diagram
    let X:=scaledSite D v
    2*Real.pi≤∑ o,(q o*(∑ i,(share D P₀ v o i:ℝ)*capMass b c (length (scaledSite D (P₀.vertex i)))
      (length (vsub (scaledSite D (P₀.vertex i)) X)) (sqNorm X))+
      (1-q o)*(limit D P₀ v o:ℝ)*DiskCovering.N30.Lower.B17.OneDeep.DiskMass.envelope b c 3 (length (scaledSite D (D.boundary.owner o)))
        (length (vsub (scaledSite D (D.boundary.owner o)) X)) h):=by
  let D:=M.diagram
  let X:=scaledSite D v
  have m:=primitive_monotone hc hh rad dens
  refine (DiskCovering.N30.Lower.B17.OneDeep.DiskMass.radial_mixed_mass M P₀ full single q bounds b c h hc hh rad dens).trans (Finset.sum_le_sum fun o _=>?_)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (bounds o).1
    apply Finset.sum_le_sum
    intro i _
    by_cases adj : P₀.vertex i∈neighbors D.center v <;> simp [share]
  · let S:=scaledSite D (D.boundary.owner o)
    let phi:=DiskCovering.Geometry.CentralPatch.DiskRayCone.phase (vsub S X)
    let a:=DiskCovering.N30.Lower.B17.OneDeep.DiskMass.angle (vsub S X) 3
    have n : 0≤a:=Real.arccos_nonneg _
    have half : 0≤DiskCovering.N30.Lower.B17.OneDeep.DiskMass.half b c X S 3:=
      div_nonneg (sub_nonneg.mpr (m (show phi-a≤phi+a by linarith))) (by norm_num)
    have non:=half.trans (DiskCovering.N30.Lower.B17.OneDeep.DiskMass.owner_envelope M single o b c h hc.le rad)
    apply mul_le_mul_of_nonneg_right _ non
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (bounds o).2)
    exact_mod_cast peak_le_limit D P₀ v o
def WindowBudget (src : Fin M.diagram.m) : Prop:=
  ∀ (q : Fin M.diagram.B→ℝ), (∀o,q o∈Set.Icc (0:ℝ) 1) →
  ∀ (b c h : ℝ),0<c → 0≤h → sqNorm (scaledSite M.diagram src)≤h^2 →
  0≤densityMinimum b c h →
    let D:=M.diagram
    let X:=scaledSite D src
    2*Real.pi≤∑ o,(q o*(∑ i,(share D P₀ src o i:ℝ)*capMass b c (length (scaledSite D (P₀.vertex i)))
      (length (vsub (scaledSite D (P₀.vertex i)) X)) (sqNorm X))+
      (1-q o)*(limit D P₀ src o:ℝ)*DiskCovering.N30.Lower.B17.OneDeep.DiskMass.envelope b c 3 (length (scaledSite D (D.boundary.owner o)))
        (length (vsub (scaledSite D (D.boundary.owner o)) X)) h)

theorem window_budget (full : originalBlock M.root=M.diagram.interiorSites)
    (single : deepSites M.diagram.center={v}) : WindowBudget M P₀ v:=
  counted_mass M P₀ full single

end Physical

end
end DiskCovering.N30.Lower.B17.OneDeep.GroupWindow
