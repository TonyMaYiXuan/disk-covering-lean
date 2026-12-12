module

public import DiskCovering.N25.Lower.B15.K9.Exterior.CoreCatalog
public import DiskCovering.N25.Lower.B15.K9.Exterior.Relabel
public import DiskCovering.N25.Lower.B15.K9.Exterior.FaceProgram
public import DiskCovering.N25.Lower.B15.K9.Exterior.TransportChecks

@[expose] public section

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior

open DiskCovering.N25.Lower.Classification

/-- Each represented word uses the original OSS faces and the OOS face of a
single step. All additional stars and center images are selected by the route. -/
theorem impossible_on_word {ρ : ℝ} {C : Prepared25 ρ}
    {r : Route} (listed : r ∈ routes) (T : SparseOriginal C r.word)
    : False := by
  obtain ⟨m,frame⟩ := r.exists_aligned T T.count
  have hr := List.all_eq_true.mp TransportChecks.Block000.actual_check r listed
  obtain ⟨rows,outer⟩ := Bool.and_eq_true_iff.mp hr
  exact original_impossible ⟨r.source,r.realize rows T m frame (fun f =>
    T.available_exterior _ (List.all_eq_true.mp outer f (List.mem_finRange f)))⟩

/-- For a physical patch the only data needed for this source lookup are the
nine actual outside-face owner indices. -/
theorem exterior_supports_impossible {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)
    (hB : C.boundary.count = 15) {r : Route} (listed : r∈routes)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (support : ∀j, m.index (fanEnd r.word j).val = (PhysicalWord.supporter C D P hB j).val) :
    False :=
  impossible_on_word listed (PhysicalWord.attached C D P hB _ m support)

/-- The same nine physical support indices and the actual central face list
suffice when a certificate also charges central pairs or triples. -/
theorem central_supports_impossible {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)
    (hB : C.boundary.count = 15) {r : Route} (listed : CoreHit r)
    (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15)
    (support : ∀j, m.index (fanEnd r.word j).val = (PhysicalWord.supporter C D P hB j).val)
    (fits : r.fitsCore (Core.NineCore.Actual.actualFaces C D P) = true) : False := by
  apply impossible_on_core_word listed (PhysicalWord.attached C D P hB _ m support)
    (PhysicalWord.attachedLabels C D P hB _ m support)
  rwa [PhysicalWord.attached_faces]

theorem relabeled_supports_impossible {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)
    (hB : C.boundary.count=15) {r : Route}
    (outer : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 15) (shells : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9)
    (support : Relabel.Matches C D P hB r.word outer shells)
    (listed : r∈routes ∨ CoreHit r ∧ r.fitsCore ((Core.NineCore.Actual.actualFaces C D P).image
      (Relabel.pullFace shells))=true) : False := by
  let T := Relabel.original C D P hB r.word outer shells support
  rcases listed with h | ⟨h,fit⟩
  · exact impossible_on_word h T
  · let K := Relabel.labels C D P hB r.word outer shells support
    exact impossible_on_core_word h T K fit

def equalWord (a b : Word) : Bool :=
  (List.finRange 9).all (fun i => decide (a i=b i))

theorem equalWord_sound {a b : Word} (h : equalWord a b=true) : a=b := by
  funext i
  exact of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))

/-- This lookup receives only the nine fan lengths and the actual finite
central faces, both in the same shell labels. Each returned certificate
already has its unique original-witness transport proof. -/
def lookup (w : Word) (faces : Finset (Finset Nat)) : Bool :=
  routes.any (fun r => equalWord r.word w) ||
    coreRoutes.any (fun block => block.val.any (fun f =>
      equalWord f.route.word w && f.route.fitsCore faces))

theorem lookup_sound (w : Word) (faces : Finset (Finset Nat)) (hit : lookup w faces=true) :
    ∃ r : Route, r.word=w ∧ (r∈routes ∨ CoreHit r ∧ r.fitsCore faces=true) := by
  rcases Bool.or_eq_true_iff.mp hit with out|inc
  · obtain ⟨r,mr,eqn⟩ := List.any_eq_true.mp out
    exact ⟨r,equalWord_sound eqn,Or.inl mr⟩
  · obtain ⟨block,hb,row⟩ := List.any_eq_true.mp inc
    obtain ⟨f,hf,ok⟩ := List.any_eq_true.mp row
    obtain ⟨eqn,fit⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨f.route,equalWord_sound eqn,Or.inr ⟨⟨block,hb,f,hf,rfl⟩,fit⟩⟩

/-- The only discrete lookup input is computed from the original cover: a
shell reindexing and an orientation suffice to reconstruct its outer frame. -/
theorem impossible_of_lookup {ρ : ℝ} (C : Prepared25 ρ)
    (D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.center C.centralBlock) (P : Core.NineCore.Actual.Parameters C)
    (hB : C.boundary.count=15) (shells : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 9) (rev : Bool)
    (hit : lookup (Relabel.word C D P hB shells rev)
      ((Core.NineCore.Actual.actualFaces C D P).image (Relabel.pullFace shells))=true) : False := by
  obtain ⟨r,eqn,listed⟩ := lookup_sound _ _ hit
  apply relabeled_supports_impossible C D P hB
    (PhysicalWord.order (Relabel.supports C D P hB shells) rev) shells (r:=r)
  · rw [eqn]
    exact Relabel.matches_word C D P hB shells rev
  · exact listed

end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior
