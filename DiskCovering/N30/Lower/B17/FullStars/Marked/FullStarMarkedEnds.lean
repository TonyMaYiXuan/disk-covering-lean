module

public import DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedJoin

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedEnds
open DiskCovering.Geometry.Basic (length vsub)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord DiskCovering.N30.Lower.B17.FullStars.FullStarPort DeepGeometry.Flux.DeepFlux DiskCovering.N30.Lower.B17.FullStars.FullStarRates B18.K9.Shell.Ears.TwoEars.Fan B18.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Classical Fin.NatCast

private theorem ends {w:Code} (valid:∀ j a,w.ear=some (j,a)→a.val+2≤advance w j) (j:Rim):
    location w j 0=walked w j.val ∧ location w j (widthAt w j)=walked w (j.val+1):=by
  rw [walked_next]
  have cast:(j.val:Rim)=j:=Fin.cast_val_eq_self j
  rw [cast]
  suffices h:edgeOffset w j 0=0 ∧ edgeOffset w j (widthAt w j)=advance w j by
    simp [location,h.1,h.2]
  cases e:w.ear with
  | none=>simp [edgeOffset,widthAt,fee,e]
  | some m=>
    rcases m with ⟨s,a⟩
    by_cases eq:j=s
    · subst s
      have bound:=valid j a e
      simp [edgeOffset,widthAt,fee,e,show a.val<advance w j-1 by omega]
      omega
    · simp [edgeOffset,widthAt,fee,e,eq]

private theorem previous_walk {w:Code} (h:(∑i,advance w i)=17) (j:Rim):
    walked w ((j-1).val+1)=walked w j.val:=by
  by_cases z:j=0
  · subst j
    have count:walked w 11=(0:Fin 17):=by
      unfold walked
      have eq:(∑i∈Finset.range 11,advance w (i:Rim))=∑i:Rim,advance w i:=by
        rw [←Fin.sum_univ_eq_sum_range (fun k : ℕ => advance w (k : Rim))]
        apply Finset.sum_congr rfl;intro k _
        simp only [Fin.cast_val_eq_self]
      rw [eq,h];decide
    change walked w 11=walked w 0
    exact count.trans (by simp [walked])
  · have eq:(j-1).val+1=j.val:=(by decide +kernel : ∀v:Rim,v≠0→(v-1).val+1=v.val) j z
    rw [eq]

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hb:M.diagram.B=17) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (p:Placement) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram
local notation "I" => DiskCovering.N30.Lower.B17.FullStars.FullStarPort.ownerIndex M P hk hb p
local notation "site" => DeepGeometry.Flux.DeepFlux.coord M P hk two p

/-- The two boundary legs of each normalized shell run hit the exact two original SSO witnesses
in its adjacent collar triangles. A run of width zero consumes neither leg. -/
theorem labels (w:Code) (H:Synchronized M P hk p whole w) (one:ears D=1) (j:Rim):
    O D (I (location w j 0))=site (outerIndex (j-1)) ∧
    O D (I (location w j (widthAt w j)))=site (outerIndex j):=by
  have e:=ends (w:=w) (fun s a loc=>(H.location s a loc).1) j
  have at_end (s:Rim):O D (I (walked w (s.val+1)))=site (outerIndex s):=by
    have h1 : O D (I (walked w (s.val+1))) = Whole.Eleven.ElevenWord.owner M P hk hb p (walked w (s.val+1)) := rfl
    have h2 : site (outerIndex s) = P.support ((Whole.Eleven.ElevenWord.portEquiv p s).cast hk.symm) := by
      rw [DeepGeometry.Flux.DeepFlux.outerIndex,DeepGeometry.Flux.DeepFlux.coord,Fin.addCases_right]
      rfl
    rw [h1,h2]
    exact Whole.Eleven.ElevenWord.collar_owner M P hk hb p whole w H one.le s
  constructor
  · rw [e.1,←previous_walk H.total j];exact at_end (j-1)
  · rw [e.2];exact at_end j

theorem squares (w:Code) (H:Synchronized M P hk p whole w) (one:ears D=1) (j:Rim):
    let s:=site (shellIndex j)
    B18.TwoEars.Fan.Zero.sideSq D s (O D (I (location w j 0)))=dist M P hk two p (shellIndex j) (outerIndex (j-1)) ∧
    B18.TwoEars.Fan.Zero.sideSq D (O D (I (location w j (widthAt w j)))) s=dist M P hk two p (shellIndex j) (outerIndex j):=by
  obtain ⟨a,b⟩:=labels M P hk hb two p whole w H one j
  rw [a,b]
  have sq (x y:Fin M.diagram.m):(length (vsub (M.diagram.center x) (M.diagram.center y)))^2=sqDist (M.diagram.center x) (M.diagram.center y):=by
    change (Real.sqrt _)^2=_
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  simp only [B18.TwoEars.Fan.Zero.sideSq,div_pow,sq]
  constructor
  · rfl
  · dsimp only [DeepGeometry.Flux.DeepFlux.dist,sqDist];ring

end
end DiskCovering.N30.Lower.B17.FullStars.Marked.FullStarMarkedEnds
