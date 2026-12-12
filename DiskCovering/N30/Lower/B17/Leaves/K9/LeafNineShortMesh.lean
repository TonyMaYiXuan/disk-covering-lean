module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDeepNames

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineShortMesh
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchMesh
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePlacement DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRestoredData DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatchSets DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDeepNames DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreChart
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} {A : Leaf M p x} (Q : Installation M P A)
variable (Z : Marking M P Q.size 3 3)

def signed (site : ℕ→Fin M.diagram.m) (r : Bool) (t : Triangle) : Prop :=
  if r then paid M (site t.2.1) (site t.1) (site t.2.2) else paid M (site t.1) (site t.2.1) (site t.2.2)

theorem toFace {site : ℕ→Fin M.diagram.m} {r : Bool} {t : Triangle} (h : signed (M:=M) site r t) :
    Nonempty (RealFace M site r t):=by
  cases r
  · obtain ⟨F⟩:=h; exact ⟨⟨F.face,F.labels,F.oriented⟩⟩
  · obtain ⟨F⟩:=h
    exact ⟨⟨F.face,by rw [F.labels];ext v;simp [or_left_comm],F.oriented⟩⟩

theorem mesh (charged : DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns.taxed Q.pattern=true) :
    ∃(j : Fin 17) (ph : Fin 3) (c : Fin 3→Fin 3),
      let s:=shortSource (tail j) ph.val (markSlots Q.picks)
      s∈shortSources j.val ∧ Function.Injective c ∧
      ∀t∈s.faces,Nonempty (RealFace M (number Q Z c) Q.back t):=by
  obtain ⟨j,marks,outerRows⟩:=restored Q charged
  obtain ⟨ph,c,inj,central,shallow,deep⟩:=aligned M P Q.size Z Q.i Q.back
  let loc:=fun v=>DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreChart.loc M P Q.size Z (mapId (Q.i.cast Q.size-Z.base.cast Q.size) Q.back c v)
  let site:=number Q Z c
  have same (v : ℕ) (limit : v<12) : site (coreLabel v)=loc v:=by
    by_cases l:v<9
    · let a : Fin 9:=⟨v,l⟩
      have hv : coreLabel v=34+a.val:=by simp [coreLabel,Nat.not_le.mpr l,a]
      rw [hv];exact (shell Q Z c a).trans (shallow a).symm
    · let d : Fin 3:=⟨v-9,by omega⟩
      have hv : coreLabel v=44+d.val:=by simp only [coreLabel,ite_eq_left (Nat.le_of_not_lt l),d];omega
      have id : 9+d.val=v:=by dsimp [d];omega
      rw [hv,←id]
      exact (inner Q Z c d).trans (deep d).symm
  refine ⟨j,ph,c,valid j ph _ marks,inj,?_⟩
  intro t inS
  apply toFace
  rcases List.mem_append.mp inS with center|edge
  · obtain ⟨u,inside,eq⟩:=List.mem_map.mp center
    subst t
    have a:=same u.1 (corners inside _ (by simp [slots]))
    have b:=same u.2.1 (corners inside _ (by simp [slots]))
    have d:=same u.2.2 (corners inside _ (by simp [slots]))
    change (if Q.back then paid M (site (coreLabel u.2.1)) (site (coreLabel u.1)) (site (coreLabel u.2.2))
      else paid M (site (coreLabel u.1)) (site (coreLabel u.2.1)) (site (coreLabel u.2.2)))
    rw [a,b,d]
    exact central u inside
  · have bound:=outer_bounded j marks t edge
    have a:=short_outer Q Z c (bound t.1 (by simp [slots])).2
    have b:=short_outer Q Z c (bound t.2.1 (by simp [slots])).2
    have d:=short_outer Q Z c (bound t.2.2 (by simp [slots])).2
    obtain ⟨v,vm,eq⟩:=outerRows t edge
    have trueRow:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineNumbering.all_raw_faces M P Q.roles Q.i A.boundary Q.band v vm
    let raw:=image (exteriorName Q.k Q.back) Q.back t
    have original : paid M (Q.rawToSite raw.1) (Q.rawToSite raw.2.1) (Q.rawToSite raw.2.2):=by
      rcases eq with e|e|e
      · change raw=v at e;rw [e];exact trueRow
      · change raw=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn v at e;rw [e];exact rotate M trueRow
      · change raw=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMirror.turn v) at e;rw [e];exact rotate M (rotate M trueRow)
    unfold signed
    rw [a,b,d]
    cases e:Q.back <;> simpa only [raw,image,e,Bool.false_eq_true,ite_false,ite_true,outer] using original

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineShortMesh
