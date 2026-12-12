module

public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Network
public import DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Splice

@[expose] public section

namespace DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
open DiskCovering.N30.Lower.Classification.B16Profile.TriangleNet.SixteenProfile (Bands count edge inner name shade shellVertex)
open DiskCovering.N30.Lower.Classification (StrictModel)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N30.Lower.Classification.B17Profile.Path.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.Classification.B17Profile.Outer.SeventeenProfile
open scoped Classical
noncomputable section

inductive Role where
  | shell (i : Fin 10)
  | deep (i : Fin 3)
  deriving DecidableEq

theorem pos (s : Fin 4) : 0<count s:=by unfold count;split <;> decide
def rank (s : Fin 4) (h : ℕ) : Fin (count s) := ⟨h%count s,Nat.mod_lt _ (pos s)⟩
def inShell (s : Fin 4) (j : Fin (count s)) : Role := .shell (PathNet.Classification.SixteenProfile.ten (shellVertex s j.val))
def siteRole (n : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Node) : Role :=
  if n.val<42 then .shell (PathNet.Classification.SixteenProfile.ten (n.val-32)) else .deep ⟨(n.val-42)%3,by omega⟩

def port (s : Fin 4) (k : ℕ) := rank s (if k=10 then 0 else if k=11 then count s-6 else count s-3)

def faceRoles (s : Fin 4) (h : Fin 14) : Finset Role :=
  if h.val<count s then
    let i:=rank s h.val
    {inShell s i,inShell s (finRotate (count s) i),.deep (shade i)}
  else if h.val<10 then
    {.shell (PathNet.Classification.SixteenProfile.ten (s.val-1)),.shell (PathNet.Classification.SixteenProfile.ten s.val),.shell (PathNet.Classification.SixteenProfile.ten (s.val+1))}
  else if h.val<13 then
    let i:=port s h.val
    {.deep (shade ((finRotate (count s)).symm i)),.deep (shade i),inShell s i}
  else {.deep 0,.deep 1,.deep 2}

private theorem member : ∀ (s : Fin 4) (h : Fin 14) (b : Fin 3),
    siteRole (inner s h.val b.val)∈faceRoles s h := by decide +kernel

private theorem seam : ∀ (s : Fin 4) (h : Fin 14),10≤h.val → h.val<13 →
    let i:=port s h.val
    shade ((finRotate (count s)).symm i)≠shade i := by decide +kernel

variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)}
def actual (rim : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.OrientedRim M P) (d : Fin 3→Fin M.diagram.m) : Role→Fin M.diagram.m
  | .shell i=>P.vertex (rim.edge i)
  | .deep i=>d i

private theorem actual_site (rim : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.OrientedRim M P) (d : Fin 3→Fin M.diagram.m) (j : DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net.Node) :
    actual rim d (siteRole j)=site rim d j:=by unfold siteRole site;split <;> rfl

theorem from_frame {W : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Word M P} {r : ℕ} {T : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.Tour (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell.tips M P) r} {s : Fin 4}
    {t : M.diagram.Face} {x : Fin M.diagram.m} (H : Bands M P W T t x) (F : Frame M P T s)
    (aligned : F.offset=H.offset) (tr : DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.TriangleTrace M P W T t) : Nonempty (Inner M P s) := by
  have sz:=F.size
  subst r
  let name:=actual F.rim H.deep
  let idx:=fun i=>DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.index T (rotateAt H.offset i)
  have shell (i : Fin (count s)) :
      name (inShell s i)=P.vertex (T.site (rotateAt H.offset i)):=by
    dsimp only [name,inShell,actual]
    rw [F.site_eq,aligned]
  have colors (i : Fin (count s)) : W.apex (idx i)=H.deep (shade i):=H.colors i
  have select (h : Fin 14) : ∃ f : M.diagram.Face,f.val=(faceRoles s h).image name:=by
    by_cases isFan : h.val<count s
    · let i:=rank s h.val
      refine ⟨W.inner (idx i),?_⟩
      rw [faceRoles,ite_eq_left isFan]
      change (W.inner (idx i)).val=({inShell s i,inShell s (finRotate (count s) i),Role.deep (shade i)}:Finset _).image name
      rw [DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.consecutive W T (rotateAt H.offset i),Finset.image_insert,Finset.image_insert,
        Finset.image_singleton,shell,shell,rotateAt_next]
      exact congrArg (fun d=>({P.vertex (T.site (rotateAt H.offset i)),P.vertex (T.site (finRotate (count s) (rotateAt H.offset i))),d}:Finset _)) (colors i)
    by_cases ear : h.val<10
    · have ne : s≠0:=by intro a;rw [a] at isFan;exact isFan ear
      obtain ⟨f,e⟩:=F.ear ne
      refine ⟨f,?_⟩
      simpa only [faceRoles,ite_eq_right isFan,ite_eq_left ear,Finset.image_insert,Finset.image_singleton,name,actual] using e
    by_cases turn : h.val<13
    · let i:=port s h.val
      let a:=(finRotate (count s)).symm i
      have nx : finRotate (count s) (rotateAt H.offset a)=rotateAt H.offset i:=by
        rw [←rotateAt_next]; dsimp only [a]; rw [(finRotate (count s)).apply_symm_apply]
      have ne : W.apex (idx a)≠W.apex (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.index T (finRotate (count s) (rotateAt H.offset a))):=by
        rw [nx,show W.apex (DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Rim.index T (rotateAt H.offset i))=H.deep (shade i) from colors i,colors a]
        exact H.injective.ne (seam s h (by omega) turn)
      obtain ⟨f,lab⟩:=tr.junction (rotateAt H.offset a) ne
      rw [nx] at lab
      change f.val={W.apex (idx a),W.apex (idx i),P.vertex (T.site (rotateAt H.offset i))} at lab
      rw [colors,colors] at lab
      refine ⟨f,?_⟩
      rw [faceRoles,ite_eq_right isFan,ite_eq_right ear,ite_eq_left turn,Finset.image_insert,Finset.image_insert,Finset.image_singleton,shell]
      exact lab
    · refine ⟨t,?_⟩
      simpa only [faceRoles,ite_eq_right isFan,ite_eq_right ear,ite_eq_right turn,Finset.image_insert,
        Finset.image_singleton,name,actual] using H.patch
  choose faces labels using select
  refine ⟨⟨F.rim,H.deep,faces,?_⟩⟩
  intro h b
  rw [labels,←actual_site]
  exact Finset.mem_image_of_mem name (member s h b)

end
end DiskCovering.N30.Lower.B17.PreparedCases.B16Profile.TriangleNet.Classification.SixteenProfile
