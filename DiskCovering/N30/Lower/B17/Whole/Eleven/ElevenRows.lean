module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenNumbering

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRows
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenNumbering
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped Classical BigOperators
noncomputable section

abbrev Site := Fin 17 ⊕ Vertex

def sh (j : Rim) : Site := .inr (.inl j)
def o (j : Fin 17) : Site := .inl j
def corners {m : Fin 1038} (w : Code) : Slots m w → Finset Site
  | .inl t => t.val.image Sum.inr
  | .inr (.inl j) => {sh j,sh (j+1),o (walked w (j.val+1))}
  | .inr (.inr (.inl ⟨j,k⟩)) => {sh j,o (location w j k.val),o (location w j (k.val+1))}
  | .inr (.inr (.inr e)) => let u:=location w e.val.1 e.val.2.val;
                             {o u,o (u+1),o (u+2)}

def rows (m : Fin 1038) (w : Code) : Finset (Finset Site) := Finset.univ.image (corners (m:=m) w)
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (two : (deepSites M.diagram.center).card=2)
variable (p : Placement) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

def interpret : Site→Fin M.diagram.m := Sum.elim (owner M P hk hb p) (name M P hk two p)
theorem injective : Function.Injective (interpret M P hk hb two p) := by
  intro x y eq
  have outside (j : Fin 17) : owner M P hk hb p j∉Q D :=
    fun inQ=>(mem_interiorSites.mp inQ) (M.diagram.boundary.owner_boundary _)
  have inside (u : Vertex) : name M P hk two p u∈Q D:=owned M P hk two (p.vertices u)
  cases x with
  | inl i =>
    cases y with
    | inl k => exact congrArg Sum.inl (distinct_owners M P hk hb p eq)
    | inr u =>
      change owner M P hk hb p i = name M P hk two p u at eq
      exact (outside i (eq.symm ▸ inside u)).elim
  | inr u =>
    cases y with
    | inl i =>
      change name M P hk two p u = owner M P hk hb p i at eq
      exact (outside i (eq ▸ inside u)).elim
    | inr v => exact congrArg Sum.inr (((distinct M P hk two).comp p.vertices.injective) eq)

local notation "I" => interpret M P hk hb two p

theorem rim_ends (j : Rim) : ({p.site j,p.site (j+1)}:Finset Rim)={portEquiv p j,portEquiv p j+1}:=by
  change _={p.rimEquiv ((if p.back then Equiv.addRight (1:Rim) else Equiv.refl _) j),_}
  cases b:p.back
  · simp [portEquiv,b,site_equiv,ElevenCatalog.Placement.site,add_assoc]
  · have a : p.start-(j+1)+1=p.start-j:=by abel
    simp [portEquiv,b,site_equiv,ElevenCatalog.Placement.site,a,Finset.pair_comm]

theorem shell_name (j : Rim) : I (sh j)=shell M P hk (p.site j):=by
  change shell M P hk (p.rimEquiv j)=_
  rw [site_equiv]

variable {w : Code}
theorem attached (sync : Synchronized M P hk p whole w) (net : Mesh M P hk hb p w)
    (central : (triangles (base p.model)).image (Finset.image (name M P hk two p))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D)) (few : ears D≤1) (s : Slots p.model w) :
    (corners w s).image I=(slotEquiv M P hk hb two p whole sync net central s).val := by
  rcases s with s|s|s|s
  · change (s.val.image Sum.inr).image I=s.val.image (name M P hk two p)
    rw [Finset.image_image];rfl
  · let u:=portEquiv p s
    have pair:=congrArg (Finset.image (shell M P hk)) (rim_ends p s)
    simp only [Finset.image_insert,Finset.image_singleton] at pair
    change ({sh s,sh (s+1),o (walked w (s.val+1))}:Finset Site).image I=(P.outsideFace (u.cast hk.symm)).val
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,shell_name,shell_name]
    change {_,_,owner M P hk hb p (walked w (s.val+1))}=_
    rw [net.support,P.outside_vertices]
    have e:=congrArg (fun v:Finset (Fin M.diagram.m)=>v∪{P.support (u.cast hk.symm)}) pair
    simpa only [u,shell,DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph.rim_step M P hk,Finset.insert_union,Finset.singleton_union] using e
  · obtain ⟨j,t⟩:=s
    let k:=outerPort M P hk p whole sync j t
    change ({sh j,o (location w j t.val),o (location w j (t.val+1))}:Finset Site).image I=(atom M P whole k.1 k.2).val
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton,shell_name]
    exact (outer_original M P hk hb p whole sync few j t.val t.isLt).symm
  · rcases s with ⟨⟨j,a⟩,mark⟩
    let k:=location w j a.val
    change ({o k,o (k+1),o (k+2)}:Finset Site).image I=(net.ear j a mark).choose.val
    rw [Finset.image_insert,Finset.image_insert,Finset.image_singleton]
    exact (net.ear j a mark).choose_spec.1.symm

/-- Every row of the normalized word realizes exactly its original triangular face,
and every original face occurs. These equalities also identify the 123 true face rods. -/
theorem original_rows (sync : Synchronized M P hk p whole w) (net : Mesh M P hk hb p w)
    (central : (triangles (base p.model)).image (Finset.image (name M P hk two p))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D)) (few : ears D≤1) :
    (rows p.model w).image (Finset.image I)=(Finset.univ : Finset M.diagram.Face).image Subtype.val ∧
    Function.Injective (corners (m:=p.model) w) := by
  let E:=slotEquiv M P hk hb two p whole sync net central
  let matchRow:=attached M P hk hb two p whole sync net central few
  constructor
  · ext t;constructor
    · intro hit
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hit
      obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hf
      exact Finset.mem_image.mpr ⟨E s,Finset.mem_univ _,(matchRow s).symm⟩
    · intro hit
      obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hit
      let s:=E.symm f
      exact Finset.mem_image.mpr ⟨corners w s,Finset.mem_image_of_mem _ (Finset.mem_univ s),
        (matchRow s).trans (congrArg Subtype.val (E.apply_symm_apply f))⟩
  · intro a b h
    apply E.injective
    apply Subtype.ext
    exact (matchRow a).symm.trans ((congrArg (Finset.image I) h).trans (matchRow b))

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRows
