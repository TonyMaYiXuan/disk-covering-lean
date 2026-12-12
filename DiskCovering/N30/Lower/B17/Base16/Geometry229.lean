module

public import DiskCovering.N30.Lower.B17.Base16.Geometry220
meta import DiskCovering.N30.Lower.B17.Base16.Geometry220
public import DiskCovering.N30.Lower.B17.Base16.Geometry228
meta import DiskCovering.N30.Lower.B17.Base16.Geometry228
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell
open scoped Classical
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deep" => deepSites M.diagram.center

def fringe (s d:Fin M.diagram.m) := (mixed M).filter (fun f=>s∈f.val ∧ d∈f.val)
def other (s d : Fin M.diagram.m) : Finset (Fin M.diagram.m) :=
  (deepSites M.diagram.center).filter (fun e => VoronoiAdjacent M.diagram.center s e ∧ VoronoiAdjacent M.diagram.center d e)

variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {n:ℕ} [NeZero n] (hk:P.size=n)
variable (C:Chart M P hk)

include T in
/-- The two original faces on a real shell-to-deep spoke either meet the
next shell or meet another deep vertex. Their disjoint counts sum to two. -/
theorem spoke (s d:Fin M.diagram.m) (sh:s∈shellSites M.diagram.center) (hd:d∈deep)
    (edge:VoronoiAdjacent M.diagram.center s d) : (fringe M s d).card+(other M s d).card=2 := by
  let E:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center s∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center d
  let A:=fringe M s d
  let B:=E \ A
  let name:=fun e:Fin M.diagram.m=>({s,d,e}:Finset (Fin M.diagram.m))
  have es : s∉deep:=fun h=>(Finset.mem_sdiff.mp h).2 sh
  have sub:A⊆E:=fun _ h=>by
    obtain ⟨_,sf,df⟩:=Finset.mem_filter.mp h
    exact Finset.mem_inter.mpr ⟨(mem_star _ _).mpr sf,(mem_star _ _).mpr df⟩
  have two:E.card=2:=by
    have same : E=Finset.univ.filter (fun f:M.diagram.Face=>s∈f.val ∧ d∈f.val):=by ext f;simp [E]
    rw [same]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_filter.mp sh).1) edge
  have inj : Set.InjOn name (other M s d : Set (Fin M.diagram.m)) := by
    intro u hu v _ eq
    have h : u∈name v:=eq ▸ (by simp [name] : u∈name u)
    obtain ⟨du,_,du'⟩:=Finset.mem_filter.mp hu
    rcases (by simpa only [name,Finset.mem_insert,Finset.mem_singleton] using h : u=s ∨ u=d ∨ u=v) with a|b|c
    · exact (es (a ▸ du)).elim
    · exact (du'.1 b.symm).elim
    · exact c
  have agreement : B.image Subtype.val=(other M s d).image name := by
    ext g
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨inc,notA⟩:=Finset.mem_sdiff.mp hf
      have sf:=(mem_star f _).mp (Finset.mem_inter.mp inc).1
      have df:=(mem_star f _).mp (Finset.mem_inter.mp inc).2
      have core : f∈faces M.diagram.center Q:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.full.symm ▸ (core_iff D f).mp (at_deep D hd df)⟩
      have clear : ¬f.val∩deep⊆{d} := by
        intro cover
        have eq : f.val∩deep={d}:=Finset.Subset.antisymm cover (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨df,hd⟩))
        exact notA (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨core,eq.symm ▸ Finset.card_singleton d⟩,sf,df⟩)
      obtain ⟨e,fe,ed⟩:=Finset.not_subset.mp clear
      obtain ⟨ef,de⟩:=Finset.mem_inter.mp fe
      have ne : d≠e:=fun h=>ed (Finset.mem_singleton.mpr h.symm)
      have se : s≠e:=fun h=>es (h.symm ▸ de)
      have actual:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.eq_three_members (f:=f) edge.1 se ne sf df ef
      exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨de,Classification.NineShellEars.face_adjacent D f se sf ef,
        Classification.NineShellEars.face_adjacent D f ne df ef⟩,actual.symm⟩
    · intro h
      obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨de,se,dy⟩:=Finset.mem_filter.mp he
      obtain ⟨f,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points
        edge dy se.symm
      have sf : s∈f.val:=by rw [eq];simp
      have df : d∈f.val:=by rw [eq];simp
      have ef : e∈f.val:=by rw [eq];simp
      have twoDeep : 1<(f.val∩deep).card:=Finset.one_lt_card.mpr
        ⟨d,Finset.mem_inter.mpr ⟨df,hd⟩,e,Finset.mem_inter.mpr ⟨ef,de⟩,dy.1⟩
      refine Finset.mem_image.mpr ⟨f,Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(mem_star _ _).mpr sf,(mem_star _ _).mpr df⟩,
        fun hf=>?_⟩,eq⟩
      have one:=(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2
      omega
  have count:=congrArg Finset.card agreement
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injOn inj] at count
  have whole:=Finset.card_sdiff_add_card_eq_card sub
  change B.card+A.card=E.card at whole
  change A.card+_=2
  omega

def incident (i:Fin n) (d:Fin M.diagram.m) := (DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.bands (active M P hk)).filter
  (fun b=>color M P hk C b=d ∧ (b.1=i ∨ b.1+b.2=i))

theorem band_count (i:Fin n) (d:Fin M.diagram.m) (dd:d∈deep) :
    (incident M P hk C i d).card=(fringe M (site M P hk i) d).card := by
  let F:=mixed M
  let slice:=(Finset.univ:Finset (↥F)).filter (fun f=>site M P hk i∈f.val.val ∧ d∈f.val.val)
  let v:=site M P hk
  have inject : Function.Injective v:=fun a b e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
  have nd (t:Fin M.diagram.m) (deepT:t∈deep) (j:Fin n) : v j≠t:=fun eq=>(Finset.mem_sdiff.mp deepT).2 (eq ▸ site_mem M P hk j)
  have repr (f:↥F) : (band M P hk C f)∈incident M P hk C i d ↔ f∈slice := by
    let R:=C.row f
    simp only [incident,Finset.mem_filter,member,color_at,true_and,slice,Finset.mem_univ]
    dsimp only [band]
    change R.deep=d ∧ (R.start=i ∨ R.start+R.gap=i) ↔ v i∈f.val.val ∧ d∈f.val.val
    rw [R.labels]
    simp only [Separator.SmallSide.vertex,add_zero,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨rfl,e|e⟩
      · exact ⟨Or.inl (congrArg v e.symm),Or.inr (Or.inr rfl)⟩
      · exact ⟨Or.inr (Or.inl (congrArg v e.symm)),Or.inr (Or.inr rfl)⟩
    · rintro ⟨a|b|c,e|f|g⟩ <;> first
        | exact ((nd _ dd _) e.symm).elim
        | exact ((nd _ dd _) f.symm).elim
        | exact ((nd _ R.isDeep _) c).elim
        | exact ⟨g.symm,Or.inl (inject a).symm⟩
        | exact ⟨g.symm,Or.inr (inject b).symm⟩
  have left : slice.image (band M P hk C)=incident M P hk C i d := by
    ext b
    constructor
    · intro hit
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hit
      exact (repr f).mpr hf
    · intro h
      have all:=(all_bands M P hk C).symm ▸ (Finset.mem_filter.mp h).1
      obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp all
      exact Finset.mem_image.mpr ⟨f,(repr f).mp h,rfl⟩
  have right : slice.image Subtype.val=fringe M (v i) d := by
    ext f
    constructor
    · intro h
      obtain ⟨g,hit,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨g.prop,(Finset.mem_filter.mp hit).2⟩
    · intro h
      obtain ⟨core,ends⟩:=Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨f,core⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ends⟩,rfl⟩
  rw [←left,←right,Finset.card_image_of_injective _ (bi M P hk C),Finset.card_image_of_injective _ Subtype.val_injective]

include T in
theorem role (i:Fin n) {d:Fin M.diagram.m} (dd:d∈deep) (edge:VoronoiAdjacent M.diagram.center (site M P hk i) d) :
    (incident M P hk C i d).card+(other M (site M P hk i) d).card=2 := by
  rw [band_count M P hk C i d dd]
  exact spoke M P T (site M P hk i) d (site_mem M P hk i) dd edge

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenSpokes
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
variable {j : ℕ} (G : DoubleFan M R (rev:=rev) hb j) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev)
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "Z" => LongCells.SixPlain.Strips.Whole.points M R K hb
local notation "ear" => LongCells.SixPlain.Strips.Inside.ear M R T
local notation "Y" => LongCells.SixPlain.Strips.Eleven.Supplement.Separate.joint ear

def combinedPoints (u : Site) : Point :=
  if u.val<70 then Z u else if u.val=Y then placed M rev G.mid else
  if u.val=Y+1 then witness M rev G.left else if u.val=Y+2 then witness M rev G.right else
  if ear then witness M rev T.right else LongCells.SixPlain.Strips.Inside.points M R K hb T u

theorem combined_first (u : Site) (low : u.val<70) : combinedPoints M R K hb G T u=Z u := ite_eq_left low

theorem combined_shell (a : ℕ) (room : a<R.K) : combinedPoints M R K hb G T (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a)) = placed M rev (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a)) := by
  have lim := R.size
  have low : LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a < 70 := by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shellNode]; split_ifs <;> omega
  rw [combined_first M R K hb G T _ (by change LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle a % 96 < 70; rw [Nat.mod_eq_of_lt (by omega)];exact low),
    LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shells M R K hb a room]

theorem combined_tips : combinedPoints M R K hb G T (node Y) = placed M rev G.mid ∧
    combinedPoints M R K hb G T (node (Y+1)) = witness M rev G.left ∧ combinedPoints M R K hb G T (node (Y+2)) = witness M rev G.right := by
  cases eq : ear <;> simp [combinedPoints,LongCells.SixPlain.Strips.Eleven.Supplement.Separate.joint,eq,node]

theorem cap_edges {z : Site→Point} {k : ℕ} {t : Tri} {e : (((Classification.MinimumStress.original M).val).Face)}
    (bill : CapBill M (z:=z) k t e) {v : List (ℕ×ℤ)} (hit : v∈(corners t).map (LongCells.SixPlain.Strips.Eleven.Supplement.Short.edgeRod k)) :
    Fits z (optimalRadius M.count) (chargeRod (v.map (fun p => (node p.1,p.2)))) := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hit
  simp only [Fits,chargeRod,LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one,
    zero_add,mul_one,LongCells.SixPlain.Strips.Eleven.Supplement.Short.edgeRod,List.map_cons,List.map_nil]
  rw [show [(node k, (1 : ℤ)), (node a, (-1 : ℤ))] = leg (node k) (node a) from rfl, distance]
  push_cast
  linarith only [bill.rods a ha]

theorem swap_cost {z : Site→Point} {o i k w : ℕ}
    (rod : OriginalRod M z rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.rootRod o i k w)) :
    Fits z (optimalRadius M.count) (chargeRod ((LongCells.SixPlain.Strips.Eleven.Supplement.Short.rootRod o k i w).map (fun p => (node p.1,p.2)))) := by
  have q := rod.paid
  change valuation z (formRod [(node o,1),(node i,-1),(node k,-1),(node w,1)]) ≤ _ at q
  change valuation z (formRod [(node o,1),(node k,-1),(node i,-1),(node w,1)]) ≤ _
  apply le_trans _ q
  dsimp only [valuation]
  rw [formRod,formRod,incidence_value,incidence_value]
  simp only [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  exact le_of_eq (by ring)

theorem core_mirrors (points : Site→Point)
    (collar : ∀ u : Site, u.val<70 → points u=LongCells.SixPlain.Strips.Whole.points M R K hb u)
    (nl nr : ℕ) (yl : points (node nl)=placed M rev T.y) (yr : points (node nr)=placed M rev T.z) :
    Fits points (optimalRadius M.count) (chargeRod ((LongCells.SixPlain.Strips.Eleven.Supplement.Short.rootRod nl 32 35 33).map (fun a => (node a.1,a.2)))) ∧
    Fits points (optimalRadius M.count) (chargeRod ((LongCells.SixPlain.Strips.Eleven.Supplement.Short.rootRod nr 32 36 34).map (fun a => (node a.1,a.2)))) := by
  have size := R.size
  have shell (k : ℕ) (room : k<R.K) : points (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k))=placed M rev (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)) := by
    have low : LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k<70 := by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shellNode]; split_ifs <;> omega
    rw [collar _ (by change LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k % 96 < 70; rw [Nat.mod_eq_of_lt (by omega)];exact low),
      LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shells M R K hb k room]
  have l := shell 3 (by omega)
  have c := shell 4 (by omega)
  have r := shell 5 (by omega)
  obtain ⟨core,left,right⟩ := LongCells.SixPlain.Strips.Whole.names_at_roots M R K hb
  have lm : Mark (Classification.MinimumStress.original M).val rev T.left (V 35) (V 32) T.y := by
    simpa only [show 35=LongCells.SixPlain.Strips.Whole.shellNode 3 from rfl,show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,LongCells.SixPlain.Strips.Whole.shell_name] using T.leftMark
  have rm : Mark (Classification.MinimumStress.original M).val rev T.right (V 32) (V 36) T.z := by
    simpa only [show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,show 36=LongCells.SixPlain.Strips.Whole.shellNode 5 from rfl,LongCells.SixPlain.Strips.Whole.shell_name] using T.rightMark
  rw [left,core] at lm
  rw [core,right] at rm
  have leftPaid : OriginalRod M points rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.rootRod nl 32 35 33) :=
    .opposite nl 32 35 33 K.left (mark_directions M K.left.mark).1 lm yl
      (c.trans (congrArg (placed M rev) core)) (l.trans (congrArg (placed M rev) left))
      ((collar _ (by decide)).trans rfl)
  have rightPaid : OriginalRod M points rev (LongCells.SixPlain.Strips.Eleven.Supplement.Short.rootRod nr 36 32 34) :=
    .opposite nr 36 32 34 K.right (mark_directions M K.right.mark).2 rm yr
      (r.trans (congrArg (placed M rev) right)) (c.trans (congrArg (placed M rev) core))
      ((collar _ (by decide)).trans rfl)
  exact ⟨leftPaid.paid,swap_cost M rightPaid⟩

theorem core_costs :
    (∀ r ∈ LongCells.SixPlain.Strips.Eleven.Supplement.Separate.coreRods ear, Fits (combinedPoints M R K hb G T) (optimalRadius M.count) (chargeRod (r.map (fun t => (node t.1,t.2))))) ∧
    valuation (combinedPoints M R K hb G T) ((LongCells.SixPlain.Strips.Eleven.Supplement.Separate.markedFaces ear).flatMap triangle) =
      8 * ∑ f ∈ LongCells.SixPlain.Strips.Inside.retained M R T, B15.PositiveCells.OriginalRows.originalArea M f := by
  have size := R.size
  have l := combined_shell M R K hb G T 3 (by omega)
  have c := combined_shell M R K hb G T 4 (by omega)
  have r := combined_shell M R K hb G T 5 (by omega)
  change (combinedPoints M R K hb G T) (node 35)=placed M rev (V 35) at l
  change (combinedPoints M R K hb G T) (node 32)=placed M rev (V 32) at c
  change (combinedPoints M R K hb G T) (node 36)=placed M rev (V 36) at r
  have lm : Mark (Classification.MinimumStress.original M).val rev T.left (V 35) (V 32) T.y := by
    simpa only [show 35=LongCells.SixPlain.Strips.Whole.shellNode 3 from rfl,show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,LongCells.SixPlain.Strips.Whole.shell_name] using T.leftMark
  have rm : Mark (Classification.MinimumStress.original M).val rev T.right (V 32) (V 36) T.z := by
    simpa only [show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,show 36=LongCells.SixPlain.Strips.Whole.shellNode 5 from rfl,LongCells.SixPlain.Strips.Whole.shell_name] using T.rightMark
  cases mode : ear with
  | false =>
    have yl : (combinedPoints M R K hb G T) (node 70) = placed M rev T.y := by simp [combinedPoints,LongCells.SixPlain.Strips.Eleven.Supplement.Separate.joint,mode,node,LongCells.SixPlain.Strips.Inside.points]
    have yr : (combinedPoints M R K hb G T) (node 71) = placed M rev T.z := by simp [combinedPoints,LongCells.SixPlain.Strips.Eleven.Supplement.Separate.joint,mode,node,LongCells.SixPlain.Strips.Inside.points]
    have wl : (combinedPoints M R K hb G T) (node 72) = witness M rev T.left := by simp [combinedPoints,LongCells.SixPlain.Strips.Eleven.Supplement.Separate.joint,mode,node,LongCells.SixPlain.Strips.Inside.points]
    have wr : (combinedPoints M R K hb G T) (node 73) = witness M rev T.right := by simp [combinedPoints,LongCells.SixPlain.Strips.Eleven.Supplement.Separate.joint,mode,node,LongCells.SixPlain.Strips.Inside.points]
    have mirrors := core_mirrors M R K hb T (combinedPoints M R K hb G T) (combined_first M R K hb G T) 70 71 yl yr
    have cl := cap_bill M lm l c yl wl
    have cr := cap_bill M rm c r yr wr
    constructor
    · intro rod found
      rcases List.mem_append.mp found with ls | rs
      · rcases List.mem_append.mp ls with leg | tip
        · exact cap_edges M cl leg
        · rw [List.mem_singleton] at tip; exact tip ▸ mirrors.1
      · rcases List.mem_append.mp rs with leg | tip
        · exact cap_edges M cr leg
        · rw [List.mem_singleton] at tip; exact tip ▸ mirrors.2
    · have sumL := (triangle_value (combinedPoints M R K hb G T) 35 32 70).trans cl.area
      have sumR := (triangle_value (combinedPoints M R K hb G T) 32 36 71).trans cr.area
      have dis : T.left≠T.right := of_decide_eq_false mode
      simp only [sum_value,LongCells.SixPlain.Strips.Eleven.Supplement.Separate.markedFaces,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero,sumL,sumR,LongCells.SixPlain.Strips.Inside.retained]
      rw [Finset.sum_pair dis]; ring
  | true =>
    obtain ⟨ly,rz⟩ := LongCells.SixPlain.Strips.Inside.shared M R T mode
    have yl : (combinedPoints M R K hb G T) (node 36) = placed M rev T.y := by
      rw [ly]; dsimp only; rw [← LongCells.SixPlain.Strips.Whole.shell_name M R (rev:=rev) hb 5]; exact r
    have yr : (combinedPoints M R K hb G T) (node 35) = placed M rev T.z := by
      rw [rz]; dsimp only; rw [← LongCells.SixPlain.Strips.Whole.shell_name M R (rev:=rev) hb 3]; exact l
    have wr : (combinedPoints M R K hb G T) (node 70) = witness M rev T.right := by simp [combinedPoints,LongCells.SixPlain.Strips.Eleven.Supplement.Separate.joint,mode,node]
    have mirrors := core_mirrors M R K hb T (combinedPoints M R K hb G T) (combined_first M R K hb G T) 36 35 yl yr
    have cap := cap_bill M rm c r yr wr
    constructor
    · intro rod found
      rcases List.mem_append.mp found with legs | tips
      · exact cap_edges M cap legs
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at tips
        rcases tips with rfl | rfl
        · exact mirrors.1
        · exact mirrors.2
    · have eq : T.left=T.right := of_decide_eq_true mode
      have sum := (triangle_value (combinedPoints M R K hb G T) 32 36 35).trans cap.area
      simp only [sum_value,LongCells.SixPlain.Strips.Eleven.Supplement.Separate.markedFaces,↓reduceIte,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero,sum,LongCells.SixPlain.Strips.Inside.retained,eq,Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
        Finset.sum_singleton]

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveFanCounts
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder
open scoped BigOperators
noncomputable section

private theorem twelve_cyc : (Finset.univ : Finset I).powerset.checkAll (fun a=>decide
    (a.Nonempty → a≠Finset.univ → 2≤(DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes a).card))=true := by native_decide

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)
variable (S : Spine M.diagram (originalBlock M.root)) (C : DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.Chart M P hk S)

def deepFaces (z : Fin M.diagram.m) := Finset.univ.filter (fun f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)=>(C.row f).deep=z)

include T in
private theorem count_star (z : Fin M.diagram.m) (deep : z=S.x ∨ z=S.y) :
    DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=(deepFaces M P hk S C z).card+2 := by
  let B:=deepFaces M P hk S C z
  have dz : z∈deepSites M.diagram.center := by rw [S.deep,Finset.mem_insert,Finset.mem_singleton];exact deep
  have ns := (Finset.mem_sdiff.mp dz).2
  have byFace (f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)) : z∈f.val.val ↔ z=(C.row f).deep := by
    rw [(C.row f).labels]
    have diff (a : I) : z≠vertex M P hk (C.row f).start a := fun e=>
      ns (e.symm ▸ site_mem M P hk _)
    simp only [Finset.mem_insert,Finset.mem_singleton,diff,false_or]
  have xLeft : z∈S.leftFace.val := by rw [S.left_labels];rcases deep with rfl|rfl <;> simp
  have xRight : z∈S.rightFace.val := by rw [S.right_labels];rcases deep with rfl|rfl <;> simp
  let val:=fun t : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S)=> t.val
  have notCaps {f : M.diagram.Face} (p : z∈f.val) : f∉shellTriangles D :=
    fun hf=>ns ((Finset.mem_filter.mp hf).2 p)
  have original : DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center z=insert S.leftFace (insert S.rightFace (B.image val)) := by
    ext f
    rw [DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
    by_cases left : f=S.leftFace
    · subst f;simp [xLeft]
    by_cases right : f=S.rightFace
    · subst f;simp [xRight]
    simp only [Finset.mem_insert,left,right,false_or]
    constructor
    · intro h
      have core : f.val⊆Q := T.full.symm ▸ (core_iff D f).mp (at_deep D dz h)
      have mixed : f∈DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,core⟩,by simp only [Finset.mem_insert,left,right,notCaps h,or_self,not_false_eq_true]⟩
      let t : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S):=⟨f,mixed⟩
      exact Finset.mem_image.mpr ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,((byFace t).mp h).symm⟩,rfl⟩
    · intro h
      obtain ⟨t,ht,e⟩:=Finset.mem_image.mp h
      exact e ▸ (byFace t).mpr (Finset.mem_filter.mp ht).2.symm
  have no (f : M.diagram.Face) (e : f=S.leftFace ∨ f=S.rightFace) : f∉B.image val := by
    rintro hx
    obtain ⟨t,_,et⟩:=Finset.mem_image.mp hx
    have excluded:=(Finset.mem_sdiff.mp t.prop).2
    rcases e with h|h
    · exact excluded (Finset.mem_insert.mpr (Or.inl (et.trans h)))
    · exact excluded (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (et.trans h))))
  have inject : Function.Injective val := Subtype.val_injective
  have card := DiskCovering.N30.Lower.B16.StarFaceGeometry.star_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dz).1)
  change (DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center z).card=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z at card
  rw [original,Finset.card_insert_of_notMem (show S.leftFace∉insert S.rightFace (B.image val) by
    simp only [Finset.mem_insert,not_or];exact ⟨S.distinct_faces,no _ (Or.inl rfl)⟩),
    Finset.card_insert_of_notMem (no _ (Or.inr rfl)),Finset.card_image_of_injective _ inject] at card
  change _=B.card+2
  omega

include T in
theorem degrees (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    let B:=bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S)
    let X:=red M P hk S C
    DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.x=(B.filter (fun s=>s.1∈X)).card+2 ∧
      DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D S.y=(B.filter (fun s=>s.1∉X)).card+2 := by
  let B:=bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S)
  let X:=red M P hk S C
  let role:=band M P hk S C
  have color:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveOriginalFaces.start_color M P T hk S C hm hb
  have all:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.all_bands M P hk S C
  have count (z : Fin M.diagram.m) (d : z=S.x ∨ z=S.y) (p : Band→Prop) [DecidablePred p]
      (flag : ∀f : ↥(DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.mixed M S),p (role f) ↔ (C.row f).deep=z) : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=(B.filter p).card+2 := by
    have filt : (deepFaces M P hk S C z).image role=B.filter p := by
      ext s
      constructor
      · intro hit
        obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp hit
        exact Finset.mem_filter.mpr ⟨DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.member M P hk S C f,(flag f).mpr (Finset.mem_filter.mp hf).2⟩
      · intro hit
        obtain ⟨h,present⟩:=Finset.mem_filter.mp hit
        dsimp only [B] at h
        obtain ⟨f,_,e⟩:=Finset.mem_image.mp (all.symm ▸ h)
        exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(flag f).mp (by dsimp only [role]; exact e.symm ▸ present)⟩,e⟩
    rw [←filt,Finset.card_image_of_injective _ (DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.bi M P hk S C)]
    exact count_star M P T hk S C z d
  refine ⟨count S.x (Or.inl rfl) _ color,count S.y (Or.inr rfl) _ ?_⟩
  intro f
  change (C.row f).start∉X ↔ (C.row f).deep=S.y
  constructor
  · intro h
    exact (C.row f).deep_eq.resolve_left (fun z=>h ((color f).mpr z))
  · intro h active
    exact S.xy (((color f).mp active).symm.trans h)

include T in
theorem ports (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveBare.changes (red M P hk S C)).image (site M P hk)={S.z,S.w} := by
  let X:=red M P hk S C
  let B:=bands (DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.active M P hk S)
  obtain ⟨left,right⟩:=degrees M P T hk S C hm hb
  have low (z : Fin M.diagram.m) (zdeep : z=S.x ∨ z=S.y) : 4≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z := by
    have d : z∈deepSites M.diagram.center := by rw [S.deep,Finset.mem_insert,Finset.mem_singleton];exact zdeep
    exact interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points z (mem_interiorSites.mp (Finset.mem_sdiff.mp d).1)
  have x:=low S.x (Or.inl rfl)
  have y:=low S.y (Or.inr rfl)
  obtain ⟨s,hs⟩:=Finset.card_pos.mp (show 0<(B.filter (fun b=>b.1∈X)).card by dsimp only [B, X]; omega)
  obtain ⟨t,ht⟩:=Finset.card_pos.mp (show 0<(B.filter (fun b=>b.1∉X)).card by dsimp only [B, X]; omega)
  have proper : X≠Finset.univ := fun e=>(Finset.mem_filter.mp ht).2 (e.symm ▸ Finset.mem_univ _)
  have inhabited : X.Nonempty := ⟨s.1,(Finset.mem_filter.mp hs).2⟩
  have two := of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp twelve_cyc X (Finset.mem_powerset.mpr (Finset.subset_univ _))) inhabited proper
  have inj : Function.Injective (site M P hk) := fun i j e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
  apply Finset.eq_of_subset_of_card_le (DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder.two_fans M P T hk S C hm hb).2
  rw [Finset.card_image_of_injective _ inj,Finset.card_pair S.zw]
  exact two

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveFanCounts
end
