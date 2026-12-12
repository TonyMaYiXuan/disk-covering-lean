module

public import DiskCovering.N29.Lower.B15.Four.MeshPhysical
public import DiskCovering.N29.Lower.B16.K11.BoundaryDiscount
meta import DiskCovering.N29.Lower.B15.Four.MeshPhysical
meta import DiskCovering.N29.Lower.B16.K11.BoundaryDiscount

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners tripleArea)

open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open scoped BigOperators

abbrev Shape := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Shape
abbrev Face := DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.Face
abbrev Site := Fin 13

def sites (s : Shape) (f : Face) : Site × Site × Site :=
  DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.triangles.getD (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.rank s f) (0,0,0)

set_option maxHeartbeats 2000000 in
theorem names : ∀ s f, let t := sites s f
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt s f={t.1,t.2.1,t.2.2} := by native_decide

structure Row where
  u : ℤ
  v : ℤ
  w : ℤ
  roof : ℤ

def ok (h : Row) :=
  if h.u=0 ∧ h.v=0 ∧ h.w=0 then decide (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap≤(h.roof:ℚ)/10^9)
  else B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts h.u h.v h.w h.roof

structure Rows where
  first : ℤ
  second : ℤ
  fee : Face → Row

def weight (h : Rows) (j : Site) : ℤ := if j=11 then h.first else if j=12 then h.second else 0

def matchWeights (h : Rows) (H : Row) (t : Site × Site × Site) : Bool :=
  decide (H.u=weight h t.1 ∧ H.v=weight h t.2.1 ∧ H.w=weight h t.2.2)

def matchFace (h : Rows) (s : Shape) (f : Face) :=
  matchWeights h (h.fee f) (sites s f)

private theorem matchWeights_sound (h : Rows) (H : Row) (t : Site × Site × Site)
    (ok : matchWeights h H t=true) : H.u=weight h t.1 ∧ H.v=weight h t.2.1 ∧ H.w=weight h t.2.2 :=
  of_decide_eq_true ok

def piEdge (u : ℤ) : ℚ :=
  (if 0≤u then (3141592653589793238:ℚ) else 3141592653589793239)/10^18

def cost (h : Rows) : ℚ :=
  (∑ f,(h.fee f).roof:ℤ)/((10^9:Nat):ℚ) -
    ((h.first+h.second:ℤ):ℚ)*piEdge (h.first+h.second)/50

noncomputable section
open scoped Classical
variable {n : Nat} {d : Fin n → Point} {m : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {v o : S → Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {b : Bool} {a : S} {w : S → Nat}

private theorem lowerPi (p : ℤ) : (p:ℝ)*(piEdge p:ℝ) ≤ (p:ℝ)*Real.pi := by
  by_cases h : 0≤p
  · exact mul_le_mul_of_nonneg_left (by norm_num [piEdge,h]; linarith only [Real.pi_gt_d20]) (by exact_mod_cast h)
  · exact mul_le_mul_of_nonpos_left (by norm_num [piEdge,h]; linarith only [Real.pi_lt_d20]) (by exact_mod_cast (le_of_not_ge h))

private theorem single (H : Row) (paid : ok H=true) {s : ℝ} (sp : 0<s) (unit : s*r≤1)
    (M : CappedMinimum 29 n r d) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    {f : Finset (Fin n)} (hf : f∈D.labels.1) {i j k : Fin n} (mi : i∈f) (mj : j∈f) (mk : k∈f)
    (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f+(H.u:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f i/100+
      (H.v:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f j/100+(H.w:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f k/100≤(H.roof:ℝ)/10^9 := by
  by_cases zero : H.u=0 ∧ H.v=0 ∧ H.w=0
  · have ceil : DiskCovering.N29.Lower.Classification.OriginalArea.faceCap≤(H.roof:ℚ)/10^9 := by simpa [ok,zero] using paid
    simpa [zero.1,zero.2.1,zero.2.2] using (DiskCovering.N29.Lower.Classification.OriginalScaled.cap sp unit M T hf).trans (by exact_mod_cast ceil :
      (DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)≤(H.roof:ℝ)/10^9)
  · exact B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical (by simpa [ok,zero] using paid)
      sp unit M T pos hf mi mj mk ij ik jk

private theorem face_charge (F : Finset Site) (label : Site ↪ Fin n)
    (t : Site × Site × Site) (ab : t.1 < t.2.1) (bc : t.2.1 < t.2.2)
    (eq : F={t.1,t.2.1,t.2.2}) (h : Rows) (H : Row)
    (ok0 : H.u=weight h t.1 ∧ H.v=weight h t.2.1 ∧ H.w=weight h t.2.2)
    (paid : ok H=true) {scale : ℝ} (sp : 0<scale) (unit : scale*r≤1)
    (M : CappedMinimum 29 n r d) (T : Orientation D.labels) (pos : ∀ u,0<tripleArea d (T.val u))
    (hf : F.map label∈D.labels.1) :
    let g := F.map label
    let corner (j : Site) := DiskCovering.N29.Lower.Classification.OriginalAngles.corner d g (label j)
    let masked (j : Site) := if j∈F then corner j else 0
    DiskCovering.N29.Lower.Classification.OriginalScaled.value scale T d g+(h.first:ℝ)*masked 11/100+
      (h.second:ℝ)*masked 12/100 ≤ (H.roof:ℝ)/10^9 := by
  intro g corner masked
  have ac := lt_trans ab bc
  have mapmem (x : Site) (hx : x∈F) : label x ∈ g := Finset.mem_map.mpr ⟨_,hx,rfl⟩
  have ma : t.1∈F := eq.symm ▸ Finset.mem_insert_self _ _
  have mb : t.2.1∈F := eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mc : t.2.2∈F := eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have c := single (H) paid sp unit M T pos hf
    (mapmem t.1 ma) (mapmem t.2.1 mb) (mapmem t.2.2 mc)
    (label.injective.ne ab.ne) (label.injective.ne ac.ne) (label.injective.ne bc.ne)
  rw [ok0.1,ok0.2.1,ok0.2.2] at c
  have collect :
      (∑ j∈F,(weight h j:ℝ)*corner j) = (h.first:ℝ)*masked 11 + (h.second:ℝ)*masked 12 := by
    calc
      _ = ∑ j∈F,((if j=11 then (h.first:ℝ)*corner j else 0)+(if j=12 then (h.second:ℝ)*corner j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases l : j=11 <;> by_cases r' : j=12 <;> simp_all [weight]
      _ = _ := by simp [masked,Finset.sum_add_distrib,mul_ite]
  have ta : t.1≠t.2.1 := ab.ne
  have tb : t.2.1≠t.2.2 := bc.ne
  have tc : t.1≠t.2.2 := ac.ne
  rw [eq,Finset.sum_insert (by simp [ta,tc]),Finset.sum_insert (by simpa using tb),Finset.sum_singleton] at collect
  dsimp only [corner] at collect
  linarith only [c,collect]

attribute [local irreducible] sites DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt in
theorem shell_bound (B : Attached D Q v rfl) (Z : Placed W w b a) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (identity : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (h : Rows) (matched : ∀ f,matchFace h B.index f=true) (paid : ∀ f,ok (h.fee f)=true) :
    shellArea Z.z ≤ (cost h:ℝ)*(Root.cap:ℝ)^2 ∧ ∀ j : Site,11≤j.val →
      shellArea Z.z ≤ ((13*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount B.index j:ℚ):ℝ)*(Root.cap:ℝ)^2 := by
  let U : ℝ := Root.cap
  have Upos : 0<U := by norm_num [U,Root.cap]
  let inv := U⁻¹
  have unit : inv*r≤1 := by
    calc
      _ ≤ inv*U := mul_le_mul_of_nonneg_left cap (inv_nonneg.mpr Upos.le)
      _ = 1 := inv_mul_cancel₀ Upos.ne'
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  let faces := fun f : Face => (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt B.index f).map B.label
  have image : Finset.univ.image faces = onBlock D.labels.1 Q := by
    as_aux_lemma =>
      rw [←B.faces,←(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount.atlas B.index).2.2.2,Finset.image_image]; rfl
  have injective : Function.Injective faces := (Finset.map_injective B.label).comp (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.Discount.atlas B.index).2.2.1
  have mem (f : Face) : faces f ∈ D.labels.1 := by
    have hit : faces f ∈ onBlock D.labels.1 Q := by rw [←image];exact Finset.mem_image_of_mem _ (Finset.mem_univ f)
    exact (Finset.mem_filter.mp hit).1
  let angle := fun (f : Face) (j : Site) => DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (faces f) (B.label j)
  let masked := fun (f : Face) (j : Site) => if j∈DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt B.index f then angle f j else 0
  have turns (j : Site) (deep : 11≤j.val) : (∑ f,masked f j)=2*Real.pi := by
    as_aux_lemma =>
      have turn := B.angles j deep
      rw [←image,Finset.sum_filter,Finset.sum_image injective.injOn] at turn
      simpa [masked,angle,faces] using turn
  have charge (f : Face) :
      DiskCovering.N29.Lower.Classification.OriginalScaled.value inv T d (faces f)+(h.first:ℝ)*masked f 11/100+
        (h.second:ℝ)*masked f 12/100 ≤ ((h.fee f).roof:ℝ)/10^9 :=
    face_charge (DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Ports.faceAt B.index f) B.label (sites B.index f)
      (names B.index f).1 (names B.index f).2.1 (names B.index f).2.2 h (h.fee f)
      (matchWeights_sound h (h.fee f) (sites B.index f) (matched f)) (paid f)
      (inv_pos.mpr Upos) unit M T pos (mem f)
  have agg := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => charge f)
  simp only [Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,turns 11 (by decide),turns 12 (by decide)] at agg
  have st := identity T
  have sum : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly (d∘v) = ∑ f : Face,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faces f) := by
    as_aux_lemma =>
      have rot : ∀ j : S,finRotate 11 j=j+1 := by decide
      unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at st
      simp_rw [rot] at st
      unfold DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Shift.shellPoly
      simp only [Function.comp_apply,←Finset.sum_div]
      rw [st,Finset.sum_div,←image,Finset.sum_image injective.injOn]
      apply Finset.sum_congr rfl
      intro f _
      simp only [DiskCovering.N29.Lower.Classification.BlockStokes.mass,DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (mem f),abs_of_pos (pos ⟨_,mem f⟩)]
  have nonneg : 0 ≤ ∑ f : Face,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faces f) := by
    as_aux_lemma =>
      apply Finset.sum_nonneg
      intro f _
      simp only [DiskCovering.N29.Lower.Classification.OriginalArea.raw,dite_eq_left (mem f)]
      exact div_nonneg (pos _).le (by norm_num)
  have shell : shellArea Z.z ≤ ∑ f : Face,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faces f) :=
    (le_abs_self _).trans (by rw [shell_abs Z,sum,abs_of_nonneg nonneg])
  have bounds := lowerPi (h.first+h.second)
  push_cast at bounds
  simp only [DiskCovering.N29.Lower.Classification.OriginalScaled.value,←Finset.mul_sum] at agg
  have roof : inv^2 * (∑ f : Face,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faces f)) ≤ (cost h:ℝ) := by
    unfold cost
    push_cast
    linarith only [agg,bounds]
  have scale := mul_le_mul_of_nonneg_right roof (sq_nonneg U)
  have undo : inv^2 * (∑ f : Face,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faces f))*U^2 =
      ∑ f : Face,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faces f) := by dsimp only [inv];field_simp [Upos.ne']
  rw [undo] at scale
  refine ⟨shell.trans scale,?_⟩
  intro j hj
  have count : (onBlock D.labels.1 Q).card = 13 := by
    rw [←image,Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]
  have bill := B.starLoss j hj T pos
  rw [count,←image,Finset.sum_image injective.injOn] at bill
  have nonnegative : (0:ℝ) ≤ 13*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount B.index j:ℝ) := by
    as_aux_lemma =>
      unfold DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount
      split_ifs <;> norm_num [DiskCovering.N29.Lower.Classification.OriginalArea.faceCap]
  have capped := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ M.covering.1 cap 2) nonnegative
  push_cast
  have bill' : (∑ f : Face,DiskCovering.N29.Lower.Classification.OriginalArea.raw T d (faces f)) ≤
      (13*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-(DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.ObservedStar.amount B.index j:ℝ))*r^2 := by
    as_aux_lemma =>
      simpa only [Nat.cast_ofNat] using bill
  exact shell.trans (bill'.trans capped)

end
end DiskCovering.N29.Lower.B16.K11.Classification.SixteenRingCore.Eleven.Annular.CoreMesh
