module

public import DiskCovering.N29.Lower.B15.Four.FirstExit
meta import DiskCovering.N29.Lower.B15.Four.FirstExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.HighStar
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (count total)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim cover_radius_pos positiveOwners tripleArea)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

/-- One complete original unit-circumradius angle simplex, including the negative coefficient. -/
theorem grid : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts (-125) 0 0 300000000=true:=by native_decide

theorem single {s : ℝ} (sp : 0<s) (unit : s*r≤1) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    {f : Finset (Fin n)} (fm : f∈D.labels.1) {z : Fin n} (zm : z∈f) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f≤3/10+5/4*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z:=by
  have two : (f.erase z).card=2:=by rw [Finset.card_erase_of_mem zm,(D.incidences.faces _ fm).1]
  obtain ⟨a,b,ab,eq⟩:=Finset.card_eq_two.mp two
  have am:=Finset.mem_erase.mp (show a∈f.erase z by rw [eq];simp)
  have bm:=Finset.mem_erase.mp (show b∈f.erase z by rw [eq];simp)
  have got:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical grid sp unit M T pos fm zm am.2 bm.2 am.1.symm bm.1.symm ab
  norm_num at got
  linarith only [got]

/-- Every original incident face is in the specified block. The sum uses the actual
star angles and counts the remaining faces only once. -/
theorem bill {s : ℝ} (sp : 0<s) (unit : s*r≤1) (M : CappedMinimum 29 n r d)
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) {F : FaceSet n}
    {z : Fin n} (no : z∉positiveOwners d) (sub : F⊆D.labels.1)
    (contains : D.labels.1.filter (fun f=>z∈f)⊆F) :
    (∑ f∈F,DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d f)≤
      13/10*(F.card:ℝ)-((neighbors D.labels.1 z).card:ℝ)+(5/2)*Real.pi:=by
  let S:=D.labels.1.filter (fun f=>z∈f)
  have sz : S.card=(neighbors D.labels.1 z).card:=(original_degree D no).2
  have angles : (∑ f∈S,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f z)=2*Real.pi:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M z no
  have star:=Finset.sum_le_sum (s:=S) (fun f hf=>single sp unit M T pos (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,angles] at star
  have more:=Finset.sum_le_sum (s:=F \ S) (fun f hf=>(DiskCovering.N29.Lower.Classification.OriginalScaled.cap sp unit M T (sub (Finset.mem_sdiff.mp hf).1)).trans
      (show (faceCap:ℝ)≤13/10 by norm_num [faceCap]))
  simp only [Finset.sum_const,nsmul_eq_mul] at more
  have size : ((F \ S).card:ℝ)+(S.card:ℝ)=F.card:=by exact_mod_cast Finset.card_sdiff_add_card_eq_card contains
  have total := Finset.sum_sdiff (f:=DiskCovering.N29.Lower.Classification.OriginalScaled.value s T d) contains
  change (∑ f∈F \ S,_)+(∑ f∈S,_)=_ at total
  rw [←sz]
  linarith only [star,more,total,size]

theorem max_degree {m : ℕ} {v : Fin m→Fin n} (M : CappedMinimum 29 n r d)
    (A : Autonomous d mark r D.labels Q) (all : Q∪positiveOwners d=Finset.univ)
    (sixteen : (central D Q).card=16) (stokes : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (lower : 8991/500*r^2<DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v) {z : Fin n} (deep : z∈deepSet D Q) :
    (neighbors D.labels.1 z).card≤10:=by
  let F:=central D Q
  have no : z∉positiveOwners d:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  have same : F.filter (fun f=>z∈f)=D.labels.1.filter (fun f=>z∈f):=by
    apply Finset.eq_of_subset_of_card_le
    · intro f h
      obtain ⟨fm,zm⟩:=Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp fm).1,zm⟩
    · rw [(original_degree D no).2,(block_degree D A all deep).2]
  obtain ⟨T,pos⟩:=D.incidences.recurs.original_orientation M
  have rp:=cover_radius_pos M.covering
  have incl : D.labels.1.filter (fun f=>z∈f)⊆F:=same ▸ Finset.filter_subset _ _
  have paid:=bill (inv_pos.mpr rp) (by simp [rp.ne']) M T pos no (F:=F) (Finset.filter_subset _ _) incl
  have total : (∑ f∈F,DiskCovering.N29.Lower.Classification.OriginalScaled.value r⁻¹ T d f)=(r⁻¹)^2*DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v:=by
    rw [shell_mass T pos (stokes T),Finset.mul_sum];rfl
  have count : F.card=16:=sixteen
  rw [total,count] at paid
  have lo:=mul_lt_mul_of_pos_left lower (sq_pos_of_pos (inv_pos.mpr rp))
  have cancel : (r⁻¹)^2*(8991/500*r^2)=8991/500:=by field_simp [rp.ne']
  rw [cancel] at lo
  by_contra! bad
  have nat : 11≤(neighbors D.labels.1 z).card:=by omega
  have degree : (11:ℝ)≤((neighbors D.labels.1 z).card:ℝ):=by exact_mod_cast nat
  norm_num only [Nat.cast_ofNat] at paid
  linarith only [degree,paid,lo,Real.pi_lt_d4]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.HighStar
