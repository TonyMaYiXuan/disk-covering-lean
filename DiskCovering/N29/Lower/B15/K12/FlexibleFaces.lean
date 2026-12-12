module

public import DiskCovering.N29.Lower.B15.JoinedPairLedger

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair.First
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First (Endpoints charge)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (count)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch diskEdges onBlock ownerShell positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.Classification.B17Unit22 B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelveStar
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}

def effective_at (slotFee : ℝ) (ticks paired : ℤ) : ℝ := max ((ticks:ℝ)/10^9) ((paired:ℝ)/1000-slotFee)
def amount_at (C : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.Tariff) (slotFee fixed : ℝ) (f : Finset (Fin n)) (x y : Fin n) : ℝ :=
  if x∈f then (if y∈f then (C.joint:ℝ)/10^9 else effective_at slotFee C.da C.pa)
  else (if y∈f then effective_at slotFee C.db C.pb else fixed)

theorem single_at (slotFee : ℝ) {rate paired grid : ℤ} (mesh : Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.accepts rate 0 0 grid=true)
    (fee : ∀ φ : ℝ,0≤φ → φ≤Real.pi/2 → Endpoints rate paired φ)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size)
    {x : Fin n} (deep : x∈Q\shell Q (positiveOwners d) D.labels.1) {f : Finset (Fin n)}
    (fm : f∈onBlock D.labels.1 Q) (xf : x∈f) :
    DiskCovering.N29.Lower.Classification.OriginalArea.area T d f+(∑ i∈slots P f,pay T (outerFace P i))+((rate:ℝ)/100)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x≤
      effective_at slotFee grid paired+((slots P f).card:ℝ)*(slotFee) := by
  have N:=one_slot P cycle (Finset.mem_filter.mp fm).1 deep xf
  by_cases empty : (slots P f).card=0
  · have two : (f.erase x).card=2:=by rw [Finset.card_erase_of_mem xf,(D.incidences.faces _ (Finset.mem_filter.mp fm).1).1]
    obtain ⟨i,j,ij,ijset⟩:=Finset.card_eq_two.mp two
    have im:=Finset.mem_erase.mp (show i∈f.erase x by rw [ijset];simp)
    have jm:=Finset.mem_erase.mp (show j∈f.erase x by rw [ijset];simp)
    have qp : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
    have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1:=by norm_num [Root.cap] at cap;norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [cap]
    have bill:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical mesh qp unit M T pos (Finset.mem_filter.mp fm).1 xf im.2 jm.2 im.1.symm jm.1.symm ij
    rw [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.original_area T (Finset.mem_filter.mp fm).1] at bill
    rw [Finset.card_eq_zero.mp empty];simp only [Finset.sum_empty,add_zero,Finset.card_empty,Nat.cast_zero,zero_mul]
    have e : (grid:ℝ)/10^9≤effective_at slotFee grid paired:=le_max_left _ _
    norm_num at bill; nlinarith only [bill,e]
  · obtain ⟨i,side⟩:=Finset.card_eq_one.mp (show (slots P f).card=1 by omega)
    have src:=(Finset.mem_filter.mp (show i∈slots P f by rw [side];simp)).2
    have away (j) : x≠P.vertices j := by
      intro e
      apply (Finset.mem_sdiff.mp deep).2
      change x∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
      rw [e,←P.vertex_set]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have bound:=DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelveStar.PairCap.actual (rate:=(rate:ℝ)/100) (roof:=(paired:ℝ)/1000)
      fee P A M cap T pos cycle i (src.symm ▸ xf) (away _) (away _)
    rw [src] at bound
    have e : (paired:ℝ)/1000-slotFee≤effective_at slotFee grid paired:=le_max_right _ _
    rw [side];norm_num;linarith only [bound,e]

theorem invoice_at (C : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwelvePair.First.Tariff) (slotFee fixed : ℝ)
    (limit : ∀ m : ℕ, m≤2 → 13/10+(m:ℝ)*(2743/5000)≤fixed+(m:ℝ)*slotFee) (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size)
    {x y : Fin n} (hx : x∈Q\shell Q (positiveOwners d) D.labels.1) (hy : y∈Q\shell Q (positiveOwners d) D.labels.1)
    (ne : x≠y) {f : Finset (Fin n)} (fm : f∈onBlock D.labels.1 Q) :
    pay T f+(∑ i∈slots P f,pay T (outerFace P i))+charge (d:=d) f x C.a+charge (d:=d) f y C.b≤
      amount_at C slotFee fixed f x y+((slots P f).card:ℝ)*(slotFee) := by
  have dis : Disjoint f (positiveOwners d):=Finset.disjoint_left.mpr
    fun z h=>Finset.disjoint_left.mp A.nonowners ((Finset.mem_filter.mp fm).2 h)
  have raw : pay T f=DiskCovering.N29.Lower.Classification.OriginalArea.area T d f:=by simp [pay,DiskCovering.N29.Lower.Classification.FifteenOuter.ownerAngle,Finset.disjoint_iff_inter_eq_empty.mp dis]
  by_cases xf : x∈f <;> by_cases yf : y∈f
  · have sub : ({x,y}:Finset (Fin n))⊆f :=
      Finset.insert_subset_iff.mpr ⟨xf,Finset.singleton_subset_iff.mpr yf⟩
    have sites : ({x,y}:Finset (Fin n))⊆Q\shell Q (positiveOwners d) D.labels.1 :=
      Finset.insert_subset_iff.mpr ⟨hx,Finset.singleton_subset_iff.mpr hy⟩
    have count:=(D.incidences.faces _ (Finset.mem_filter.mp fm).1).1
    have sz:=Finset.card_pair ne
    obtain ⟨z,zf,ze⟩:=Finset.not_subset.mp (show ¬f⊆({x,y}:Finset (Fin n)) by intro h;have:=Finset.card_le_card h;omega)
    have zx : z≠x:=fun e=>ze (e.symm ▸ Finset.mem_insert_self x {y})
    have zy : z≠y:=fun e=>ze (e.symm ▸ Finset.mem_insert_of_mem (b := x) (Finset.mem_singleton_self y))
    have blank:=no_slot P cycle (Finset.mem_filter.mp fm).1 sub sites (by omega)
    have qp : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
    have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1:=by norm_num [Root.cap] at cap;norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [cap]
    have bound:=Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical C.sharedMesh qp unit M T pos (Finset.mem_filter.mp fm).1 zf xf yf zx zy ne
    rw [Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.original_area T (Finset.mem_filter.mp fm).1] at bound
    rw [raw,blank];simp only [charge,amount_at,ite_eq_left xf,ite_eq_left yf,Finset.sum_empty,Finset.card_empty,Nat.cast_zero,
      zero_mul,add_zero]
    norm_num at bound; nlinarith only [bound]
  · simpa only [raw,charge,amount_at,ite_eq_left xf,ite_eq_right yf,add_zero] using
      single_at slotFee C.leftMesh C.leftSide P A M cap T pos cycle hx fm xf
  · simpa only [raw,charge,amount_at,ite_eq_right xf,ite_eq_left yf,add_zero] using
      single_at slotFee C.rightMesh C.rightSide P A M cap T pos cycle hy fm yf
  · have pure := cluster_cost P A M cap T pos cycle f fm
    have fit := limit (slots P f).card (slots_le_two P (Finset.mem_filter.mp fm).1 cycle)
    simp only [charge,amount_at,ite_eq_right xf,ite_eq_right yf,add_zero]
    norm_num [DiskCovering.N29.Lower.Classification.AnnularPrice.clusterUnit] at pure
    linarith only [pure,fit]

end
end DiskCovering.N29.Lower.B15.K12.Classification.OwnerAnnulus.Fifteen.TwelvePair.First
