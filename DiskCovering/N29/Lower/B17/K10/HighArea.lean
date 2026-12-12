module

public import DiskCovering.N29.Lower.B17.K10.PairedStar
public import DiskCovering.N29.Lower.Classification.FivePhysicalPrice
meta import DiskCovering.N29.Lower.Classification.FivePhysicalPrice
public import DiskCovering.N29.Lower.B17.K10.DeepRimData
meta import DiskCovering.N29.Lower.B17.K10.DeepRimData
meta import DiskCovering.N29.Lower.B17.K10.PairedStar

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.HighPair
open Exact.Interval.RationalTrig DiskCovering.N29.Lower.Classification.FivePrice

abbrev angleRate := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.starRate
abbrev allowance := DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.starAllowance
def support (e : Fin 3) (a b : ℚ) :=
  (409/120)*(sinRadianBounds ((a+b)/2)).2+(sinRadianBounds (a+b)).2/2-
  119/240+(119/240)*(cosRadianBounds (a+b)).2+3*(b-a)-angleRate.get e*a
def leaf (e : Fin 3) (a b : ℚ) := decide (|(a+b)/2|≤7 ∧ |a+b|≤7 ∧ support e a b≤allowance.get e)
def run (e : Fin 3) (a b : ℚ) (depth : ℕ) : Bool :=
  match depth with
  | 0 => leaf e a b
  | n+1 => leaf e a b || (run e a ((a+b)/2) n && run e ((a+b)/2) b n)
noncomputable def price (e : Fin 3) (θ : ℝ) := DiskCovering.N29.Lower.Classification.FivePrice.f θ+(289/120)*Real.sin θ-(119/120)*(Real.sin θ)^2-(angleRate.get e:ℝ)*θ

theorem check : ∀ e : Fin 3,0<angleRate.get e ∧ run e 0 (22/7) 17=true := by native_decide
theorem sound (e : Fin 3) {a b : ℚ} {θ : ℝ} (ab : (a:ℝ)≤θ ∧ θ≤b) (fuel : ℕ) (ok : run e a b fuel=true) :
    price e θ≤(allowance.get e:ℝ) := by
  have pay {a b : ℚ} (ab : (a:ℝ)≤θ ∧ θ≤b) (ok : leaf e a b=true) : price e θ≤(allowance.get e:ℝ) := by
    obtain ⟨mid,pair,ceil⟩:=of_decide_eq_true ok
    let m:=((a:ℝ)+b)/2
    have k : |θ-m|≤((b:ℝ)-a)/2 := by rw [abs_le];dsimp [m];constructor <;> linarith [ab.1,ab.2]
    have j : |2*θ-((a:ℝ)+b)|≤(b:ℝ)-a := by rw [abs_le];constructor <;> linarith [ab.1,ab.2]
    have s:=(le_abs_self _).trans ((Real.abs_sin_sub_sin_le θ m).trans k)
    have z:=(le_abs_self _).trans ((Real.abs_sin_sub_sin_le (2*θ) ((a:ℝ)+b)).trans j)
    have c:=(le_abs_self _).trans ((Real.abs_cos_sub_cos_le (2*θ) ((a:ℝ)+b)).trans j)
    have w:=(sinRadian_enclosed ((a+b)/2) mid).2
    have v:=(sinRadian_enclosed (a+b) pair).2
    have cosine:=(cosRadian_enclosed (a+b) pair).2
    have h : (support e a b:ℝ)≤allowance.get e := by exact_mod_cast ceil
    unfold support at h
    push_cast at w v cosine h
    dsimp [m] at s
    unfold price DiskCovering.N29.Lower.Classification.FivePrice.f
    have rate0 : 0<(angleRate.get e:ℝ) := by exact_mod_cast (check e).1
    have weight:=mul_le_mul_of_nonneg_left ab.1 rate0.le
    linarith only [Real.cos_two_mul_eq_one_sub (x:=θ),h,s,z,c,w,v,cosine,weight,ab.1,ab.2]
  induction fuel generalizing a b with
  | zero => exact pay ab ok
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with hit|next
    · exact pay ab hit
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp next
    by_cases h : θ≤(((a+b)/2:ℚ):ℝ)
    · exact ih ⟨ab.1,h⟩ l
    · exact ih ⟨le_of_not_ge h,ab.2⟩ r

theorem scalar (e : Fin 3) {θ γ A B z : ℝ} (h : Apex θ A z) (right : Apex γ B z) :
    A+B≤(allowance.get e:ℝ)+(angleRate.get e:ℝ)*θ := by
  obtain ⟨turn,R,R0,R1,side,area⟩:=h
  obtain ⟨other,T,T0,T1,shared,pay⟩:=right
  let u:=T*Real.sin γ
  let v:=T*Real.cos γ
  have S:=Real.sin_nonneg_of_nonneg_of_le_pi turn.1 turn.2
  have G:=Real.sin_nonneg_of_nonneg_of_le_pi other.1 other.2
  have non : 0≤u := mul_nonneg T0 G
  have unit : u^2+v^2≤1 := by
    dsimp [u,v];rw [mul_pow,mul_pow,←mul_add,Real.sin_sq_add_cos_sq,mul_one]
    simpa using pow_le_pow_left₀ T0 T1 2
  have qu : 119*u+120*v≤169 := by nlinarith only [sq_nonneg (120*u-119*v),unit,sq_nonneg (119*u+120*v-169)]
  have fact : u^2=(R*Real.sin θ)^2 := by unfold u;rw [mul_pow,mul_pow];linarith only [side,shared]
  have uθ : u≤Real.sin θ := by
    rw [(sq_eq_sq₀ non (mul_nonneg R0 S)).mp fact]
    simpa using mul_le_mul_of_nonneg_right R1 S
  have us : u≤1 := uθ.trans (Real.sin_le_one _)
  have reduced : B≤u*(T+v) := by
    unfold DiskCovering.N29.Lower.Classification.FivePrice.f at pay;rw [Real.sin_two_mul] at pay;dsimp [u,v];linarith only [pay]
  have top : B≤(289/120)*u-(119/120)*u^2 := by
    nlinarith only [reduced,mul_le_mul_of_nonneg_left T1 non,mul_le_mul_of_nonneg_left qu non]
  have mono:=mul_nonneg (sub_nonneg.mpr uθ) (show 0≤289/120-(119/120)*(u+Real.sin θ) by linarith only [us,Real.sin_le_one θ])
  have cap:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ R0 R1 2) (f_nonneg turn)
  have fee:=sound e (a:=0) (b:=22/7) (θ:=θ) ⟨by simpa using turn.1,by push_cast;linarith [turn.2,Real.pi_lt_d4]⟩ 17 (check e).2
  unfold price at fee
  nlinarith only [top,mono,area,cap,fee]

end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.HighPair
end

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim tripleArea)
open DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}

theorem PairedStar.high_edge (e : Fin 3) {x : Fin n} (S : PairedStar D x) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (f : ↥(StarSet D x)) :
    area T d f.val+area T d (S.opposite f)≤(HighPair.allowance.get e:ℝ)+(HighPair.angleRate.get e:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f.val x := by
  obtain ⟨real,xf⟩:=Finset.mem_filter.mp f.property
  have two : (f.val.erase x).card=2 := by rw [Finset.card_erase_of_mem xf,(D.incidences.faces _ real).1]
  obtain ⟨j,k,jk,edge⟩:=Finset.card_eq_two.mp two
  have jm : j∈f.val.erase x := edge.symm ▸ (by simp)
  have km : k∈f.val.erase x := edge.symm ▸ (by simp)
  obtain ⟨jx,jf⟩:=Finset.mem_erase.mp jm
  obtain ⟨kx,kf⟩:=Finset.mem_erase.mp km
  let g:=S.opposite f
  have actual : g∈D.labels.1:=S.actual f
  have pair : ({j,k}:Finset (Fin n))⊆g:=edge ▸ S.shared f
  have extra : ¬g⊆({j,k}:Finset (Fin n)) := by
    intro sub;have size:=Finset.card_le_card sub;rw [(D.incidences.faces _ actual).1,Finset.card_pair jk] at size;omega
  obtain ⟨i,ig,off⟩:=Finset.not_subset.mp extra
  have ne : i≠j ∧ i≠k := by simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using off
  exact HighPair.scalar e (DiskCovering.N29.Lower.Classification.FiveLink.corner_data M cap T pos real xf jf kf jx.symm kx.symm jk)
    (DiskCovering.N29.Lower.Classification.FiveLink.corner_data M cap T pos actual ig (pair (by simp)) (pair (by simp)) ne.1 ne.2 jk)

theorem PairedStar.high_area (e : Fin 3) {x : Fin n} (S : PairedStar D x) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) :
    (∑ f∈StarSet D x ∪ Finset.univ.image S.opposite,area T d f)≤
      ((neighbors D.labels.1 x).card:ℝ)*(HighPair.allowance.get e:ℝ)+(HighPair.angleRate.get e:ℝ)*(2*Real.pi) := by
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>S.high_edge e M cap T pos f)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_coe,
    nsmul_eq_mul,Finset.sum_coe_sort,S.degree] at all
  rw [Finset.sum_coe_sort (StarSet D x) (fun f => DiskCovering.N29.Lower.Classification.OriginalAngles.corner d f x),S.angles] at all
  rw [Finset.sum_union S.disjoint,Finset.sum_image S.opposite.injective.injOn]
  exact all

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen
