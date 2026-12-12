module

public import DiskCovering.N27.Lower.Residual.PhaseBatchReplay.Kernel

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.PhaseBatchReplay

open DiskCovering.N27.Lower.Residual.ActualAugmentation DiskCovering.N27.Lower.Residual.SourcePathDomain DiskCovering.N27.Lower.Residual.PathDomain

theorem arm_eq {g : Geometry} (t : RodTable g) (e : g.Rod) : arm t e = g.rods.get e := by
  rcases t with ⟨rows,h⟩
  subst rows
  rfl

theorem ends_eq {g : Geometry} (t : RodTable g) (e : g.Rod) : ends t e = g.endpoints e := by
  simp only [ends, arm_eq, DiskCovering.N27.Lower.Residual.Geometry.endpoints]

theorem path_eq {d : Data} (t : RodTable d.geometry) (p : Path d) : path t p = p.check := by
  simp only [path, PathDomain.Path.check, PathDomain.Path.directedArm, ends_eq]
  congr

theorem pair_eq {d : Data} {B : Nat} (t : RodTable d.geometry) (p : PairRule d B) :
    pair t p = p.check := by
  simp only [pair, SourcePathDomain.PairRule.check, path_eq]

theorem ball_eq {d : Data} {B : Nat} (t : RodTable d.geometry) (p : BallRule d B) :
    ball t p = p.check := by
  simp only [ball, SourcePathDomain.BallRule.check, path_eq]

theorem rule_eq {d : Data} {B : Nat} (t : RodTable d.geometry) (r : Rule d B) :
    rule t r = r.check := by
  cases r <;> simp only [rule, SourcePathDomain.Rule.check, pair_eq, ball_eq]

theorem clique_eq {d : Data} (t : RodTable d.geometry) (q : CliqueRecipe d) : clique t q = q.check := by
  simp only [clique, Support, ActualAugmentation.CliqueRecipe.check, ActualAugmentation.PairSupport.Valid, arm_eq]
  congr

theorem augArm_eq {d a : Data} (old : RodTable d.geometry) (new : RodTable a.geometry)
    (t : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate d a) (e : a.Rod) :
    AugArm old new t e = t.ArmCheck e := by
  simp only [AugArm, ActualAugmentation.Certificate.ArmCheck, arm_eq, clique_eq]
  cases (a.geometry.rods.get e).1 with
  | anchor i => rfl
  | face f => cases t.recipe f <;> rfl

theorem augment_eq {d a : Data} (old : RodTable d.geometry) (new : RodTable a.geometry)
    (t : DiskCovering.N27.Lower.Residual.ActualAugmentation.Certificate d a) : augment old new t = t.check := by
  simp only [augment, ActualAugmentation.Certificate.check, augArm_eq]

theorem physical_eq {n f e k q r m : Nat} (s : DiskCovering.N27.Lower.Residual.SourcePhysical.Certificate n f e k q r m)
    (t : RodTable s.data.geometry) (target : ℚ) : physical s t target=s.check target := by
  simp only [physical, SourcePhysical.Certificate.check, Energy.Harmonic.RationalHarmonicCertificate.checkCached_eq, ends_eq]

theorem bounds_eq {n p c e : Nat} (s : DiskCovering.N27.Lower.Residual.PhaseBatchDomain.Certificate n p c e)
    (t : RodTable s.data.geometry) : bounds s t s.closure = s.check := by
  simp only [bounds, PhaseBatchDomain.Certificate.check, PhaseBatchDomain.Certificate.Valid, rule_eq]

theorem check_eq (s : DiskCovering.N27.Lower.Residual.PhaseBatch.Packed) (target : ℚ)
    (h : SourcePathDomain.Cyclic.check (s.dimension+1) = true) : check s target = s.check target := by
  have hb := bounds_eq s.pathCertificate (materialize s.augmentation.geometry)
  simp only [check, PhaseBatch.Packed.check, PhaseBatch.Packed.localCheck, physical_eq,
    hb, augment_eq, h, Bool.and_true, Bool.and_assoc]

end DiskCovering.N27.Lower.Residual.PhaseBatchReplay
