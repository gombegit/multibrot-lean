-- Changed for the MLC project (port to Lean 4.36.0); see ported/CHANGES.md
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique

public section

-- Upstreaming status: seems ready to go; lemmas are usually analogues of existing mathlib lemmas
-- Sometimes, mathlib lemmas need to be renamed along with upstreaming this.
-- The lemmas from the last section should maybe be distributed to different files

noncomputable section

open AddCommGroup Set Function AddSubgroup TopologicalSpace

open Topology

variable {𝕜 B : Type*} [AddCommGroup 𝕜] [LinearOrder 𝕜] [IsOrderedAddMonoid 𝕜]

namespace AddCircle

section Periodic

variable [Archimedean 𝕜] {p : 𝕜} [hp : Fact (0 < p)] (a a' : 𝕜) {f : 𝕜 → B} (hf : f.Periodic p)
include hf

-- The periodic evaluation lemmas were upstreamed to Mathlib v4.37.1.
-- Retain the three local wrapper names and their argument order.
theorem liftIco_eq_liftIco : liftIco p a f = liftIco p a' f :=
  liftIco_eq_liftIco_of_periodic hf a a'

theorem liftIoc_eq_liftIoc : liftIoc p a f = liftIoc p a' f :=
  liftIoc_eq_liftIoc_of_periodic hf a a'

theorem liftIco_eq_liftIoc : liftIco p a f = liftIoc p a' f :=
  liftIco_eq_liftIoc_of_periodic hf a a'

end Periodic

section

variable {𝕜 : Type*} [Field 𝕜] {p q : 𝕜}

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

variable [TopologicalSpace 𝕜] [OrderTopology 𝕜]

lemma measurePreserving_equivAddCircle {p q : ℝ} [hp : Fact (0 < p)] [hq : Fact (0 < q)] :
    MeasureTheory.MeasurePreserving (⇑(AddCircle.equivAddCircle p q hp.out.ne' hq.out.ne'))
      AddCircle.haarAddCircle AddCircle.haarAddCircle :=
  AddMonoidHom.measurePreserving (continuous_equivAddCircle _ _ hp.out.ne' hq.out.ne')
    (equivAddCircle p q (hp.out.ne') (hq.out.ne')).surjective (by simp)

end

end AddCircle


-- NOTICE OF MODIFICATION: Modified for this Multibrot formalization. See ported/CHANGES.md.
