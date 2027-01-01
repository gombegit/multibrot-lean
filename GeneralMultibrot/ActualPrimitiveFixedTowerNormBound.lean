/- A true first-exit coefficient inherits the uniform norm of its
actual compact seed. This bound is obtained from the literal Tower,
not a hidden uniform quasiconformality hypothesis. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
public import GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
namespace GeneralMultibrot.ActualPrimitiveFixedTowerNormBound
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem actual_fixed_tower_normBound
    {Q:ℂ→ℂ}{A K:Set ℂ}(hK:IsCompact K){β:BeltramiCoeff}:
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀(u:C(K,ℂ)),Tower Q A (refRotation Q) (seedExt u) β.μ→
      β.normInf≤‖u‖:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro u hT
  have hSeed(z:ℂ):‖seedExt u z‖≤‖u‖:=by
    by_cases hz:z∈K
    · rw[show seedExt u z=u ⟨z,hz⟩ from seedExt_mem u ⟨z,hz⟩]
      exact u.norm_coe_le_norm _
    · rw[seedExt_out _ hz,norm_zero]
      exact norm_nonneg _
  have hFinite:∀n z,Q^[n] z∉A→‖β.μ z‖≤‖u‖:=by
    intro n
    induction n with
    | zero=>intro z hz;rw[hT.out z hz];exact hSeed z
    | succ n ih=>
      intro z hz
      by_cases hi:z∈A
      · have hNext:Q^[n] (Q z)∉A:=by rwa[←iterate_succ_apply]
        rw[hT.inn z hi,norm_mul]
        exact (mul_le_mul (refRotation_bound Q z) (ih _ hNext) (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
      · rw[hT.out z hi];exact hSeed z
  have hPt:∀z,‖β.μ z‖≤‖u‖:=by
    intro z
    by_cases hs:∀n,Q^[n] z∈A
    · rw[hT.stay z hs,norm_zero];exact norm_nonneg _
    · push_neg at hs;obtain ⟨n,hn⟩:=hs;exact hFinite n z hn
  have hb:eLpNormEssSup β.μ volume≤ENNReal.ofReal ‖u‖:=
    eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hPt)
  unfold BeltramiCoeff.normInf
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))
end GeneralMultibrot.ActualPrimitiveFixedTowerNormBound
