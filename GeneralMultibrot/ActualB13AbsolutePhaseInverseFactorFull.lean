/- Exact absolute-phase based inverse factor, retaining both
literal compositions and the entire earlier physical return.
This is the algebra used to reflect rank endpoint equality
through the local injective ring. Unverified. -/
module
public import GeneralMultibrot.ActualB13AbsolutePhaseRankForward
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻" => ball (0:ℂ) 1
set_option maxHeartbeats 1800000

theorem actual_absolute_phase_inverse_factor_full
    {f R₀ Rᵢ I G K:ℂ→ℂ}{p i q:ℕ}(hi:i≤p)(hq:0<q)
    (hf:Differentiable ℂ f)(hR₀:DifferentiableOn ℂ R₀ 𝔻)
    (hReg:∀z∈𝔻,deriv R₀ z≠0)
    (hId:DifferentiableOn ℂ I 𝔻)(hIm:MapsTo I 𝔻 𝔻)(hI0:I 0=0)
    (hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)(hG0:G 0=0)
    (hKd:DifferentiableOn ℂ K 𝔻)(hKm:MapsTo K 𝔻 𝔻)(hK0:K 0=0)
    (hI:∀z∈𝔻,f^[p] (R₀ (I z))=R₀ z)
    (hG:∀z∈𝔻,f^[p-i] (Rᵢ (G z))=R₀ z)
    (hK:∀z∈𝔻,f^[i] (R₀ (K z))=Rᵢ z):
    let J:=G∘(I^[q-1])
    DifferentiableOn ℂ J 𝔻∧MapsTo J 𝔻 𝔻∧J 0=0∧
      (∀z∈𝔻,K (J z)=(I^[q]) z)∧
      (∀z∈𝔻,Rᵢ (J z)=f^[i] (R₀ ((I^[q]) z)))∧
      ∀z∈𝔻,f^[p*q-i] (Rᵢ (J z))=R₀ z:=by
  intro J
  have Hp:i+(p-i)=p:=by omega
  have hFac:=actual_based_inverse_factor (f:=f) (R₀:=R₀) (Rmid:=Rᵢ) (R₁:=R₀)
    (I:=I) (J:=G) (K:=K) (a:=i) (b:=p-i) hf hR₀ hR₀ hReg hId hIm hI0
    hGd hGm hG0 hKd hKm hK0 (by rw[Hp];exact hI) hG hK
  have hIter:=actual_physical_inverse_iterate (F:=f^[p]) (R:=R₀) hId hIm hI0 hI (q-1)
  have hAll:=actual_absolute_phase_rank_inverse_forward hi hq hf hR₀ hReg hId hIm hI0
    hGd hGm hG0 hKd hKm hK0 hI hG hK
  refine ⟨hAll.1,hAll.2.1,hAll.2.2.1,?_,hAll.2.2.2,?_⟩
  · intro z hz
    change (K∘G) ((I^[q-1]) z)=(I^[q]) z
    exact (hFac (hIter.2.1 hz)).symm.trans (by
      conv_rhs => rw[show q=(q-1)+1 by omega,iterate_succ_apply'])
  · intro z hz
    have ht:p*q-i=p*(q-1)+(p-i):=by
      have H:p*q=p*(q-1)+p:=by
        rw[←Nat.mul_succ,show (q-1).succ=q by omega]
      omega
    rw[ht,iterate_add_apply]
    change f^[p*(q-1)] (f^[p-i] (Rᵢ (G ((I^[q-1]) z))))=R₀ z
    rw[hG _ (hIter.2.1 hz),iterate_mul]
    exact hIter.2.2.2 _ hz

end GeneralMultibrot.ActualNormalizedFilledEnd
