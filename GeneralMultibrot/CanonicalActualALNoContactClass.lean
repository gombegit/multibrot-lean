/-
Private general-degree Multibrot AL6.3, zero essential gaps and
no intermediate physical contact with the nonperiodic obstacles.
The actual fine and coarse real side labels are known from their
actual completed paths and complete landed ray census. If the
fine class is side-trivial or a hop, the complete old class is
also side-trivial or a hop. This uses genuine physical ray cuts
and exact old/fine lifted deck, not an assumed interval inclusion.
-/
module
public import GeneralMultibrot.CanonicalActualFineOneMarkTransfer
public import GeneralMultibrot.CanonicalActualALMarkSidePair

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000

/-- True nested one-hole pair no-contact AL class preservation,
from actual old rays lying in the complete actual fine ray census.
The fine/old endpoints need not be connected to radial access curves
or locally connected. The actual fine path and coarse lift are the
original normalized arc representatives with exact real deck. -/
theorem actual_AL_no_contact_same_or_adjacent {m:ℕ}{K A U:Set ℂ}
    (hK:IsCompact K)(hA:IsCompact A)(hU:IsOpen U)(hKA:K⊆A)(hAU:A⊆U)
    {φ θ ψ ξ P Q:ℂ→ℂ}{h k:ℝ}
    (EC:ExteriorPair K φ θ)(EF:ExteriorPair A ψ ξ)
    (C:AF (U\K) (𝓝ˢ K) Q k)(F:AF (U\A) (𝓝ˢ A) P h)
    (RC:ReflectedOrdinaryEnd θ Q k)(RF:ReflectedOrdinaryEnd ξ P h)
    (hCF:∀z∈S k,∀w∈S k,Q z=Q w→∃n:ℤ,w=z+n)
    (hFF:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (γ:Fin m→ℝ→ℂ)(γc:∀i,Continuous (γ i))(γzero:∀i,γ i 0∈K)
    (γone:∀i,γ i 1∈frontier U)(γmap:∀i,MapsTo (γ i) (Ioo 0 1) (U\A))
    (γout:∀i,∀t∈Ioc (0:ℝ) 1,γ i t∉A)(γinj:∀i,InjOn (γ i) (Ioo 0 1))
    (a:Fin m→ℝ)(hFine:∀i,Tendsto (ξ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (RF.axisPhase (a i))))
    (hDistinct:Injective (fun i=>RF.axisPhase (a i)))
    (MF MC:Set ℝ)(hFineMark:∀i,∀n:ℤ,a i+n∈MF)
    (hCoarse:∀x∈MC,∃i,Tendsto (θ∘γ i) (𝓝[>] (0:ℝ)) (𝓝 (RC.axisPhase x)))
    {a₀ b₀ a₁ b₁ c₀ d₀ c₁ d₁:ℝ}
    (hFa:Disjoint MF (Ioo a₀ b₀))(hFb:Disjoint MF (Ioo a₁ b₁))
    (hCa:c₀∈MC∧d₀∈MC∧Disjoint MC (Ioo c₀ d₀))
    (hCb:c₁∈MC∧d₁∈MC∧Disjoint MC (Ioo c₁ d₁))
    (α:ProperIdealPath h 0 0 (Ioo a₀ b₀) (Ioo a₁ b₁))
    (β:ProperIdealPath k 0 0 (Ioo c₀ d₀) (Ioo c₁ d₁))
    (hPhys:∀t∈Ioo (0:I) 1,P (α.path t)=Q (β.path t))
    (hHop:(a₀=a₁∧b₀=b₁)∨b₀=a₁∨b₁=a₀):
    (c₀=c₁∧d₀=d₁)∨d₀=c₁∨d₁=c₀:=by
  obtain ⟨l,u,ε,hε,hx,hy,hFew⟩:=actual_hop_padded_one_mark_interval α.start.1 α.finish.1 hFa hFb hHop
  have hOne:=actual_AL_fine_one_mark_coarse_transfer hK hA hU hKA hAU EC EF C F RC RF hCF hFF
    γ γc γzero γone γmap γout γinj a hFine hDistinct MF MC hFineMark hCoarse α β hPhys hε hx hy hFew
  exact actual_one_mark_same_or_adjacent hCa.1 hCa.2.1 hCb.1 hCb.2.1 hCa.2.2 hCb.2.2 β.start.1 β.finish.1 hOne

end GeneralMultibrot.CanonicalFullContinuum
