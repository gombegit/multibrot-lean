/- SOURCE ONLY. The nonfixed channel has a literal old rank,
not a newly numbered representative. One actual based inverse
from the retained pin square determines the entire rectangle by
local lift uniqueness at exterior points. -/
module
public import GeneralMultibrot.ActualB13PartialRankCapPinnedRectangle
public import GeneralMultibrot.ActualB13RawRankCensus
public import GeneralMultibrot.ActualB13RetainedB10PinRectangle
public import GeneralMultibrot.ActualB13ActualTuplePinSquaresSheetForward
public import GeneralMultibrot.ActualB13FiniteGlobalDividerBridges
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualCircleEnergySeparation (childPhase)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 6000000

theorem actual_retained_rectangle_all_child_phase
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinRectangle X n ϑ Emax)
    (i:Fin (T.p n))(j:Fin (T.q n)){J:ℂ→ℂ}
    (hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)
    (hF:∀z∈𝔻,(V.W n i).Φ (J z)=(criticalIter d c)^[i.val]
      ((V.W n (b13PinZero T n)).Φ (((V.full n (b13PinZero T n)).data.Dyn.G^[T.q n-j.val]) z)))
    (hReturn:∀z∈𝔻,(criticalIter d c)^[T.p (n+1)-(T.child n i j).val] ((V.W n i).Φ (J z))=
      (V.W n (b13PinZero T n)).Φ z):
    let P:=T.p (n+1)
    let S:=Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1
    let Z:=J∘R.base.D∘R.base.returned
    MapsTo Z S 𝔻∧ContinuousOn Z S∧
      ∀z∈S,(V.W n i).Φ (Z z)=physicalStrip hd c
        (z.2/(d:ℝ)^(P-(T.child n i j).val),(z.1+R.base.k)/(d:ℝ)^(P-(T.child n i j).val)):=by
  intro P S Z
  let W₀:=V.W n (b13PinZero T n)
  let Wᵢ:=V.W n i
  let r:=T.q n-j.val
  let Gdyn:=(V.full n (b13PinZero T n)).data.Dyn.G
  let A:=T.cell (n+1)
  let R₀:=R.base
  have hZm:MapsTo Z S 𝔻:=hJm.comp (R₀.Dmaps.comp R₀.returnedMap)
  have hZc:ContinuousOn Z S:=hJd.continuousOn.comp
    (R₀.Ddiff.continuousOn.comp R.retCont R₀.returnedMap) (R₀.Dmaps.comp R₀.returnedMap)
  let hp:GeneralMultibrot.CanonicalHyperbolic.Univ Wᵢ.Ω Wᵢ.p:=
    ⟨Wᵢ.cover.diff,Wᵢ.cover.maps,Wᵢ.cover.deriv_ne,Wᵢ.cover.lift⟩
  obtain ⟨hPd,_⟩:=actual_filled_projection_regular Wᵢ.A Wᵢ.D hp sdiff_subset
  have hPc:ContinuousOn (Wᵢ.Φ∘Z) S:=hPd.continuousOn.comp hZc hZm
  have hBack:∀z∈S,(criticalIter d c)^[P-(T.child n i j).val] (Wᵢ.Φ (Z z))=physicalStrip hd c (z.2,z.1):=by
    intro z hz
    change (criticalIter d c)^[P-(T.child n i j).val] (Wᵢ.Φ (J (R₀.D (R₀.returned z))))=_
    rw[hReturn _ (R₀.Dmaps (R₀.returnedMap hz))]
    change W₀.σ (W₀.p (R₀.D (R₀.returned z)))=_
    rw[R₀.Ddeck _ (R₀.returnedMap hz)]
    exact R₀.returnedPhysical _ hz
  have hHalf:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have hr:0<r:=Nat.sub_pos_of_lt j.isLt
  have hrq:r≤T.q n:=Nat.sub_le _ _
  have hPt:(R₀.β,1/2)∈S:=⟨R₀.betaI,hHalf⟩
  let e:ℕ:=(T.child n i j).val
  let m:ℕ:=T.p n*j.val
  have he:e=m+i.val:=by
    dsimp[e,m,Tower.child,childPhase]
    rw[Nat.mul_comm j.val (T.p n)]
  have hEq:T.q n-r=j.val:=by
    have hj:=j.isLt
    dsimp[r];omega
  have hm:m≤P:=by
    dsimp[m,P];change T.p n*j.val≤T.p n*T.q n
    exact Nat.mul_le_mul_left _ j.isLt.le
  have heP:e≤P:=(T.child n i j).isLt.le
  have hPin₀:W₀.Φ ((Gdyn^[r]) (R₀.raw (R₀.β,1/2)))=
        physicalStrip hd c ((d:ℝ)^m*((1/2)/(d:ℝ)^P),(d:ℝ)^m*R₀.α):=by
    rw[←R₀.lift r hrq hr.ne' _ hHalf]
    have h:=R₀.ray r hrq _ hHalf
    have hExp:T.p n*(T.q n-r)=T.p n*j.val:=by rw[hEq]
    simpa[hr.ne',hExp,P,m,show T.p (n+1)=T.p n*T.q n from rfl] using h
  have hD:(d:ℝ)^P=(d:ℝ)^e*(d:ℝ)^(P-e):=by
    rw[←pow_add,show e+(P-e)=P by omega]
  have hMul:(d:ℝ)^i.val*(d:ℝ)^m=(d:ℝ)^e:=by
    rw[←pow_add,he,Nat.add_comm]
  have hPin:Wᵢ.Φ (Z (R₀.β,1/2))=
      physicalStrip hd c ((1/2)/(d:ℝ)^(P-e),(R₀.β+R₀.k)/(d:ℝ)^(P-e)):=by
    change Wᵢ.Φ (J (R₀.D (R₀.returned (R₀.β,1/2))))=_
    rw[hF _ (R₀.Dmaps (R₀.returnedMap hPt)),R₀.Dfirst _ hHalf,hPin₀,
      physicalStrip_iterate hd hc.1 (by positivity) i.val]
    congr 1
    apply Prod.ext
    · change (d:ℝ)^i.val*((d:ℝ)^m*((1/2)/(d:ℝ)^P))=_
      rw[←mul_assoc,hMul,hD];field_simp
    · change (d:ℝ)^i.val*((d:ℝ)^m*R₀.α)=_
      have hβ:R₀.β=(d:ℝ)^P*R₀.α-R₀.k:=R₀.beta
      rw[←mul_assoc,hMul,hβ,sub_add_cancel,hD];field_simp
  exact ⟨hZm,hZc,actual_pinned_exterior_rectangle hd hc.1 (Wᵢ.Φ∘Z) hPc hBack hPt hPin⟩


end GeneralMultibrot.ActualNormalizedFilledEnd
