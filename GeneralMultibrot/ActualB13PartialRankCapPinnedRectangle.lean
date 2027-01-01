/- SOURCE ONLY. The nonfixed channel has a literal old rank,
not a newly numbered representative. One actual based inverse
from the retained pin square determines the entire rectangle by
local lift uniqueness at exterior points. -/
module
public import GeneralMultibrot.ActualB13AuxiliarySelectedRawChannel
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
open GeneralMultibrot.ActualCriticalPairPuzzleItinerary (criticalOrbit_in_filled_of_connected)
open GeneralMultibrot.ActualTubeSheetSelection (physical_turn)
open GeneralMultibrot.LittleReturnGeometry (littleFill)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 6000000

theorem actual_selected_channel_literal_rank {d N:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈multibrotSet d){A B H:ℝ}{Q W:Set ℂ}
    (R:RawRankCensus hd c N a A B H Q W)(hB:B<A+1)
    (hReg:a∉criticalValueSet d c N){u:ℂ}{U V:ℝ}{k:ℤ}
    (hu:u∈Q)(huF:(criticalIter d c)^[N] u=a)
    (hUL:U∈landingAngles d hd c u)(hU:A≤U)(hUV:U<V)(hV:V≤B)
    (hEqU:(d:ℝ)^N*U=A+k)(hEqV:(d:ℝ)^N*V=B+k):
    ∃j:Fin d,R.v j=u∧R.Uall j=U∧R.Vall j=V∧R.k j=k:=by
  obtain ⟨j,hj⟩:=R.vFiber.symm ▸ (show u∈{z|z∈Q∧(criticalIter d c)^[N] z=a} from ⟨hu,huF⟩)
  have hD:0<(d:ℝ)^N:=by positivity
  have hDer:=iterate_deriv_ne_zero hd c N (show (criticalIter d c)^[N] u∉criticalValueSet d c N by rwa[huF])
  have hμ:cycleMultiplier d c u N≠0:=by rwa[←deriv_iterate_eq_cycleMultiplier]
  have hA:(phaseAngle U)^(d^N)=phaseAngle A:=by
    rw[←phaseAngle_pow,show ((d^N:ℕ):ℝ)=(d:ℝ)^N by norm_cast,hEqU,phaseAngle_add_int]
  have hR:(phaseAngle (R.Uall j))^(d^N)=phaseAngle A:=by
    rw[←phaseAngle_pow,show ((d^N:ℕ):ℝ)=(d:ℝ)^N by norm_cast,R.left,phaseAngle_add_int]
  have hPhase:phaseAngle (R.Uall j)=phaseAngle U:=landing_power_injective hd (globalChart d hd) hc hμ
    (norm_phaseAngle _) (norm_phaseAngle _) (hj ▸ R.vLand j) hUL (hR.trans hA.symm)
  have hRank:R.Uall j=U:=actual_rank_angle_phase_inj hB
    ⟨(R.bounds j).1,(R.bounds j).2.1.le.trans (R.bounds j).2.2⟩ ⟨hU,hUV.le.trans hV⟩ hPhase
  have hK:R.k j=k:=by
    have e:=R.left j
    rw[hRank,hEqU] at e
    exact_mod_cast (show (R.k j:ℝ)=k by linarith)
  have hRight:R.Vall j=V:=by
    apply mul_left_cancel₀ hD.ne'
    rw[R.right,hK,hEqV]
  exact ⟨j,hj,hRank,hRight,hK⟩

/-- Extend the one retained physical pin to the actual returned
rectangle. Every point is genuinely exterior; no global
injectivity of the polynomial or disk projection is assumed. -/
theorem actual_pinned_exterior_rectangle {d N:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈multibrotSet d){A B:ℝ}{k:ℤ}
    (F:ℝ×ℝ→ℂ)(hF:ContinuousOn F (Icc A B×ˢIoo (0:ℝ) 1))
    (hBack:∀z∈Icc A B×ˢIoo (0:ℝ) 1,(criticalIter d c)^[N] (F z)=physicalStrip hd c (z.2,z.1))
    {z₀:ℝ×ℝ}(hz₀:z₀∈Icc A B×ˢIoo (0:ℝ) 1)
    (hPin:F z₀=physicalStrip hd c (z₀.2/(d:ℝ)^N,(z₀.1+k)/(d:ℝ)^N)):
    ∀z∈Icc A B×ˢIoo (0:ℝ) 1,F z=physicalStrip hd c (z.2/(d:ℝ)^N,(z.1+k)/(d:ℝ)^N):=by
  let C:=Icc A B×ˢIoo (0:ℝ) 1
  let D:ℝ:=(d:ℝ)^N
  let g:=fun z:ℝ×ℝ=>physicalStrip hd c (z.2/D,(z.1+k)/D)
  have hD:0<D:=by positivity
  have hg:ContinuousOn g C:=(continuousOn_physicalStrip hd hc).comp (by fun_prop)
    (fun z hz=>div_pos hz.2.1 hD)
  have hgB:∀z∈C,(criticalIter d c)^[N] (g z)=physicalStrip hd c (z.2,z.1):=by
    intro z hz
    rw[show g z=physicalStrip hd c (z.2/D,(z.1+k)/D) from rfl,physicalStrip_iterate hd hc (div_pos hz.2.1 hD) N]
    rw[show (d:ℝ)^N=D from rfl,show D*(z.2/D)=z.2 by field_simp,
      show D*((z.1+k)/D)=z.1+k by field_simp,physical_turn]
  have hLoc:∀z∈C,∃U:Set ℂ,IsOpen U∧F z∈U∧InjOn ((criticalIter d c)^[N]) U:=by
    intro z hz
    have hNo:physicalStrip hd c (z.2,z.1)∉criticalValueSet d c N:=by
      apply not_mem_criticalValueSet_iff.2
      intro j hj hJ he
      have hG:=physicalStrip_green hd hc (q:=(z.2,z.1)) hz.2.1
      rw[he,greenPotential_zero_of_mem_filled hd (criticalOrbit_in_filled_of_connected hd hc j)] at hG
      exact hz.2.1.ne' hG.symm
    have hReg:=iterate_deriv_ne_zero hd c N (show (criticalIter d c)^[N] (F z)∉criticalValueSet d c N by rwa[hBack z hz])
    have hStrict:HasStrictDerivAt ((criticalIter d c)^[N]) (deriv ((criticalIter d c)^[N]) (F z)) (F z):=
      ((iterate_holo d c N).analyticAt (F z)).hasStrictDerivAt
    have hInv:=hStrict.hasStrictFDerivAt_equiv hReg
    exact ⟨_,(hInv.toOpenPartialHomeomorph _).open_source,hInv.mem_toOpenPartialHomeomorph_source,
      (hInv.toOpenPartialHomeomorph _).injOn⟩
  exact local_lift_eq (isPreconnected_Icc.prod isPreconnected_Ioo) hF hg hLoc
    (fun z hz=>(hBack z hz).trans (hgB z hz).symm) hz₀ hPin

/-- A fixed based inverse of a holomorphic regular projection
is unique on the whole disk; the actual point 0 is the pin. -/
theorem actual_based_phase_inverse_eq
    {F R₀ Rᵢ J K:ℂ→ℂ}(hF:Differentiable ℂ F)
    (hRi:DifferentiableOn ℂ Rᵢ 𝔻)
    (hRreg:∀z∈𝔻,deriv R₀ z≠0)
    (hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)(hJ0:J 0=0)
    (hKd:DifferentiableOn ℂ K 𝔻)(hKm:MapsTo K 𝔻 𝔻)(hK0:K 0=0)
    (hJ:∀z∈𝔻,F (Rᵢ (J z))=R₀ z)
    (hK:∀z∈𝔻,F (Rᵢ (K z))=R₀ z):
    EqOn J K 𝔻:=by
  have hLoc:∀z∈𝔻,∃V:Set ℂ,IsOpen V∧J z∈V∧InjOn (F∘Rᵢ) V:=by
    intro z hz
    have hZ:=hJm hz
    have hD:DifferentiableOn ℂ (F∘Rᵢ) 𝔻:=hF.comp_differentiableOn hRi
    have hAn:AnalyticAt ℂ (F∘Rᵢ) (J z):=hD.analyticOnNhd isOpen_ball _ hZ
    have hReg:deriv (F∘Rᵢ) (J z)≠0:=by
      have hDer:=((hD.differentiableAt (isOpen_ball.mem_nhds hZ)).hasDerivAt.comp z
        ((hJd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)).deriv
      have hEq:((F∘Rᵢ)∘J)=ᶠ[𝓝 z]R₀:=Filter.mem_of_superset (isOpen_ball.mem_nhds hz) hJ
      rw[hEq.deriv_eq] at hDer
      intro h;rw[h,zero_mul] at hDer;exact hRreg _ hz hDer
    have hInv:=hAn.hasStrictDerivAt.hasStrictFDerivAt_equiv hReg
    exact ⟨_,(hInv.toOpenPartialHomeomorph _).open_source,hInv.mem_toOpenPartialHomeomorph_source,
      (hInv.toOpenPartialHomeomorph _).injOn⟩
  exact local_lift_eq (convex_ball (0:ℂ) 1).isPreconnected hJd.continuousOn hKd.continuousOn hLoc
    (fun z hz=>(hJ z hz).trans (hK z hz).symm) (mem_ball_self one_pos) (hJ0.trans hK0.symm)

/-- The actual pinned rectangle projects to the true partial
cap in every old phase. The proper points (not the terminal
child divider) are in the SAME retained covering disk. -/
theorem actual_partial_rank_cap_projection
    {d N i:ℕ}(hd:2≤d)(hi:i≤N){c u a:ℂ}(hc:c∈multibrotSet d)
    {A B U α:ℝ}{k:ℤ}
    (hU:(d:ℝ)^N*U=A+k)(hα:U<α)(hUpper:(d:ℝ)^N*α≤B+k)
    {P:ℂ→ℂ}{Z:ℝ×ℝ→ℂ}
    (hZm:MapsTo Z (Icc A B×ˢIoo (0:ℝ) 1) 𝔻)
    (hPhys:∀z∈Icc A B×ˢIoo (0:ℝ) 1,P (Z z)=
      physicalStrip hd c (z.2/(d:ℝ)^(N-i),(z.1+k)/(d:ℝ)^(N-i))):
    ∃ζ:ℝ→ℂ,MapsTo ζ (Ioo (0:ℝ) 1) 𝔻∧
      ∀t∈Ioo (0:ℝ) 1,P (ζ t)=(criticalIter d c)^[i]
        (directPhysicalRankCap hd c u a U α (1/(d:ℝ)^N) t):=by
  let D:ℝ:=(d:ℝ)^N
  let ζ₀:=fun t:ℝ=>(D*directCapAngle U α t-k,directCapPotential t)
  have hD:0<D:=by positivity
  have hC:MapsTo ζ₀ (Ioo (0:ℝ) 1) (Icc A B×ˢIoo (0:ℝ) 1):=by
    intro t ht
    have hθ:=directCapAngle_mem hα.le t
    have hL:=mul_le_mul_of_nonneg_left hθ.1 hD.le
    have hR:=mul_le_mul_of_nonneg_left hθ.2 hD.le
    change D*U≤D*directCapAngle U α t at hL
    change D*directCapAngle U α t≤D*α at hR
    exact ⟨⟨by dsimp[ζ₀];change A≤D*directCapAngle U α t-k;linarith[hU],
      by dsimp[ζ₀];change D*directCapAngle U α t-k≤B;linarith[hUpper]⟩,directCapPotential_mem ht⟩
  refine ⟨Z∘ζ₀,hZm.comp hC,?_⟩
  intro t ht
  have hTs:0<(1/D)*directCapPotential t:=mul_pos (one_div_pos.2 hD) (directCapPotential_mem ht).1
  have hDD:D=(d:ℝ)^i*(d:ℝ)^(N-i):=by dsimp[D];rw[←pow_add,show i+(N-i)=N by omega]
  have hE:(d:ℝ)^i*((1/D)*directCapPotential t)=directCapPotential t/(d:ℝ)^(N-i):=by
    rw[hDD];field_simp
  have hA:(D*directCapAngle U α t-(k:ℝ)+k)/(d:ℝ)^(N-i)=
      (d:ℝ)^i*directCapAngle U α t:=by rw[sub_add_cancel,hDD];field_simp
  change P (Z (ζ₀ t))=_
  rw[hPhys _ (hC ht)]
  simp only[ζ₀,hA]
  rw[show directPhysicalRankCap hd c u a U α (1/(d:ℝ)^N) t=
      directPhysicalStrip hd c ((1/D)*directCapPotential t,directCapAngle U α t) from
      by simp[directPhysicalRankCap,ht.1.ne',ht.2.ne,D],
    directPhysicalStrip_iterate hd hc hTs i,hE]
  rw[physicalStrip_eq_angle_ray]
  rfl

/-- Actual connection of the full returned rectangle to the
same absolute-phase inverse selected by the pin-square proof.
The equality uses one literal beta ray, then exterior lift
uniqueness. It does not pick a new inverse or a new sheet. -/
theorem actual_retained_rectangle_phase
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinRectangle X n ϑ Emax)
    (i:Fin (T.p n)){J:ℂ→ℂ}
    (hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)
    (hF:∀z∈𝔻,(V.W n i).Φ (J z)=(criticalIter d c)^[i.val]
      ((V.W n (b13PinZero T n)).Φ (((V.full n (b13PinZero T n)).data.Dyn.G^[T.q n]) z)))
    (hReturn:∀z∈𝔻,(criticalIter d c)^[T.p (n+1)-i.val] ((V.W n i).Φ (J z))=
      (V.W n (b13PinZero T n)).Φ z):
    let P:=T.p (n+1)
    let S:=Icc (T.cell (n+1)).A (T.cell (n+1)).B×ˢIoo (0:ℝ) 1
    let Z:=J∘R.base.D∘R.base.returned
    MapsTo Z S 𝔻∧ContinuousOn Z S∧
      ∀z∈S,(V.W n i).Φ (Z z)=physicalStrip hd c
        (z.2/(d:ℝ)^(P-i.val),(z.1+R.base.k)/(d:ℝ)^(P-i.val)):=by
  intro P S Z
  let W₀:=V.W n (b13PinZero T n)
  let Wᵢ:=V.W n i
  let r:=T.q n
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
  have hBack:∀z∈S,(criticalIter d c)^[P-i.val] (Wᵢ.Φ (Z z))=physicalStrip hd c (z.2,z.1):=by
    intro z hz
    change (criticalIter d c)^[P-i.val] (Wᵢ.Φ (J (R₀.D (R₀.returned z))))=_
    rw[hReturn _ (R₀.Dmaps (R₀.returnedMap hz))]
    change W₀.σ (W₀.p (R₀.D (R₀.returned z)))=_
    rw[R₀.Ddeck _ (R₀.returnedMap hz)]
    exact R₀.returnedPhysical _ hz
  have hHalf:(1/2:ℝ)∈Ioo 0 1:=by norm_num
  have hr:0<r:=by dsimp[r];have:=T.qBound n |>.1;omega
  have hPt:(R₀.β,1/2)∈S:=⟨R₀.betaI,hHalf⟩
  have hPin₀:W₀.Φ ((Gdyn^[r]) (R₀.raw (R₀.β,1/2)))=
        physicalStrip hd c ((1/2)/(d:ℝ)^P,R₀.α):=by
    rw[←R₀.lift r le_rfl hr.ne' _ hHalf]
    have h:=R₀.ray r le_rfl _ hHalf
    simpa[r,hr.ne',P,show T.q n-T.q n=0 from Nat.sub_self _,show T.p (n+1)=T.p n*T.q n from rfl] using h
  have hPi:i.val≤P:=by
    change i.val≤T.p n*T.q n
    exact i.isLt.le.trans (Nat.le_mul_of_pos_right _ (by have:=T.qBound n |>.1;omega))
  have hD:(d:ℝ)^P=(d:ℝ)^i.val*(d:ℝ)^(P-i.val):=by
    rw[←pow_add,show i.val+(P-i.val)=P by omega]
  have hPin:Wᵢ.Φ (Z (R₀.β,1/2))=
      physicalStrip hd c ((1/2)/(d:ℝ)^(P-i.val),(R₀.β+R₀.k)/(d:ℝ)^(P-i.val)):=by
    change Wᵢ.Φ (J (R₀.D (R₀.returned (R₀.β,1/2))))=_
    rw[hF _ (R₀.Dmaps (R₀.returnedMap hPt)),R₀.Dfirst _ hHalf,hPin₀,
      physicalStrip_iterate hd hc.1 (by positivity) i.val]
    congr 1
    apply Prod.ext
    · rw[hD];field_simp
    · have hβ:R₀.β=(d:ℝ)^P*R₀.α-R₀.k:=R₀.beta
      rw[hβ,sub_add_cancel,hD];field_simp
  exact ⟨hZm,hZc,actual_pinned_exterior_rectangle hd hc.1 (Wᵢ.Φ∘Z) hPc hBack hPt hPin⟩

/-- The exact alpha and deck k from the retained pin tuple
locate the unique old physical rank of the chosen next seed. -/
theorem actual_retained_next_divider_literal_rank
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C Hlink C' Cx:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    {V:RetainedB8Tower T hc Hphys m H C}{X:RetainedB8Cross V Hlink C' Cx}
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinRectangle X n ϑ Emax)
    (hϑ:ϑ∈landingAngles d hd c (T.cell (n+2)).y)
    {W:Set ℂ}(Census:RawRankCensus hd c (T.p (n+1)) (T.cell (n+1)).y
      (T.cell (n+1)).A (T.cell (n+1)).B 1 (criticalIter d c '' littleFill (T.L (n+1))) W):
    ∃j:Fin d,Census.k j=R.base.k∧Census.Uall j<R.base.α∧R.base.α<Census.Vall j:=by
  let f:=criticalIter d c
  let P:=T.p (n+1)
  let N:=T.cell (n+1)
  let a:=(T.cell (n+2)).y
  let D:ℝ:=(d:ℝ)^P
  obtain ⟨hOld,_⟩:=actual_next_state_anchor hd (T.qBound n).1 (T.yPeriod n)
    (T.L n) (T.L (n+1)) (T.cell n) N
  obtain ⟨hNew,hNewQ⟩:=actual_next_state_anchor hd (T.qBound (n+1)).1 (T.yPeriod (n+1))
    (T.L (n+1)) (T.L (n+2)) N (T.cell (n+2))
  have hLt:T.p n<P:=by
    change T.p n<T.p n*T.q n
    simpa using Nat.mul_lt_mul_of_pos_left (show 1<T.q n by have:= (T.qBound n).1;omega) (T.p_pos n)
  have hNe:a≠N.y:=fun e=>hLt.ne (hOld.2.symm.trans (e ▸ hNew.2))
  have hRet:f^[P] a≠N.y:=by rw[show f^[P] a = a from hNew.periodic.2];exact hNe
  have hQ:a∈f '' littleFill (T.L (n+1)):=image_mono (T.nest (n+1)) hNewQ
  obtain ⟨α,U,V',k,hα,hPhase,hEqU,hEqV,hU,hUα,hαV,hV,_,u,w,hu,hw,hRetU,hRetW,hUL,hVL⟩:=
    actual_PhaseA_selected_raw_channel_nonfixed hd (T.qBound n).1 hc (T.yPeriod n)
      (T.L n) (T.L (n+1)) (T.G (n+1)) (T.cell n) N hQ hRet hNe hϑ
  have hEqα:α=R.base.α:=actual_rank_angle_phase_inj N.gapWidth
    ⟨hU.trans hUα.le,hαV.le.trans hV⟩ R.alphaI (hPhase.trans R.base.phase.symm)
  have hβI:D*α-k∈Icc N.A N.B:=by
    have hD:0<D:=by positivity
    have hL:=mul_lt_mul_of_pos_left hUα hD
    have hR:=mul_lt_mul_of_pos_left hαV hD
    change D*U=N.A+k at hEqU
    change D*V'=N.B+k at hEqV
    exact ⟨by linarith,by linarith⟩
  have hβ:R.base.β=D*α-R.base.k:=by rw[hEqα];exact R.base.beta
  have hPhaseβ:phaseAngle (D*α-k)=phaseAngle R.base.β:=by
    rw[hβ,sub_eq_add_neg,sub_eq_add_neg,←Int.cast_neg,←Int.cast_neg,phaseAngle_add_int,phaseAngle_add_int]
  have hβEq:=actual_rank_angle_phase_inj N.gapWidth hβI R.base.betaI hPhaseβ
  have hk:k=R.base.k:=by exact_mod_cast (show (k:ℝ)=R.base.k by linarith)
  have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hOld.1
    (by simpa[orbitPoint] using hOld.periodic.2)
  have hReg:N.y∉criticalValueSet d c P:=not_mem_criticalValueSet_iff.2 fun j _ _=>(hNo j).symm
  obtain ⟨j,_,hL,hR,hK⟩:=actual_selected_channel_literal_rank hc.1 Census N.gapWidth hReg
    hu hRetU hUL hU (hUα.trans hαV) hV hEqU hEqV
  refine ⟨j,hK.trans hk,?_,?_⟩
  · rw[hL,←hEqα];exact hUα
  · rw[hR,←hEqα];exact hαV

end GeneralMultibrot.ActualNormalizedFilledEnd
