/- Complete actual raw prefix, NOT the omitted direct high gaps.
Every completed rank cap maps under full P to the literal same
characteristic cap, because its two raw integers are equal.
The target cap power has a bounded native lift. Pull it through
the SAME retained analytic inverse J and reflect its full
positive path class by the actual polynomial cover. -/
module
public import GeneralMultibrot.ActualB13HighCharacteristicCapClass
public import GeneralMultibrot.ActualB13FullReturnClassReflection
public import GeneralMultibrot.ActualB13RawGapReturnWord
public import GeneralMultibrot.ActualB13EveryChildRankFactorWithRetainedJ
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
@[expose] public section
noncomputable section
open Filter hiding join
open Set Topology Complex Function Metric
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualSectorJordanApproach GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 6000000

lemma actual_raw_cap_common_integer_shift {d:ℕ}(hd:2≤d){c x y:ℂ}
    (A B s:ℝ)(k:ℤ):
    directPhysicalRankCap hd c x y (A+k) (B+k) s=directPhysicalRankCap hd c x y A B s:=by
  funext t
  by_cases h:t=0
  · simp[directPhysicalRankCap,h]
  by_cases h':t=1
  · simp[directPhysicalRankCap,h,h']
  have hAngle:directCapAngle (A+k) (B+k) t=directCapAngle A B t+k:=by
    dsimp[directCapAngle]
    ring
  simp only[directPhysicalRankCap,h,h',ite_false,hAngle,directPhysicalStrip,phaseAngle_add_int]

/-- Full raw completed prefix from a to rank k, and its literal
actual absolute-phase image. The returned cap-power is an
EqOn identity, stronger than a hypothetical winding equality. -/
theorem actual_complete_raw_prefix_full_return {d P:ℕ}{hd:2≤d}{c a:ℂ}
    (hc:c∈RepellingInfinite d)(hP:0<P)(ha:(criticalIter d c)^[P] a=a)
    {A B H:ℝ}{Q W:Set ℂ}(R:RawRankCensus hd c P a A B H Q W)
    (hA:A∈landingAngles d hd c a)(hB:B∈landingAngles d hd c a)
    (hCyc:∀j,R.w j=R.v (rankSuccessor hd j))
    (k:Fin d)(e:ℕ)(he:e≤P):
    let f:=criticalIter d c
    let s:=1/(d:ℝ)^P
    let C (j:ℕ):ℝ→ℂ:=if hj:j<d then directPhysicalRankCap hd c
      (R.v ⟨j,hj⟩) (R.w ⟨j,hj⟩) (R.Uall ⟨j,hj⟩) (R.Vall ⟨j,hj⟩) s else fun _=>a
    let rankPrefix:=f^[e]∘capChain a C k.val
    let target:=capChain a (fun _=>directPhysicalRankCap hd c a a A B 1) k.val
    FullPath (f^[P-e] ⁻¹' (positivePostcritical d c)ᶜ)
      (f^[e] a) (f^[e] (R.v k)) rankPrefix∧
      EqOn (f^[P-e]∘rankPrefix) target I₁:=by
  intro f s C rankPrefix target
  let O:=(positivePostcritical d c)ᶜ
  let V:=f^[P-e] ⁻¹' O
  let D:ℝ:=(d:ℝ)^P
  let baseCap:=directPhysicalRankCap hd c a a A B 1
  have hD:0<D:=by dsimp[D];positivity
  have hs:0<s:=one_div_pos.2 hD
  have hDs:D*s=1:=by dsimp[D,s];field_simp
  have haSafe:a∈O:=by
    exact actual_preperiodic_forward_avoids_postcritical hc hP (m:=0) (x:=a) ha 0
  have hBase:FullPath O a a baseCap:=
    actual_direct_rank_cap_full_path hd hc.1 hA hB one_pos (actual_positive_postcritical_in_filled hd hc.1) haSafe haSafe
  have hv(j:Fin d):f^[P] (R.v j)=a:=by
    have h:(R.v j)∈{z|z∈Q∧f^[P] z=a}:=R.vFiber ▸ mem_range_self j
    exact h.2
  have hw(j:Fin d):f^[P] (R.w j)=a:=by
    have h:(R.w j)∈{z|z∈Q∧f^[P] z=a}:=R.wFiber ▸ mem_range_self j
    exact h.2
  have hvSafe(j:Fin d)(u:ℕ):f^[u] (R.v j)∈O:=actual_raw_rank_forward_safe hc hP ha (hv j) u
  have hwSafe(j:Fin d)(u:ℕ):f^[u] (R.w j)∈O:=actual_raw_rank_forward_safe hc hP ha (hw j) u
  let x(j:ℕ):ℂ:=if hj:j<d then R.v ⟨j,hj⟩ else a
  have hx0:x 0=a:=by simpa[x,show 0<d by omega] using R.v0
  have hxk:x k.val=R.v k:=by simp[x,k.isLt]
  have hNext(j:ℕ)(hj:j<k.val):R.w ⟨j,hj.trans k.isLt⟩=x (j+1):=by
    have hNext':j+1<d:=by have:=k.isLt;omega
    have hSucc:rankSuccessor hd ⟨j,hj.trans k.isLt⟩=⟨j+1,hNext'⟩:=
      Fin.ext (Nat.mod_eq_of_lt hNext')
    rw[hCyc,hSucc]
    simp[x,hNext']
  have hRet(j:ℕ)(hj:j<k.val):EqOn (f^[P]∘C j) baseCap I₁:=by
    have hDj:j<d:=hj.trans k.isLt
    let u:Fin d:=⟨j,hDj⟩
    intro t ht
    have h:=actual_direct_physical_rank_cap_forward hd hc.1
      (x:=R.v u) (y:=R.w u) (A:=R.Uall u) (B:=R.Vall u) hs P t ht
    change f^[P] (directPhysicalRankCap hd c (R.v u) (R.w u) (R.Uall u) (R.Vall u) s t)=
      directPhysicalRankCap hd c (f^[P] (R.v u)) (f^[P] (R.w u))
        (D*R.Uall u) (D*R.Vall u) (D*s) t at h
    rw[hv,hw,show D * R.Uall u = A + R.k u from R.left u,
      show D * R.Vall u = B + R.k u from R.right u,hDs,actual_raw_cap_common_integer_shift hd A B 1 (R.k u)] at h
    simpa[C,hDj,u,baseCap] using h
  have hCap(j:ℕ)(hj:j<k.val):FullPath O (x j) (x (j+1)) (C j):=by
    have hDj:j<d:=hj.trans k.isLt
    let u:Fin d:=⟨j,hDj⟩
    have hV: R.v u∈O:=by simpa using hvSafe u 0
    have hW: R.w u∈O:=by simpa using hwSafe u 0
    have h:=actual_direct_rank_cap_full_path hd hc.1 (R.vLand u) (R.wLand u) hs
      (actual_positive_postcritical_in_filled hd hc.1) hV hW
    simp only [C, dif_pos hDj, ← hNext j hj]
    simpa only [x, dif_pos hDj] using! h
  have hX:FullPath O a (R.v k) (capChain a C k.val):=by
    have hx:x 0∈O:=hx0.symm ▸ haSafe
    simpa[hx0,hxk] using actual_cap_chain_full_path x C hx hCap
  have hReturned:∀j≤k.val,EqOn (capChain a (fun i=>f^[P]∘C i) j)
    (capChain a (fun _=>baseCap) j) I₁:=by
    intro j
    induction j with
    | zero=>intro _ _ _;rfl
    | succ j ih=>
      intro hj t ht
      change join (capChain a (fun i=>f^[P]∘C i) j) (f^[P]∘C j) t=
        join (capChain a (fun _=>baseCap) j) baseCap t
      by_cases h:t≤1/2
      · simp only[join,if_pos h]
        exact ih (by omega) ⟨by linarith[ht.1],by linarith⟩
      · simp only[join,if_neg h]
        exact hRet j (by omega) ⟨by linarith,by linarith[ht.2]⟩
  have hEq:EqOn (f^[P-e]∘rankPrefix) target I₁:=by
    intro t ht
    change f^[P-e] (f^[e] (capChain a C k.val t))=target t
    rw[←iterate_add_apply,show P-e+e=P by omega]
    change (f^[P]∘capChain a C k.val) t=_
    rw[capChain_comp,show f^[P] a = a from ha]
    exact hReturned k.val le_rfl ht
  have hT:FullPath O a a target:=actual_cap_chain_full_path (fun _=>a) (fun _=>baseCap) haSafe (fun _ _=>hBase)
  have hf:Continuous f:=continuous_id.pow d |>.add continuous_const
  refine ⟨⟨(hf.iterate e).comp_continuousOn hX.1,?_,?_,?_⟩,hEq⟩
  · intro t ht
    change (f^[P-e]∘rankPrefix) t∈O
    rw[hEq ht];exact hT.2.1 ht
  · change f^[e] (capChain a C k.val 0)=f^[e] a
    rw[hX.2.2.1]
  · change f^[e] (capChain a C k.val 1)=f^[e] (R.v k)
    rw[hX.2.2.2]

/-- Exact correction for the whole complete prefix on ANY absolute
child phase, through the SAME analytic retained inverse J.
The returned target native deck has ≤d−1 turns, and Schwarz-Pick
preserves its uniform bound in the source normalized disk.
The candidate endpoint is proved by class reflection, not imposed. -/
theorem actual_complete_raw_prefix_retained_native_correction
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}{T:Tower hd c b B}
    {hc:c∈RepellingInfinite d}(V:RetainedB8Tower T hc Hphys m H C)(hm:0<m)
    (n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n))
    (R:RawRankCensus hd c (T.p (n+1)) (T.cell (n+1)).y
      (T.cell (n+1)).A (T.cell (n+1)).B 1
      ((criticalIter d c) '' littleFill (T.L (n+1))) ((T.cell (n+1)).W ⟨0,T.p_pos _⟩))
    (hCyc:∀j,R.w j=R.v (rankSuccessor hd j))(k:Fin d)
    {J:ℂ→ℂ}(hJd:DifferentiableOn ℂ J 𝔻)(hJm:MapsTo J 𝔻 𝔻)(hJ0:J 0=0)
    (hJ:∀z∈𝔻,(criticalIter d c)^[T.p (n+1)-(T.child n i j).val]
      ((V.W n i).Φ (J z))=(V.W n ⟨0,T.p_pos n⟩).Φ z)
    {r:ℝ}(hr:0<r)(hr₁:r<1):
    let a:ℂ:=(T.cell (n+1)).y
    let P:=T.p (n+1)
    let A:ℝ:=(T.cell (n+1)).A
    let B':ℝ:=(T.cell (n+1)).B
    let f:=criticalIter d c
    let e:=(T.child n i j).val
    let i₀:Fin (T.p n):=⟨0,T.p_pos n⟩
    let j₀:Fin (T.q n):=⟨0,by have:2≤T.q n:=(T.qBound n).1;omega⟩
    let W₀:=V.W n i₀
    let Wᵢ:=V.W n i
    let s:=1/(d:ℝ)^P
    let caps(l:ℕ):ℝ→ℂ:=if hl:l<d then directPhysicalRankCap hd c
      (R.v ⟨l,hl⟩) (R.w ⟨l,hl⟩) (R.Uall ⟨l,hl⟩) (R.Vall ⟨l,hl⟩) s else fun _=>a
    let rankPrefix:=f^[e]∘capChain a caps k.val
    ∃u:ℤ,(u=1∨u= -1)∧∃γ:ℝ→ℂ,
      FullPath 𝔻 0 (J ((W₀.g j₀).T' ((W₀.g j₀).T 0+((k.val:ℤ)*u:ℤ)))) γ∧
      (Wᵢ.Φ (γ 1)=f^[e] (R.v k))∧
      Lnd (positivePostcritical d c)ᶜ rankPrefix (Wᵢ.Φ∘γ)∧
      dd 0 (γ 1)≤2*C+Real.pi*(d:ℝ)/m:=by
  intro a P A B' f e i₀ j₀ W₀ Wᵢ s caps rankPrefix
  let O:=(positivePostcritical d c)ᶜ
  let U:=f^[P-e] ⁻¹' O
  let N:=T.cell (n+1)
  have hP:0<P:=T.p_pos (n+1)
  have he:e<P:=(T.child n i j).isLt
  have haPer:f^[P] a=a:=N.returnFix
  have hA:A∈landingAngles d hd c a:=N.gap.1
  have hB:B'∈landingAngles d hd c a:=N.gap.2.1
  obtain ⟨hPrefix,hReturned⟩:=actual_complete_raw_prefix_full_return hc hP haPer R hA hB hCyc k e he.le
  let direct:=directPhysicalRankCap hd c a a A B' 1
  let low:=fun t:ℝ=>capLoop hd c A B' r a (3*t)
  have haSafe:a∈O:=by
    exact actual_preperiodic_forward_avoids_postcritical hc hP (m:=0) (x:=a) haPer 0
  have hDirect:FullPath O a a direct:=
    actual_direct_rank_cap_full_path hd hc.1 hA hB one_pos (actual_positive_postcritical_in_filled hd hc.1) haSafe haSafe
  obtain ⟨W,hWo,hWs,hWb,hWK,hQW,hWHost,hDis,hPost,hLow',Ring,ε,hε,hWind⟩:=
    actual_value_characteristic_cap_child_ring T hc n hr hr₁
  have hLow:FullPath O a a low:=
    ⟨hLow'.1,hLow'.2.1.mono_right hPost,hLow'.2.2⟩
  have hCap:Lnd O direct low:=actual_rank_cap_class_characteristic_low hd hc.1 haSafe hr hA hB
  have hPower:Lnd O (capChain a (fun _=>direct) k.val) (capChain a (fun _=>low) k.val):=by
    have h:=actual_finite_cap_chain_transport (n:=k.val) (fun _=>a) (fun _=>a) (fun _=>direct) (fun _=>low)
      id haSafe haSafe rfl (fun _ _=>hDirect) (fun _ _=>hLow) (fun _ _=>by simpa using hCap)
    simpa using h
  obtain ⟨u,hu,γ₀,hγ₀,hγ₀P,hγ₀B⟩:=actual_value_characteristic_cap_retained_B8_power V hm n hr hr₁ k
  let γ:=J∘γ₀
  have hγ:FullPath 𝔻 0 (J ((W₀.g j₀).T' ((W₀.g j₀).T 0+((k.val:ℤ)*u:ℤ)))) γ:=
    ⟨hJd.continuousOn.comp hγ₀.1 hγ₀.2.1,hJm.comp hγ₀.2.1,
      by simp[γ,hγ₀.2.2.1,hJ0],congrArg J hγ₀.2.2.2⟩
  have hγRet:EqOn (f^[P-e]∘Wᵢ.Φ∘γ) (capChain a (fun _=>low) k.val) I₁:=by
    intro t ht
    change f^[P-e] (Wᵢ.Φ (J (γ₀ t)))=_
    rw[hJ _ (hγ₀.2.1 ht)]
    exact hγ₀P t ht
  have hSource:MapsTo Wᵢ.Φ 𝔻 O:=actual_B8_projection_avoids_full_positive_orbit hc Wᵢ
  let hpᵢ:GeneralMultibrot.CanonicalHyperbolic.Univ Wᵢ.Ω Wᵢ.p:=
    ⟨Wᵢ.cover.diff,Wᵢ.cover.maps,Wᵢ.cover.deriv_ne,Wᵢ.cover.lift⟩
  obtain ⟨hΦd,_⟩:=actual_filled_projection_regular Wᵢ.A Wᵢ.D hpᵢ sdiff_subset
  obtain ⟨Host⟩:=actual_phase_petal_host_data V n i
  have haHost:phaseDivider T n i∈phaseHost T n i:=
    Host.hostPetals ((Host.petals j).1 (Host.petals j).2.2.2.2.2.1)
  have hBase:Wᵢ.Φ 0=f^[e] a:=by
    change Wᵢ.σ (Wᵢ.p 0)=_
    rw[←Host.divider,Host.physical _ haHost]
    obtain ⟨hPer,_⟩:=actual_next_state_anchor hd (T.qBound n).1 (T.yPeriod n)
      (T.L n) (T.L (n+1)) (T.cell n) N
    have hMul:f^[T.p n*j.val] a=a:=
      (show IsPeriodicPt f (T.p n) a from hPer.periodic.2).mul_const j.val
    have hE:e=i.val+T.p n*j.val:=by dsimp[e];change j.val*T.p n+i.val=_;ring
    rw[hE,iterate_add_apply,hMul]
  have hLowPower:FullPath O a a (capChain a (fun _=>low) k.val):=
    actual_cap_chain_full_path (fun _=>a) (fun _=>low) haSafe (fun _ _=>hLow)
  have hCandidate:FullPath U (f^[e] a) (Wᵢ.Φ (γ 1)) (Wᵢ.Φ∘γ):=
    ⟨hΦd.continuousOn.comp hγ.1 hγ.2.1,fun t ht=>by
      change (f^[P-e]∘Wᵢ.Φ∘γ) t∈O
      rw[hγRet ht];exact hLowPower.2.1 ht,
      by change Wᵢ.Φ (γ 0)=_;rw[hγ.2.2.1,hBase],rfl⟩
  have hClassReturn:Lnd O (f^[P-e]∘rankPrefix) (f^[P-e]∘(Wᵢ.Φ∘γ)):=
    hPower.congr (fun t ht=>(hReturned ht).symm) (fun t ht=>(hγRet ht).symm)
  have hClass:=actual_iterate_reflects_full_positive_class hd hPrefix hCandidate hClassReturn
  have hEnd:Wᵢ.Φ (γ 1)=f^[e] (R.v k):=hClass.ends.2.symm.trans hPrefix.2.2.2
  have hMetric:=dd_map hJd hJm (show ‖(0:ℂ)‖<1 by simp)
    (mem_ball_zero_iff.1 (hγ₀.2.1 oI))
  rw[hJ0] at hMetric
  exact ⟨u,hu,γ,hγ,hEnd,hClass,hMetric.trans hγ₀B⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
