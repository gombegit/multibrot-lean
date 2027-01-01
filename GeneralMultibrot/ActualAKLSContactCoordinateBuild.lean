/- Actual physical repelling-coordinate construction for a finite
family of true d^n-periodic dynamical external rays. Globalize the
local Koenigs chart only near its marked contact, then shrink both
round and physical neighborhoods so all required inverse-return
and physical linearization identities are literal. -/
module
public import GeneralMultibrot.ActualAKLSContactGapAssignment
public import GeneralMultibrot.ActualAKLSFiniteKoenigsContactLogs
public import GeneralMultibrot.ActualAKLSFinitePhaseComparisons

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback GeneralMultibrot.ActualAKLSPhysicalAccessContour
open GeneralMultibrot.ActualAKLSFiniteKoenigsContactLogs GeneralMultibrot.ActualAKLSFinitePhaseComparisons
open GeneralMultibrot.ActualAKLSContactGapAssignment
namespace GeneralMultibrot.ActualAKLSContactCoordinateBuild
set_option maxHeartbeats 4500000

lemma actual_realRayTime_continuous {d n:ℕ}(hd:2≤d){a u:ℂ}
    (ha:a∈multibrotSet d)(hu:‖u‖=1):
    Continuous (realRayTime d hd a u n):=by
  rw [continuous_iff_continuousAt]
  intro t
  have hT:Continuous (fun s:ℝ=>Real.exp (s*Real.log ((d:ℝ)^n))):=by fun_prop
  have hR:=continuousOn_ray hd (globalChart d hd) ha hu
  have hR':ContinuousAt (actualRay d hd a u) (Real.exp (t*Real.log ((d:ℝ)^n))):=
    (hR _ (Real.exp_pos _)).continuousAt (Ioi_mem_nhds (Real.exp_pos _))
  change ContinuousAt (fun s:ℝ=>actualRay d hd a u (Real.exp (s*Real.log ((d:ℝ)^n)))) t
  exact ContinuousAt.comp' (f:=fun s:ℝ=>Real.exp (s*Real.log ((d:ℝ)^n))) (x:=t)
    hR' hT.continuousAt

lemma actual_realRayTime_lands {d n:ℕ}(hd:2≤d)(hn:0<n){a u x:ℂ}
    (hLand:Tendsto (actualRay d hd a u) (𝓝[>]0) (𝓝 x)):
    Tendsto (realRayTime d hd a u n) atBot (𝓝 x):=by
  have hD:1<(d:ℝ)^n:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne'
  have hl:0<Real.log ((d:ℝ)^n):=Real.log_pos hD
  have hT:Tendsto (fun t:ℝ=>Real.exp (t*Real.log ((d:ℝ)^n))) atBot (𝓝 0):=
    Real.tendsto_exp_atBot.comp ((tendsto_mul_const_atBot_of_pos hl).2 tendsto_id)
  exact hLand.comp (tendsto_nhdsWithin_iff.2 ⟨hT,Filter.Eventually.of_forall fun t=>Real.exp_pos _⟩)

lemma actual_realRayTime_return {d n:ℕ}(hd:2≤d){a u:ℂ}
    (ha:a∈multibrotSet d)(hu:‖u‖=1)(hPer:u^(d^n)=u)(t:ℝ):
    (criticalIter d a)^[n] (realRayTime d hd a u n t)=realRayTime d hd a u n (t+1):=by
  unfold realRayTime actualRay
  rw [map_iterate_ray hd (globalChart d hd) ha hu (Real.exp_pos _) n,hPer]
  congr 1
  have hD:0<(d:ℝ)^n:=pow_pos (by exact_mod_cast (show 0<d by omega)) _
  rw [add_mul,one_mul,Real.exp_add,Real.exp_log hD,mul_comm]

/-- Construct the common global Koenigs contact coordinate and all
literal low real-time access logs from actual ray landing. -/
theorem actual_contact_coordinate_for_periodic_ray_family
    {ι:Type*}[Fintype ι][Nonempty ι]
    {d n:ℕ}(hd:2≤d)(hn:0<n){a x lam:ℂ}(ha:a∈multibrotSet d)
    (hFx:(criticalIter d a)^[n] x=x)
    (hDer:HasDerivAt ((criticalIter d a)^[n]) lam x)(hRep:1<‖lam‖)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hx:x∈K)
    (hKn:∃y∈K,y≠x)(hKfilled:K⊆filledJuliaSet d a)
    (θ:ι→ℝ)(hPer:∀i,(phaseAngle (θ i))^(d^n)=phaseAngle (θ i))
    (hLand:∀i,θ i∈landingAngles d hd a x):
    ∃C:ContactCoordinate d hd a x n,∃bC:NoWanderingDomains.BeltramiCoeff,∃T:ℝ,∃L:ι→ℝ→ℂ,
      NoWanderingDomains.IsQCAnalytic (C.ψ:ℂ→ℂ) bC∧exp C.v=lam∧
      (∀z∈ball x C.R,C.ψ ((criticalIter d a)^[n] z)=lam*C.ψ z)∧
      (∀i,Continuous (L i))∧(∀i t,L i (t+1)=L i t+C.v)∧
      ∀i,∀t≤T,realRayTime d hd a (phaseAngle (θ i)) n t∈ball x C.R∧
        exp (L i t)=C.ψ (realRayTime d hd a (phaseAngle (θ i)) n t):=by
  let F:ℂ→ℂ:=(criticalIter d a)^[n]
  let A(i:ι):ℝ→ℂ:=realRayTime d hd a (phaseAngle (θ i)) n
  have hF:Differentiable ℂ F:=(differentiable_criticalIter d a).iterate n
  have hA(i:ι):Continuous (A i):=actual_realRayTime_continuous hd ha (norm_phaseAngle _)
  have hAL(i:ι):Tendsto (A i) atBot (𝓝 x):=actual_realRayTime_lands hd hn (hLand i)
  have hOff(i:ι)(t:ℝ)(_ht:t≤(0:ℝ)):A i t∉K:=fun ht=>
    ray_not_mem_filledJulia hd (globalChart d hd) ha (norm_phaseAngle _) (Real.exp_pos _) (hKfilled ht)
  have hAS(i:ι)(t:ℝ)(_ht:t≤(0:ℝ)):F (A i t)=A i (t+1):=
    actual_realRayTime_return hd ha (norm_phaseAngle _) (hPer i) t
  obtain ⟨ψ,χ,R₀,r₀,T₀,L,v,hψ,hψ0,hψD,hχ,hχ0,hR₀,hr₀,_,hψh,hψI,hΨlin,
    hχh,hχmap,hψχ,hχLin,hLc,hV,hVpos,hLS,hLow⟩:=
    actual_finite_koenigs_common_access_logs (hF.analyticAt x) hFx hDer hRep
      hK hKc hx hKn A hA hAL hOff hAS
  have hψd:DifferentiableOn ℂ ψ (ball x R₀):=fun z hz=>(hψh z hz).differentiableAt.differentiableWithinAt
  obtain ⟨P,bP,hP,V,hVo,hVx,hVU,hPV⟩:=actual_globalize_compact_univalent (U:=ball x R₀) (K:={x})
    isOpen_ball ((convex_ball x R₀).isSimplyConnected ⟨x,mem_ball_self hR₀⟩)
    isBounded_ball isCompact_singleton (singleton_nonempty x) (singleton_subset_iff.2 (mem_ball_self hR₀))
    hψd hψI
  let P' := hP.1.1.homeomorph P
  have hxV:x∈V:=hVx (mem_singleton x)
  have hP0:P x=0:=(hPV hxV).trans hψ0
  have hχT:Tendsto χ (𝓝 (0:ℂ)) (𝓝 x):=by simpa only [hχ0] using hχ.continuousAt.tendsto
  obtain ⟨ε,hε,hεV⟩:=Metric.mem_nhds_iff.1 (hχT.eventually (hVo.mem_nhds hxV))
  let r:=min r₀ ε/2
  have hr:0<r:=half_pos (lt_min hr₀ hε)
  have hrr:r<r₀:=(half_lt_self (lt_min hr₀ hε)).trans_le (min_le_left _ _)
  have hre:r<ε:=(half_lt_self (lt_min hr₀ hε)).trans_le (min_le_right _ _)
  have hInv(w:ℂ)(hw:w∈ball (0:ℂ) r):P'.symm w=χ w:=by
    apply P'.injective
    rw [P'.apply_symm_apply]
    change w=P (χ w)
    rw [hPV (hεV (ball_subset_ball hre.le hw)),hψχ w (ball_subset_ball hrr.le hw)]
  have hRepV:1<‖exp v‖:=hV.symm ▸ hRep
  have hContract:MapsTo (fun w:ℂ=>(exp v)⁻¹*w) (ball (0:ℂ) r) (ball 0 r):=by
    intro w hw
    rw [mem_ball_zero_iff,norm_mul,norm_inv]
    have hI:‖exp v‖⁻¹<1:=(inv_lt_one₀ (zero_lt_one.trans hRepV)).2 hRepV
    exact (mul_le_of_le_one_left (norm_nonneg _) hI.le).trans_lt (mem_ball_zero_iff.1 hw)
  have hInvStep(w:ℂ)(hw:w∈ball (0:ℂ) r):F (P'.symm ((exp v)⁻¹*w))=P'.symm w:=by
    rw [hInv _ (hContract hw),hInv _ hw]
    exact hχLin w (ball_subset_ball hrr.le hw)
  let W:=V∩F⁻¹' V∩P⁻¹' ball (0:ℂ) r
  have hW:IsOpen W:=(hVo.inter (hVo.preimage hF.continuous)).inter
    (isOpen_ball.preimage hP.1.1.continuous)
  have hxW:x∈W:=by
    have hxFV:x∈F⁻¹' V:=by change F x∈V;rw [show F x=x from hFx];exact hxV
    have hxP:x∈P⁻¹' ball (0:ℂ) r:=by change P x∈ball (0:ℂ) r;rw [hP0];exact mem_ball_self hr
    exact ⟨⟨hxV,hxFV⟩,hxP⟩
  obtain ⟨R,hR,hRW⟩:=Metric.isOpen_iff.1 hW x hxW
  have hPdiff:DifferentiableOn ℂ P (ball x R):=(hψd.mono (fun z hz=>hVU (hRW hz).1.1)).congr
    (fun z hz=>hPV (hRW hz).1.1)
  have hPmap:MapsTo P (ball x R) (ball 0 r):=fun z hz=>(hRW hz).2
  have hPLin:∀z∈ball x R,P (F z)=lam*P z:=by
    intro z hz
    rw [hPV (hRW hz).1.2,(hΨlin z (hVU (hRW hz).1.1)).2,hPV (hRW hz).1.1]
  let C:ContactCoordinate d hd a x n:=⟨P',v,hVpos,R,r,hR,hr,hP0,hPdiff,hPmap,hInvStep⟩
  have hAEv:∀ᶠ t:ℝ in atBot,∀i:ι,A i t∈ball x R:=by
    apply Filter.eventually_all.2
    intro i
    exact (hAL i).eventually (ball_mem_nhds x hR)
  obtain ⟨T₁,hT₁⟩:=eventually_atBot.1 hAEv
  let T:=min T₀ T₁
  refine ⟨C,bP,T,L,hP,hV,hPLin,hLc,hLS,?_⟩
  intro i t ht
  have hAt:A i t∈ball x R:=hT₁ _ (ht.trans (min_le_right _ _)) i
  have he:exp (L i t)=ψ (A i t):=(hLow i t (ht.trans (min_le_left _ _))).2.2.1
  exact ⟨hAt,he.trans (hPV (hRW hAt).1.1).symm⟩

end GeneralMultibrot.ActualAKLSContactCoordinateBuild
