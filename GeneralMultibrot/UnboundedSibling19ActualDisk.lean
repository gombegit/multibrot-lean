/- True full conformal ζ-disk continuation for actual center marks and
sibling logarithmic rays. There is no holomorphic inverse at µ=0
when d>2. -/
module
public import GeneralMultibrot.UnboundedSibling19ActualCenterClass
public import GeneralMultibrot.UnboundedActualPhysicalFull
public import GeneralMultibrot.UnboundedActualParentDigitWake
public import GeneralMultibrot.UnboundedActualSiblingAllBinWords
public import GeneralMultibrot.ActualSatelliteParRecord
public import GeneralMultibrot.ActualSatelliteCenterWakeRecord
public import GeneralMultibrot.UnboundedActualPositiveSiblingDigits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open UnboundedCuspTheory UnboundedNearRoot
open UnboundedNearRoot.Cyc (Disks Sat diskRad sJ)
open ParamRays (Full dp Par Wk)
open ActualLogRayDepth ActualLogRayLocalAnalytic ActualMovingDepthFamily
open ActualDynamicalRayOrder ActualRayReturnOrder ActualCoLandingPeriod
open ActualRayStripPullback ActualOrbitPortraitUnlink
open ActualParameterBoettcher ActualParameterSectorSeparation ActualParameterShiftedModel ActualRepellingColandingLocus ActualDynamicalBoettcher ParameterRaysCore ActualParamRayExterior
open ActualSatelliteParRecord ActualSatelliteCenterWakeRecord
open UnboundedActualParentDigitWake UnboundedActualSiblingAllBinWords UnboundedActualPositiveSiblingDigits UnboundedActualPhysicalFull
open UnboundedActualSiblingCenterSeed (φ)
open UnboundedSiblingAnglesGeneral
open CenterPhaseDynamics CenterContactDynamics
open ActualSiblingFam (Data k_le_n)
open SatelliteChains (UU)
open ExteriorCovering
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-- Large real J are inside the genuine local multiplier chart. -/
lemma large_real_cap (Λ:ℝ):∃ J₀:ℝ,1≤J₀∧∀ J, J₀≤J→(sJ J).re<Λ:=by
  refine ⟨max 1 (Real.exp (-Λ)+1),le_max_left _ _,fun J hJ=>?_⟩
  have h1:1≤J:=(le_max_left _ _).trans hJ
  have h0:0<J:=by linarith
  have h2:Real.exp (-Λ)<J:=by linarith [(le_max_right 1 (Real.exp (-Λ)+1)).trans hJ]
  rw [Cyc.sJ_re,Real.log_lt_iff_lt_exp (Cyc.kap_pos h0)]
  refine (Cyc.kap_bounds h1).2.trans_lt ?_
  rw [div_lt_iff₀ h0]
  calc 1=Real.exp Λ*Real.exp (-Λ):=by rw [←Real.exp_add];simp
       _ < _:=by gcongr

lemma diskRad_injective_pos {J K:ℝ}(hJ:0<J)(hK:0<K)(he:diskRad J=diskRad K):J=K:=by
  have hd:0<((Deg.d-1:ℕ):ℝ):=by exact_mod_cast (show 0<Deg.d-1 by have:=Deg.hd;omega)
  unfold diskRad at he
  have h:=Real.exp_injective he
  field_simp [hd.ne',hJ.ne',hK.ne'] at h
  nlinarith

lemma diskRad_cont_pos {J:ℝ}(hJ:0<J):ContinuousAt (fun J:ℝ=>(diskRad J:ℂ)) J:=by
  have hd:0<((Deg.d-1:ℕ):ℝ):=by exact_mod_cast (show 0<Deg.d-1 by have:=Deg.hd;omega)
  unfold diskRad
  fun_prop (disch:=exact (mul_pos hd hJ).ne')

lemma diskRad_mem_pos {J:ℝ}(hJ:0<J):(diskRad J:ℂ)∈ball (0:ℂ) 1:=by
  exact UnboundedActualPhysicalFull.diskRad_mem hJ

theorem disk_periodic_from_radial {X:Full C Λ}{P B:ℂ→ℂ}
    (hP:AnalyticOnNhd ℂ P (ball 0 1))(hB:DifferentiableOn ℂ B (ball 0 1))
    (hFix:∀ J,0<J→(sJ J).re<Λ→
      (criticalIter Deg.d (P (diskRad J)))^[X.n] (B (diskRad J))=B (diskRad J)):
    ∀ w∈ball (0:ℂ) 1,(criticalIter Deg.d (P w))^[X.n] (B w)=B w:=by
  let L:=fun w:ℂ=>(criticalIter Deg.d (P w))^[X.n] (B w)
  have hL:∀ n:ℕ,DifferentiableOn ℂ (fun w:ℂ=>(criticalIter Deg.d (P w))^[n] (B w)) (ball 0 1):=by
    intro n;induction n with
    | zero=>simpa using hB
    | succ n ih=>
      refine ((ih.pow Deg.d).add hP.differentiableOn).congr (fun w hw=>?_ )
      simp [Function.iterate_succ_apply',criticalIter]
  obtain ⟨J₀,hJ₀,hCap⟩:=large_real_cap (Deg:=Deg) Λ
  let J:=J₀+1
  have hJ:0<J:=by dsimp [J];linarith
  let z:ℂ:=diskRad J
  have hz:z∈ball (0:ℂ) 1:=diskRad_mem_pos hJ
  have hEv:∀ᶠ t in 𝓝[≠] J,0<t ∧ J₀≤t:=nhdsWithin_le_nhds (mem_nhds_iff.2 ⟨Ioi J₀,fun t ht=>⟨by linarith [show J₀<t from ht],ht.le⟩,isOpen_Ioi,by dsimp [J];simp⟩)
  have hT:Tendsto (fun t:ℝ=>(diskRad t:ℂ)) (𝓝[≠] J) (𝓝[≠] z):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(diskRad_cont_pos hJ).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [hEv,self_mem_nhdsWithin] with t ht hne he
    exact hne (diskRad_injective_pos ht.1 hJ (Complex.ofReal_injective he))
  have hFreq:∃ᶠ y in 𝓝[≠] z,L y=B y:=hT.frequently (Eventually.frequently (hEv.mono fun t ht=>hFix t ht.1 (hCap t ht.2)))
  exact ((hL X.n).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hB.analyticOnNhd isOpen_ball) (convex_ball 0 1).isPreconnected hz hFreq

theorem actual_disk_marks_periodic (X:Full C Λ)(D:Disks X.sat)
    {c:ℂ}(A:HyperbolicMultiplierChart Deg.d X.n c)
    (hRad:∀ J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J)):
    ∀ i w,w∈ball (0:ℂ) 1→
      PeriodicPointOfPeriod Deg.d (A.ψ w) (D.W i w) X.n∧
      PeriodicPointOfPeriod Deg.d (A.ψ w) (D.B i w) X.n:=by
  intro i w hw
  have hcJ:∀ J:ℝ,0<J→(sJ J).re<Λ→A.ψ (diskRad J)=X.Y.c (sJ J):=by
    intro J hJ hs
    rw [←hRad J hJ hs,X.Y.c_eq _ hs,(Cyc.one_add_exp_sJ hJ).1]
  refine ⟨⟨X.Y.n_pos,?_⟩,⟨X.Y.n_pos,?_⟩⟩
  · apply disk_periodic_from_radial (X:=X) A.ψ_analytic (D.W_diff i) _ w hw
    intro J hJ hs
    rw [hcJ J hJ hs,D.W_eq i J hJ hs]
    change (f (X.Y.c (sJ J)))^[X.Y.n] (X.Y.w i (sJ J))=_
    rw [X.Y.iter_w hs i X.Y.n,X.Y.per]
    rfl
  · apply disk_periodic_from_radial (X:=X) A.ψ_analytic (D.B_diff i) _ w hw
    intro J hJ hs
    rw [hcJ J hJ hs,D.B_eq i J hJ hs]
    exact X.A.fixed hs i

/-- All selected sibling words and their actual physical disk rays, from
the same true characteristic wake. The only record choices are p,q. -/
theorem actual_sibling_record (X:Full C Λ)(D:Disks X.sat)
    {p k pRecord q:ℕ}(hk:2≤k)(hn:X.n=p*k)(hkX:X.k=k)
    (hq:2≤q)(hQ:q^2≤X.k)(hU:X.U=UU pRecord)
    (E:ExteriorData Deg.d)(hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {Φ:ℂ→ℂ}(hExt:ExtMap Deg.hd Φ)
    {c b:ℂ}(hc:IsCenter Deg.d c (p*k))
    (hψ0:X.Y.ψ 0=c)(hW1:D.W 1 0=c)
    (hRoot:X.Y.ψ 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (hb:ExactPeriodicPoint Deg.d (X.Y.ψ 1) b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier Deg.d (X.Y.ψ 1) b p) k)
    (hInj:InjOn X.Y.ψ (ball 1 (Real.exp Λ)))
    {α₀ β₀:ℝ}(W₀:Wk X Φ α₀ β₀ c)
    (A:HyperbolicMultiplierChart Deg.d X.n c)(hA0:A.ψ 0=c)
    (hRad:∀ J:ℝ,0<J→(sJ J).re<Λ→X.Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J))
    (hLand:∀ i,X.θ i∈landingAngles Deg.d Deg.hd c (D.B i 0))
    {F:ℂ→ℂ}(hF:ContinuousOn F (closedBall 0 1))(hEq:EqOn F A.ψ (ball 0 1))
    (hFInj:InjOn F (closedBall 0 1))(hF1:F 1=X.Y.ψ 1)
    (hImg:F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (hRel:∀η∈closedBall (0:ℂ) 1,∃ z,PeriodicPointOfPeriod Deg.d (F η) z X.n∧
        cycleMultiplier Deg.d (F η) z X.n=η^(Deg.d-1)):
    ∃ S:Sb X D,S.p=pRecord∧S.q=q∧
      let r:=F (phaseAngle (1/((q:ℝ)*((Deg.d-1:ℕ):ℝ))))
      ∃ c':ℂ,IsCenter Deg.d c' (X.n*q)∧r∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c')∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle (S.ga q))) (𝓝[>]0) (𝓝 r)∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle (S.ga (q-1)))) (𝓝[>]0) (𝓝 r)∧
        c'∈connectedComponentIn (actualClosedParameterRay E (S.ga q) r∪actualClosedParameterRay E (S.ga (q-1)) r)ᶜ
          (parameterStrip E (1,(S.ga q+S.ga (q-1))/2)):=by
  obtain ⟨α,β,hAB,hB1,hHalf,hAP,hBP,hLA,hLB,hWake,G,hα,hβ,hContact,hMu,hOnly,Dig,hD0,hDlast,hMono⟩:=
    actual_parent_digit_wake Deg.hd hk E hE hc hRoot hb hPrim
  have hn2:2≤p*k:=by have:=hb.1;nlinarith
  obtain ⟨a,b',ha,hb',hab,hW,hRes,hWords⟩:=actual_bin_one_digit_cycle hn2 hAB hB1 hc Dig hMono 0 (by have:=Deg.hd;omega)
  have hθ:theta Deg.d (p*k) a=α:=by rw [ha,theta];exact hD0
  have hθX:theta Deg.d X.n a=α:=by rw [hn,hθ]
  have hRes':¬(Deg.d:ℤ)∣b'-a:=by
    intro he
    have h1:(Deg.d:ℤ)∣1:=by simpa using dvd_sub he hRes
    have h2:((Deg.d:ℤ).natAbs)∣(1:ℤ).natAbs:=Int.natAbs_dvd_natAbs.2 h1
    simp at h2
    have:=Deg.hd;omega
  have P:=actual_par_for_lift_pair X hExt E hE hk hn hb hPrim hInj hAB hB1 hAP hBP hLA hLB
  have W:=actual_wake_record_from_physical_center P E hE W₀.cont W₀.sub W₀.mem W₀.root hWake
  let data:Data X:=⟨pRecord,q,a,b',hab,(by rwa [hn]),hRes',hq,hQ,hU,Φ,c,β,(by rw [hθX];exact ⟨P,W⟩)⟩
  let G':MarkedPhaseFamily Deg.d X.n (X.Y.ψ 0):=castFamily hn.symm hψ0.symm G
  have he:G'.H=G.H:=castFamily_H _ _ _
  let R:ℂ→ℂ→ℂ:=fun ζ z=>logRay Deg.d Deg.hd (A.ψ ζ) z
  have hCrit:∀ ζ∈ball (0:ℂ) 1,greenPotential Deg.d (A.ψ ζ) 0=0:=
    fun ζ hζ=>greenPotential_zero_of_mem Deg.hd (attracting_mem_multibrotSet Deg.hd (connectedComponentIn_subset _ _ (A.ψ_maps hζ)))
  have hMarks:=actual_disk_marks_periodic X D A hRad
  refine ⟨{
    toData:=data
    diskP:=R
    disk_diff:=fun z hz ζ hζ=>(logRay_analyticAt_moving Deg.hd (A.ψ_analytic ζ hζ) (by rw [hCrit ζ hζ];exact hz)).differentiableAt.differentiableWithinAt
    disk_radial:=fun J hJ hs z hz=>by dsimp [R];rw [hRad J hJ hs]
    disk_esc:=?_
    center_param:=hψ0.trans hW1.symm
    disk_center_actual:=fun z hz=>by dsimp [R];rw [hA0,hψ0]
    mark:=G'
    contact:=by rw [he,hn,hψ0];exact hContact
    alphaLand:=?_
    phiLand:=?_
    portraitLand:=fun i=>hψ0.symm ▸ hLand i },rfl,rfl,?_⟩
  · intro z hz i ζ hζ
    have hG:greenPotential Deg.d (A.ψ ζ) (R ζ z)=z.re:=logRay_potential Deg.hd (by rw [hCrit ζ hζ];exact hz)
    have hG₁:=greenPotential_zero_of_mem_filled Deg.hd (periodicPoint_bounded_orbit (hMarks i ζ hζ).1)
    have hG₂:=greenPotential_zero_of_mem_filled Deg.hd (periodicPoint_bounded_orbit (hMarks i ζ hζ).2)
    exact ⟨fun h=>by rw [h,hG₁] at hG;linarith,fun h=>by rw [h,hG₂] at hG;linarith⟩
  · change theta Deg.d X.n a∈landingAngles Deg.d Deg.hd (X.Y.ψ 0) (G'.H 1 1)
    rw [hθX,he,hψ0]
    exact hα.congr' (Eventually.of_forall fun t=>physicalStrip_eq_angle_ray Deg.hd c α t)
  · intro j hj
    change gam Deg.d X.n a b' q j∈landingAngles Deg.d Deg.hd (X.Y.ψ 0) (G'.H 1 (phaseAngle (φ Deg.d q j)))
    rw [he,hn,hψ0]
    have h:= (hWords q hq j hj).2
    have he':((0:ℕ):ℝ)/((Deg.d:ℝ)-1)+(Deg.d:ℝ)^(q-j)/((Deg.d:ℝ)^q-1)=φ Deg.d q j:=by simp [φ]
    rw [he'] at h
    exact h.congr' (Eventually.of_forall fun t=>physicalStrip_eq_angle_ray Deg.hd c _ t)

  · let A':HyperbolicMultiplierChart Deg.d (p*k) c:=periodChartCast hn A
    have hA':A'.ψ=A.ψ:=periodChartCast_ψ _ _
    have hPar:X.Y.ψ 1∈parabolicReturnParameters Deg.d (p*k):=by
      refine ⟨b,⟨Nat.mul_pos hb.1 (by omega),(show IsPeriodicPt (criticalIter Deg.d (X.Y.ψ 1)) p b from hb.periodic.2).mul_const k⟩,?_⟩
      rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
    have hP:=actual_positive_sibling_from_digits Deg.hd hn2 hq E hE hc A' hF
      (by rw [hA'];exact hEq) hFInj hImg (by rw [←hn];exact hRel) hF1 hPar
      G hAB hB1 hHalf hLA hLB hWake hα hβ hAP hContact hMu hOnly Dig hMono
    dsimp only at hP
    rw [←ha,←hb'] at hP
    obtain ⟨c',hc',hRoot',_,_,hL₁,hL₂,hWake'⟩:=hP
    simp only [Sb.ga,data]
    rw [hn]
    exact ⟨c',hc',hRoot',hL₁,hL₂,hWake'⟩

end GeneralMultibrot.ActualSibling19
