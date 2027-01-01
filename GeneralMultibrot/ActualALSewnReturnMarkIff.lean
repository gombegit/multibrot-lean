/- Exact complete ordinary ray marks through a literal analytic
sewn proper return. The proof uses the true physical projection
only near each compact cap, where it is the actual chart inverse.
Reverse marks use the genuine global polynomial ray pullback,
not a conjectured marked interval map on the sewn surface.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.CanonicalActualIterateMarkTransport
public import GeneralMultibrot.ActualMarkedReturnPhysicalGerm
public import GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
public import GeneralMultibrot.CanonicalActualALCoverPinning

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.LittleReturnGeometry
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3200000

theorem actual_AL_sewn_iterate_marks_iff {d n e:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y Y' A₀ B₀ K L Z W M M':Set ℂ}(A:FilledEnd Y A₀)(B:FilledEnd Y' B₀)
    (Ret:MarkedReturn A B ((criticalIter d c)^[n]) e)
    (hK:IsCompact K)(hL:IsCompact L)(hKZ:K⊆Z)(hLW:L⊆W)
    (hKA:K⊆A₀)(hLB:L⊆B₀)(hZF:Z⊆filledJuliaSet d c)(hWF:W⊆filledJuliaSet d c)
    (hM:M=K∩((criticalIter d c)^[n])⁻¹'M')(hM':M'⊆L)
    {φ θ φ' θ' P Q:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair (A.H ''K) φ θ)(E':ExteriorPair (B.H ''L) φ' θ')
    (S₀:AF (A.D\A.H ''Z) (𝓝ˢ (A.H ''K)) P h)
    (S₁:AF (B.D\B.H ''W) (𝓝ˢ (B.H ''L)) Q k)
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ' Q k)
    (J:MarkedCoverIso P Q Ret.G h k):
    ∀x:ℝ,x∈actualSewnRealRayMarks hd c M A.H R↔J.b x∈actualSewnRealRayMarks hd c M' B.H R':=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let χ:=fun (p : ℂ × ℂ) =>globalChi d hd p.1 p.2
  let X:=A.D\A.H ''Z
  let U:=B.D\B.H ''W
  have hdN:0<d^n:=pow_pos (by omega:0<d) _
  have hdR:0<(d:ℝ)^n:=pow_pos (by exact_mod_cast (show 0<d by omega)) _
  have hScale:Tendsto (fun t:ℝ=>t/(d:ℝ)^n) (𝓝[>] 0) (𝓝[>] 0):=by
    simpa [div_eq_mul_inv,mul_comm] using positive_scale_left_end (inv_pos.mpr hdR)
  have hFc:Continuous F:=return_continuous d c n
  have hX:X⊆(A.H ''K)ᶜ:=fun z hz h=>hz.2 (image_mono hKZ h)
  have hU:U⊆(B.H ''L)ᶜ:=fun z hz h=>hz.2 (image_mono hLW h)
  intro x;constructor
  · rintro ⟨u,p,hu,hp,hLand,hPhase⟩
    have hpK:p∈K:=(hM ▸ hp).1
    have hp':F p∈M':=(hM ▸ hp).2
    have hv:‖u^(d^n)‖=1:=by simp [norm_pow,hu]
    have hLand':Tendsto (rayPt χ c (u^(d^n))) (𝓝[>] 0) (𝓝 (F p)):=by
      refine ((hFc.continuousAt.tendsto.comp hLand).comp hScale).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      change F (rayPt χ c u (t/(d:ℝ)^n))=rayPt χ c (u^(d^n)) t
      dsimp only [F,χ]
      rw [map_iterate_ray hd (globalChart d hd) hc hu (div_pos ht hdR) n,
        show (d:ℝ)^n*(t/(d:ℝ)^n)=t by field_simp]
    obtain ⟨q,hq,hqL⟩:=actual_sewn_landed_ray_ordinary_phase hd hc B.H E' hL
      (hLW.trans hWF) hv (hM' hp') hLand'
    have hγ:=actual_fine_sewn_ray_tail hd hc A hKA hZF hu hpK hLand
    have hGerm:=hLand.eventually (actual_marked_return_physical_germ A B hFc Ret (hKA hpK) (hLB (hM' hp')))
    have hPhase':Tendsto (θ'∘Ret.G∘A.H∘rayPt χ c u) (𝓝[>] 0) (𝓝 q):=by
      refine (hqL.comp (positive_scale_left_end hdR)).congr' ?_
      filter_upwards [self_mem_nhdsWithin,hGerm] with t ht htG
      change θ' (B.H (rayPt χ c (u^(d^n)) ((d:ℝ)^n*t)))=θ' (Ret.G (A.H (rayPt χ c u t)))
      rw [htG.2.2]
      dsimp only [F,χ]
      rw [map_iterate_ray hd (globalChart d hd) hc hu ht n]
    have hEq:=actual_ray_intrinsic_mark_cover_transport (Y' := U) E E' hX S₀ R R' J.Tm J.phys J.blo x
      (hγ.mono fun _ h=>h.1) hPhase hPhase'
    exact ⟨u^(d^n),F p,hv,hp',hLand',hEq ▸ hqL⟩
  · rintro ⟨v,p,hv,hp,hLand,hPhase⟩
    have hv0:v≠0:=norm_ne_zero_iff.mp (by rw [hv];norm_num)
    have hTail:=actual_fine_sewn_ray_tail hd hc B hLB hWF hv (hM' hp) hLand
    obtain ⟨g,hg,hgQ⟩:=actual_physical_approach_lifts_to_mark E' hU S₁ R' (J.b x)
      (hTail.mono fun _ h=>h.1) hPhase
    let ζ:=J.R∘g
    have hz:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)):=by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,(hg.eventually self_mem_nhdsWithin).mono (fun t ht=>J.Rm ht)⟩
      simpa [ζ,J.ab] using (J.alo (J.b x)).comp hg
    let uPhys:ℝ→ℂ:=fun t=>A.Q (P (ζ t))
    have hNear:∀ᶠ t:ℝ in 𝓝[>] 0,P (ζ t)∈A.H ''A.V:=by
      have hO:IsOpen (A.H ''A.V):=A.H.isOpenMap _ A.Vjordan.isOpen
      obtain ⟨ε,hε,hLow⟩:=S₀.low (A.H ''A.V) (hO.mem_nhdsSet.mpr (image_mono (hKA.trans A.KV)))
      have him:=continuous_im.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
      filter_upwards [hz.eventually self_mem_nhdsWithin,him.eventually (gt_mem_nhds (show (x:ℂ).im<ε by simpa))] with t ht hti
      exact hLow _ ht hti
    have hH:∀ᶠ t:ℝ in 𝓝[>] 0,A.H (uPhys t)=P (ζ t):=by
      filter_upwards [hNear] with t ht
      obtain ⟨z,hz,he⟩:=ht
      change A.H (A.Q (P (ζ t)))=P (ζ t)
      rw [←he,show A.Q (A.H z)=z from A.QH hz]
    have hF:∀ᶠ t:ℝ in 𝓝[>] 0,F (uPhys t)=rayPt χ c v t:=by
      filter_upwards [hg.eventually self_mem_nhdsWithin,hgQ,hTail] with t ht hq hphys
      have hzS:ζ t∈S h:=J.Rm ht
      have hD:P (ζ t)∈A.D:=(S₀.maps hzS).1
      have hProj:=Ret.rel (P (ζ t)) hD
      change B.Q (Ret.G (P (ζ t)))=F (uPhys t) at hProj
      rw [←J.phys _ hzS] at hProj
      change B.Q (Q (J.T (J.R (g t))))=F (uPhys t) at hProj
      rw [J.TR _ ht,hq,hphys.2] at hProj
      exact hProj.symm
    let D: Set ℂ:={u|u^(d^n)=v}
    have hD:D.Finite:=GeneralMultibrot.PowerCovering.powerFiber_finite (d^n) hdN v hv0
    have hAll:∀ᶠ t:ℝ in 𝓝[>] 0,∃u∈D,uPhys t=rayPt χ c u (t/(d:ℝ)^n):=by
      filter_upwards [self_mem_nhdsWithin,hF] with t ht hFt
      have hG:greenPotential d c (uPhys t)=t/(d:ℝ)^n:=by
        have hG:=congrArg (greenPotential d c) hFt
        rw [greenPotential_iterate d hd,ray_green hd (globalChart d hd) hc hv ht] at hG
        exact (eq_div_iff hdR.ne').mpr (by linarith)
      obtain ⟨a,ha,hs,haP⟩:=physicalStrip_onto hd hc (by rw [hG];exact div_pos ht hdR)
      let u:=stripExp (0,a.2)
      have hu:‖u‖=1:=by simp [u,stripExp_norm]
      have hRay:uPhys t=rayPt χ c u (t/(d:ℝ)^n):=by
        calc
          _=physicalStrip hd c a:=haP.symm
          _=physicalStrip hd c (t/(d:ℝ)^n,a.2):=congrArg (physicalStrip hd c) (Prod.ext (hs.trans hG) rfl)
          _=_:=physicalStrip_as_ray hd c a.2 (t/(d:ℝ)^n)
      have hEq:rayPt χ c (u^(d^n)) t=rayPt χ c v t:=by
        rw [hRay] at hFt
        dsimp only [F,χ] at hFt ⊢
        rw [map_iterate_ray hd (globalChart d hd) hc hu (div_pos ht hdR) n,
          show (d:ℝ)^n*(t/(d:ℝ)^n)=t by field_simp] at hFt
        exact hFt
      have huPow:‖u^(d^n)‖=1:=by simp [norm_pow,hu]
      have hPhi:=congrArg (globalPhi d hd c) hEq
      rw [ray_phi hd (globalChart d hd) hc huPow ht,ray_phi hd (globalChart d hd) hc hv ht] at hPhi
      exact ⟨u,mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos t).ne') hPhi,hRay⟩
    obtain ⟨u,hu,hFreq⟩:=hD.frequently_exists.mp hAll.frequently
    have huPow:u^(d^n)=v:=hu
    have huN:‖u‖=1:=by
      have he:‖u‖^(d^n)=1^(d^n):=by rw [←norm_pow,huPow,hv,one_pow]
      exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hdN.ne').mp he
    obtain ⟨z,hzF,_,hzLand⟩:=RayPullbackLanding.ray_landing_pullback_iterate hd (globalChart d hd) hc huN n
      (w:=p) (by rw [huPow];exact hLand)
    have hzL:Tendsto (fun t:ℝ=>A.H (rayPt χ c u (t/(d:ℝ)^n))) (𝓝[>] 0) (𝓝 (A.H z)):=
      A.H.continuous.continuousAt.tendsto.comp (hzLand.comp hScale)
    have hfEq:∃ᶠ t:ℝ in 𝓝[>] 0,P (ζ t)=A.H (rayPt χ c u (t/(d:ℝ)^n)):=
      (hFreq.and_eventually hH).mono fun t ht=>by rw [←ht.2,ht.1]
    have hzK:z∈K:=by
      by_contra hNo
      have hNo':A.H z∉A.H ''K:=by rintro ⟨w,hw,he⟩;exact hNo (A.H.injective he ▸ hw)
      obtain ⟨V,W',hV,hW,hKV,hzW,hVW⟩:=normal_separation (hK.image A.H.continuous).isClosed
        (isClosed_singleton (x:=A.H z)) (disjoint_singleton_right.mpr hNo')
      obtain ⟨ε,hε,hLow⟩:=S₀.low V (hV.mem_nhdsSet.mpr hKV)
      have hPV:∀ᶠ t:ℝ in 𝓝[>] 0,P (ζ t)∈V:=by
        have him:=continuous_im.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
        filter_upwards [hz.eventually self_mem_nhdsWithin,him.eventually (gt_mem_nhds (show (x:ℂ).im<ε by simpa))] with t ht hti
        exact hLow _ ht hti
      obtain ⟨t,he,hPV,hPW⟩:=(hfEq.and_eventually (hPV.and
        (hzL.eventually (hW.mem_nhds (hzW (mem_singleton _)))))).exists
      exact disjoint_left.mp hVW hPV (he.symm ▸ hPW)
    obtain ⟨q,hq,hqL⟩:=actual_sewn_landed_ray_ordinary_phase hd hc A.H E hK (hKZ.trans hZF) huN hzK hzLand
    have hSource:=(actual_reflected_general_phase R x).comp hz
    have hOther:=hqL.comp hScale
    have hEq:=tendsto_nhds_unique_of_frequently_eq hSource hOther (hfEq.mono fun _ ht=>congrArg θ ht)
    have hzM:z∈M:=by
      rw [hM]
      refine ⟨hzK,?_⟩
      change (criticalIter d c)^[n] z ∈ M'
      rw [hzF]
      exact hp
    exact ⟨u,z,huN,hzM,hzLand,hEq.symm ▸ hqL⟩

end GeneralMultibrot.ActualALMeasuredSelection
