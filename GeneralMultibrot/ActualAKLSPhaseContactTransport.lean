/- Transport the actual marked physical contact comparison to any
regular iterate of the repelling orbit. The inverse neighborhood on
the target little phase is genuinely pulled into the original little
fill by its full return, not by an assumed inverse of the critical
phase map. Canonical exterior germs propagate by actual conjugacy. -/
module
public import GeneralMultibrot.ActualAKLSPrimitiveContactSew
public import GeneralMultibrot.ActualAKLSFinitePhaseComparisons
public import GeneralMultibrot.RigidityExteriorNormalization
public import GeneralMultibrot.MovingOrbitInverse

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.MovingOrbitInverse GeneralMultibrot.ActualAKLSFinitePhaseComparisons
open GeneralMultibrot.ActualAKLSQCLocalDistortion GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.RigidityExteriorNormalization GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
namespace GeneralMultibrot.ActualAKLSPhaseContactTransport
set_option maxHeartbeats 5500000

/-- Every actual regular orbit germ of a point on a repelling
periodic orbit extends to a genuine global analytic QC map. -/
theorem actual_global_regular_periodic_iterate_germ {d n:ℕ}(hd:2≤d)(hn:0<n)
    {a x:ℂ}(ha:a∈RepellingInfinite d)(hFix:(criticalIter d a)^[n] x=x)(i:ℕ):
    ∃A:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic A β∧
      ∃V:Set ℂ,IsOpen V∧x∈V∧EqOn A ((criticalIter d a)^[i]) V:=by
  have hFixI:orbitPoint d a (orbitPoint d a x i) n=orbitPoint d a x i:=by
    change (criticalIter d a)^[n] ((criticalIter d a)^[i] x)=(criticalIter d a)^[i] x
    rw [←iterate_add_apply,Nat.add_comm n i,iterate_add_apply,hFix]
  have hDer:cycleMultiplier d a x i≠0:=
    actual_preperiodic_multiplier_ne_zero hd ha hn rfl hFixI
  obtain ⟨η,hη,r,hr,hInj⟩:=moving_orbit_locally_injective hDer
  have hInj':InjOn ((criticalIter d a)^[i]) (ball x r):=
    (hInj a (mem_ball_self hη)).mono ball_subset_closedBall
  obtain ⟨A,β,hA,V,hV,hXV,_,hEq⟩:=actual_globalize_compact_univalent
    (U:=ball x r) (K:={x}) isOpen_ball ((convex_ball x r).isSimplyConnected ⟨x,mem_ball_self hr⟩)
    isBounded_ball isCompact_singleton (singleton_nonempty _) (singleton_subset_iff.2 (mem_ball_self hr))
    ((differentiable_criticalIter d a).iterate i).differentiableOn hInj'
  exact ⟨A,β,hA,V,hV,hXV (mem_singleton _),hEq⟩

lemma actual_canonical_exterior_iterate {d:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {z:ℂ}(hz:z∉filledJuliaSet d a)(i:ℕ):
    globalChi d hd b (globalPhi d hd a ((criticalIter d a)^[i] z))=
      (criticalIter d b)^[i] (globalChi d hd b (globalPhi d hd a z)):=by
  let f:=criticalIter d a
  let g:=criticalIter d b
  let E:=fun w=>globalChi d hd b (globalPhi d hd a w)
  have hOut(j:ℕ):f^[j] z∉filledJuliaSet d a:=by
    induction j with
    | zero=>simpa using hz
    | succ j ih=>
      intro h
      rw [iterate_succ_apply'] at h
      have he:f^[j] z∈f⁻¹' filledJuliaSet d a:=h
      rw [preimage_filledJuliaSet hd a] at he
      exact ih he
  have hConj:∀w∉filledJuliaSet d a,E (f w)=g (E w):=
    (actual_exterior_conjugacy d hd ha hb).2.2.2
  change E (f^[i] z)=g^[i] (E z)
  induction i with
  | zero=>rfl
  | succ i ih=>rw [iterate_succ_apply',iterate_succ_apply',hConj _ (hOut i),ih]

/-- Local inverse of the true i-phase at a periodic mark belongs to
the original little fill whenever it is in the actual return source.
No inverse of the global degree-d phase map is postulated. -/
theorem actual_phase_inverse_in_littleFill {d n i:ℕ}{a:ℂ}
    (L:LittleReturn d a n)(hi:i≤n){w:ℂ}
    (hw:w∈L.U)(hImg:(criticalIter d a)^[i] w∈(criticalIter d a)^[i] '' littleFill L):
    w∈littleFill L:=by
  obtain ⟨v,hv,hEq⟩:=hImg
  have hF:(criticalIter d a)^[n] w=(criticalIter d a)^[n] v:=by
    calc
      _=(criticalIter d a)^[n-i] ((criticalIter d a)^[i] w):=by rw [←iterate_add_apply,Nat.sub_add_cancel hi]
      _=(criticalIter d a)^[n-i] ((criticalIter d a)^[i] v):=by rw [hEq]
      _=(criticalIter d a)^[n] v:=by rw [←iterate_add_apply,Nat.sub_add_cancel hi]
  have hwF:(criticalIter d a)^[n] w∈littleFill L:=hF.symm ▸ littleFill_return_invariant L hv
  intro j
  cases j with
  | zero=>simpa using hw
  | succ j=>rw [iterate_succ_apply];exact hwF j

/-- Low real-time ray data and low positive Green-height data are
equivalent by the literal exponential height parametrization. -/
theorem actual_contact_real_time_to_height {d n:ℕ}(hd:2≤d)(hn:0<n){a b u:ℂ}
    {J:ℂ→ℂ}
    (hRay:∃T:ℝ,∀t≤T,J (realRayTime d hd a u n t)=realRayTime d hd b u n t)
    (hCanonical:∃T:ℝ,∀t≤T,
      J=ᶠ[𝓝 (realRayTime d hd a u n t)](fun z=>globalChi d hd b (globalPhi d hd a z))):
    ∃ε>0,∀s>0,s<ε→
      J (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u s ∧
      J=ᶠ[𝓝 (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)]
        (fun z=>globalChi d hd b (globalPhi d hd a z)):=by
  obtain ⟨T,hT⟩:=hRay
  obtain ⟨T',hT'⟩:=hCanonical
  let D:=Real.log ((d:ℝ)^n)
  have hD:0<D:=Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hn.ne')
  refine ⟨Real.exp (min T T'*D),Real.exp_pos _,?_⟩
  intro s hs hε
  let t:=Real.log s/D
  have hTL:t<min T T':=(div_lt_iff₀ hD).2 ((Real.log_lt_iff_lt_exp hs).2 hε)
  have ht:Real.exp (t*D)=s:=by dsimp [t];rw [div_mul_cancel₀ _ hD.ne',Real.exp_log hs]
  have heA:realRayTime d hd a u n t=rayPt (fun p=>globalChi d hd p.1 p.2) a u s:=by
    unfold realRayTime actualRay
    change rayPt _ a u (Real.exp (t*D))=_
    rw [ht]
  have heB:realRayTime d hd b u n t=rayPt (fun p=>globalChi d hd p.1 p.2) b u s:=by
    unfold realRayTime actualRay
    change rayPt _ b u (Real.exp (t*D))=_
    rw [ht]
  exact ⟨by simpa only [heA,heB] using hT t (hTL.le.trans (min_le_left _ _)),
    by simpa only [heA] using hT' t (hTL.le.trans (min_le_right _ _))⟩

/-- Transport a genuine local contact map through the actual
noncritical i-th orbit germ. The given phase comparison H_i only
needs its true germ compatibility with H_0; all other local marking
and inverse-fill conclusions are proved from the actual dynamics. -/
theorem actual_phase_contact_transport {d n i:ℕ}(hd:2≤d)(hn:0<n)(hi:i≤n)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (L:LittleReturn d a n)(hx:x∈littleFill L)
    (hxFix:(criticalIter d a)^[n] x=x)(hyFix:(criticalIter d b)^[n] y=y)
    {u:ℂ}(hu:‖u‖=1)
    (hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x))
    {J₀ H₀ Hᵢ:ℂ→ℂ}{β₀:NoWanderingDomains.BeltramiCoeff}
    (hJ₀:NoWanderingDomains.IsQCAnalytic J₀ β₀)(hXY:J₀ x=y)
    (hRay:∃ε>0,∀s>0,s<ε→
      J₀ (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)=
        rayPt (fun p=>globalChi d hd p.1 p.2) b u s ∧
      J₀=ᶠ[𝓝 (rayPt (fun p=>globalChi d hd p.1 p.2) a u s)]
        (fun z=>globalChi d hd b (globalPhi d hd a z)))
    (hLocal:∃δ>0,∀z∈(littleFill L\{x})∩ball x δ,J₀=ᶠ[𝓝 z]H₀)
    (hHi:∀ᶠ z in 𝓝 x,Hᵢ ((criticalIter d a)^[i] z)=(criticalIter d b)^[i] (H₀ z)):
    let xᵢ:=(criticalIter d a)^[i] x
    let yᵢ:=(criticalIter d b)^[i] y
    let uᵢ:=u^(d^i)
    ∃Jᵢ:ℂ→ℂ,∃βᵢ:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic Jᵢ βᵢ∧
      Jᵢ xᵢ=yᵢ∧
      (∃ε>0,∀s>0,s<ε→
        Jᵢ (rayPt (fun p=>globalChi d hd p.1 p.2) a uᵢ s)=
          rayPt (fun p=>globalChi d hd p.1 p.2) b uᵢ s ∧
        Jᵢ=ᶠ[𝓝 (rayPt (fun p=>globalChi d hd p.1 p.2) a uᵢ s)]
          (fun z=>globalChi d hd b (globalPhi d hd a z)))∧
      ∃δ>0,∀z∈(((criticalIter d a)^[i] '' littleFill L)\{xᵢ})∩ball xᵢ δ,Jᵢ=ᶠ[𝓝 z]Hᵢ:=by
  let f:=criticalIter d a
  let g:=criticalIter d b
  let xi:=f^[i] x
  let yi:=g^[i] y
  let E:=fun z=>globalChi d hd b (globalPhi d hd a z)
  obtain ⟨A,βA,hA,Va,hVao,hXa,hAE⟩:=actual_global_regular_periodic_iterate_germ hd hn ha hxFix i
  obtain ⟨B,βB,hB,Vb,hVbo,hYb,hBE⟩:=actual_global_regular_periodic_iterate_germ hd hn hb hyFix i
  let A':=hA.1.1.homeomorph A
  obtain ⟨βI,hI,_⟩:=actual_qc_inversion_K hA
  obtain ⟨βJ,hJ⟩:=qc_comp hJ₀ hI
  obtain ⟨βF,hF⟩:=qc_comp hB hJ
  let F:ℂ→ℂ:=B∘J₀∘A'.symm
  have hFX:F xi=yi:=by
    have he:A'.symm xi=x:=A'.symm_apply_eq.2 (hAE hXa).symm
    change B (J₀ (A'.symm xi))=yi
    rw [he,hXY];exact hBE hYb
  let W:=Va∩J₀⁻¹' Vb
  have hWo:IsOpen W:=hVao.inter (hVbo.preimage hJ₀.1.1.continuous)
  have hxW:x∈W:=⟨hXa,by change J₀ x∈Vb;rw [hXY];exact hYb⟩
  have hEq(z:ℂ)(hz:z∈W):F (A z)=g^[i] (J₀ z):=by
    change B (J₀ (A'.symm (A' z)))=_
    rw [A'.symm_apply_apply];exact hBE hz.2
  refine ⟨F,βF,hF,hFX,?_,?_⟩
  · obtain ⟨ε₀,hε₀,hRay₀⟩:=hRay
    obtain ⟨ε₁,hε₁,hNear⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 (hLand.eventually (hWo.mem_nhds hxW))
    let D:ℝ:=(d:ℝ)^i
    have hD:0<D:=by positivity
    let ε:=min ε₀ ε₁
    refine ⟨D*ε,mul_pos hD (lt_min hε₀ hε₁),?_⟩
    intro t ht htL
    let s:=t/D
    have hs:0<s:=div_pos ht hD
    have hsε:s<ε:=(div_lt_iff₀ hD).2 (by simpa only [mul_comm] using htL)
    have hs₀:s<ε₀:=hsε.trans_le (min_le_left _ _)
    have hs₁:s<ε₁:=hsε.trans_le (min_le_right _ _)
    let z:=rayPt (fun p=>globalChi d hd p.1 p.2) a u s
    let zi:=rayPt (fun p=>globalChi d hd p.1 p.2) a (u^(d^i)) t
    have hzW:z∈W:=hNear ⟨hs,hs₁⟩
    have hScale:D*s=t:=by dsimp [s];field_simp
    have heA:f^[i] z=zi:=by
      have e:=map_iterate_ray hd (globalChart d hd) ha.1 hu hs i
      change f^[i] z=rayPt _ a (u^(d^i)) (D*s) at e
      rw [hScale] at e;exact e
    have heB:g^[i] (J₀ z)=rayPt (fun p=>globalChi d hd p.1 p.2) b (u^(d^i)) t:=by
      rw [(hRay₀ s hs hs₀).1]
      have e:=map_iterate_ray hd (globalChart d hd) hb.1 hu hs i
      change _=rayPt _ b (u^(d^i)) (D*s) at e
      rw [hScale] at e;exact e
    have hAz:A z=zi:=(hAE hzW.1).trans heA
    refine ⟨?_,?_⟩
    · change F zi=rayPt _ b (u^(d^i)) t
      rw [←hAz,hEq z hzW,heB]
    · have hzOut:z∉filledJuliaSet d a:=ray_not_mem_filledJulia hd (globalChart d hd) ha.1 hu hs
      have hWn:W∈𝓝 z:=hWo.mem_nhds hzW
      have hOutn:(filledJuliaSet d a)ᶜ∈𝓝 z:=(isClosed_filledJuliaSet hd a).isOpen_compl.mem_nhds hzOut
      have hCn:J₀=ᶠ[𝓝 z]E:=(hRay₀ s hs hs₀).2
      have hGerm:(fun w=>F (A w))=ᶠ[𝓝 z](fun w=>E (A w)):=by
        filter_upwards [hWn,hOutn,hCn] with w hw hOut hJw
        have hwA:A w=f^[i] w:=hAE hw.1
        rw [hEq w hw,hJw,hwA]
        exact (actual_canonical_exterior_iterate hd ha.1 hb.1 hOut i).symm
      have hInv:A'.symm zi=z:=A'.symm_apply_eq.2 hAz.symm
      have hT:Tendsto A'.symm (𝓝 zi) (𝓝 z):=by
        simpa only [hInv] using A'.symm.continuous.continuousAt.tendsto (x:=zi)
      filter_upwards [hGerm.comp_tendsto hT] with w hw
      change F (A' (A'.symm w))=E (A' (A'.symm w)) at hw
      simpa only [A'.apply_symm_apply] using hw
  · obtain ⟨δ₀,hδ₀,hL₀⟩:=hLocal
    obtain ⟨O,hOEq,hOo,hXO⟩:=_root_.mem_nhds_iff.1 hHi
    let W':=W∩L.U∩ball x δ₀∩O
    have hW'o:IsOpen W':=((hWo.inter L.Uopen).inter isOpen_ball).inter hOo
    have hxW':x∈W':=⟨⟨⟨hxW,littleFill_subset_U L hx⟩,mem_ball_self hδ₀⟩,hXO⟩
    have hInv:A'.symm xi=x:=A'.symm_apply_eq.2 (hAE hXa).symm
    have hT:Tendsto A'.symm (𝓝 xi) (𝓝 x):=by
      simpa only [hInv] using A'.symm.continuous.continuousAt.tendsto (x:=xi)
    obtain ⟨δ,hδ,hNear⟩:=Metric.mem_nhds_iff.1 (hT.eventually (hW'o.mem_nhds hxW'))
    refine ⟨δ,hδ,?_⟩
    rintro z ⟨⟨hz,hzx⟩,hzδ⟩
    let w:=A'.symm z
    have hwW:w∈W':=hNear hzδ
    have hAzw:A w=z:=A'.apply_symm_apply _
    have hwV:w∈Va:=hwW.1.1.1.1
    have hfw:f^[i] w=z:=(hAE hwV).symm.trans hAzw
    have hwL:w∈littleFill L:=actual_phase_inverse_in_littleFill L hi hwW.1.1.2 (hfw.symm ▸ hz)
    have hwx:w≠x:=fun he=>hzx (by rw [←hfw,he];rfl)
    have hEq₀:J₀=ᶠ[𝓝 w]H₀:=hL₀ w ⟨⟨hwL,hwx⟩,hwW.1.2⟩
    have hGerm:(fun v=>F (A v))=ᶠ[𝓝 w](fun v=>Hᵢ (A v)):=by
      filter_upwards [hW'o.mem_nhds hwW,hEq₀] with v hv hE
      have hvA:v∈Va:=hv.1.1.1.1
      rw [hEq v hv.1.1.1,hE,hAE hvA,hOEq hv.2]
    have hT':Tendsto A'.symm (𝓝 z) (𝓝 w):=A'.symm.continuous.continuousAt.tendsto
    filter_upwards [hGerm.comp_tendsto hT'] with v hv
    change F (A' (A'.symm v))=Hᵢ (A' (A'.symm v)) at hv
    simpa only [A'.apply_symm_apply] using hv

end GeneralMultibrot.ActualAKLSPhaseContactTransport
