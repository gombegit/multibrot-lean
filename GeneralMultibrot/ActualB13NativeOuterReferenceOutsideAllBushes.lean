/- Source only. A genuine high external arm, truncated on its
actual selected native outer access, anchors an omega ending at
ANY prescribed literal real coordinate of that SAME strip. The
remaining disk path is arbitrary with that exact lift start.
No integer origins are selected modulo a phase; the annular path
is lifted by the very same l that occurs in the retained B10 germ. -/
module
public import GeneralMultibrot.ActualB13HighArmBaseChange
public import GeneralMultibrot.ActualB13PhysicalOmegaStep
public import GeneralMultibrot.ActualB13PhysicalLoopClassGlue
public import GeneralMultibrot.ActualPhysicalNormalizedOuterAccess
public import GeneralMultibrot.ActualOuterAccessLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.CanonicalStripAutomorphism
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 6500000

theorem actual_native_outer_reference_arm_outside_all_bushes
    {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d)
    {Y K:Set ℂ}(B:FilledEnd Y K){b:ℂ}(D:DiskCoordinates B.D b)
    (hx:x∈K){Kall:Set ℂ}(hKG:Kall⊆filledJuliaSet d c){A:ℝ}(hA:A∈landingAngles d hd c x)
    {p R l:ℂ→ℂ}{h:ℝ}
    (L:OuterAccessLift p R h (D.ψ∘B.H∘landedPhysicalRay hd c x A) l)
    (hp:MapsTo p 𝔻 𝔻)
    (hpc:ContinuousOn p 𝔻)
    (hSafe:MapsTo (B.Q∘D.φ∘p) 𝔻 (positivePostcritical d c)ᶜ)
    (hBase:B.Q (D.φ (p 0))=x)
    (hRing:∀z∈S h,B.Q (D.φ (p (l z)))∉Kall)
    {H A₀:ℝ}(hH:0<H){z:ℂ}(hz:z∈S h):
    let Φ:=B.Q∘D.φ∘p
    ∃ω:ℝ→ℂ,
      FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (H,A₀)) (Φ (l z)) ω∧
      FullPath Kallᶜ (directPhysicalStrip hd c (H,A₀)) (Φ (l z)) ω∧
      ∀r:ℝ→ℂ,FullPath 𝔻 (l z) 0 r→
        Lnd (positivePostcritical d c)ᶜ
          (join ω (Φ∘r)) (highPhysicalArm hd c x H A₀ A):=by
  intro Φ
  obtain ⟨ε,hε,γ,hγc,hγm,hγ0⟩:=L.arc
  have hRay:Tendsto (fun t:ℝ=>physicalStrip hd c (t,A)) (𝓝[>]0) (𝓝 x):=by
    simp only[physicalStrip_eq_angle_ray]
    exact hA
  obtain ⟨δ,hδ,hHost⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1
    (hRay (B.Vjordan.isOpen.mem_nhds (B.KV hx)))
  have hProj(t:ℝ)(ht:t∈Ioo 0 (min ε δ)):Φ (l (γ t))=physicalStrip hd c (t,A):=by
    have hεt:t∈Ioo 0 ε:=Ioo_subset_Ioo_right (min_le_left _ _) ht
    have hδt:t∈Ioo 0 δ:=Ioo_subset_Ioo_right (min_le_right _ _) ht
    have hV:=hHost hδt
    change B.Q (D.φ (p (l (γ t))))=_
    rw[L.proj _ (hγm _ hεt).1,(hγm _ hεt).2]
    change B.Q (D.φ (D.ψ (B.H (landedPhysicalRay hd c x A t))))=_
    rw[landedPhysicalRay,if_neg ht.1.ne',D.left _ (B.HV (mem_image_of_mem B.H hV))]
    exact B.QH hV
  have hΦc:ContinuousOn Φ 𝔻:=B.Qdiff.continuousOn.comp
    (D.φd.continuousOn.comp hpc hp) (D.φb.mapsTo.comp hp)
  let η:=min ε δ/2
  have hη:0<η:=half_pos (lt_min hε hδ)
  have hηlt:η<min ε δ:=half_lt_self (lt_min hε hδ)
  have hηε:η<ε:=hηlt.trans_le (min_le_left _ _)
  let a:=γ η
  have ha:a∈S h:=(hγm _ ⟨hη,hηε⟩).1
  let q:ℝ→ℝ:=fun t=>η*min 1 (2*(1-t))
  have hqc:Continuous q:=by dsimp[q];fun_prop
  have hq0:q 0=η:=by norm_num[q]
  have hq1:q 1=0:=by norm_num[q]
  have hq(t:ℝ)(ht:t∈Ico 0 1):q t∈Ioo 0 (min ε δ):=by
    refine ⟨mul_pos hη (lt_min zero_lt_one (by linarith[ht.2])),?_⟩
    have hle:q t≤η:=by
      dsimp[q]
      simpa using mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (2*(1-t))) hη.le
    exact hle.trans_lt hηlt
  let f:ℝ→ℂ:=fun t=>l (γ (q t))
  have hfm:MapsTo f (Ico 0 1) 𝔻:=fun t ht=>L.maps (hγm _ (Ioo_subset_Ioo_right (min_le_left _ _) (hq t ht))).1
  have hfc:ContinuousOn f (Ico 0 1):=
    L.holo.continuousOn.comp (hγc.comp hqc.continuousOn
      (fun t ht=>Ioo_subset_Ioo_right (min_le_left _ _) (hq t ht))) (fun t ht=>
        (hγm _ (Ioo_subset_Ioo_right (min_le_left _ _) (hq t ht))).1)
  have hqL:Tendsto q (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2
    ⟨by simpa only[hq1] using (hqc.continuousAt (x:=(1:ℝ))).tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds),
      (show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsLT zero_lt_one).mono fun t ht=>(hq t ⟨ht.1.le,ht.2⟩).1⟩
  have hf1:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0):=hγ0.comp hqL
  have hf0:Tendsto f (𝓝[>] (0:ℝ)) (𝓝 (l a)):=by
    have H:ContinuousWithinAt f (Ico (0:ℝ) 1) 0:=hfc 0 ⟨le_rfl,zero_lt_one⟩
    have hsub:𝓝[>] (0:ℝ)≤𝓝[Ico (0:ℝ) 1] (0:ℝ):=le_inf nhdsWithin_le_nhds
      (le_principal_iff.mpr ((show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono fun t ht=>⟨ht.1.le,ht.2⟩))
    change Tendsto f (𝓝[Ico (0:ℝ) 1] (0:ℝ)) (𝓝 (f 0)) at H
    simpa only[f,hq0,a] using H.mono_left hsub
  let τ:=TauCeti.extendIoo (0:ℝ) 1 (l a) 0 f
  have hτ0:τ 0=l a:=TauCeti.extendIoo_apply_of_le_left le_rfl
  have hτ1:τ 1=0:=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl
  have hτI:∀t∈Ioo (0:ℝ) 1,τ t=f t:=fun _ ht=>TauCeti.extendIoo_apply_of_mem_Ioo ht
  have hτc:ContinuousOn τ I₁:=TauCeti.continuousOn_Icc_extendIoo (hfc.mono Ioo_subset_Ico_self) hf0 hf1
  have hτm:MapsTo τ I₁ 𝔻:=by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · rw[←h,hτ0];exact L.maps ha
    rcases ht.2.eq_or_lt with h'|h'
    · rw[h',hτ1];exact mem_ball_self one_pos
    · rw[hτI _ ⟨h,h'⟩];exact hfm ⟨h.le,h'⟩
  have hτ:FullPath 𝔻 (l a) 0 τ:=⟨hτc,hτm,hτ0,hτ1⟩
  have hτP:EqOn (Φ∘τ) (highPhysicalArm hd c x η A A) I₁:=by
    intro t ht
    rcases ht.2.eq_or_lt with h|h
    · rw[h,Function.comp_apply,hτ1,highPhysicalArm,if_pos rfl]
      exact hBase
    · have hF:τ t=f t:=by
        rcases ht.1.eq_or_lt with e|e
        · rw[←e,hτ0];simp[f,a,hq0]
        · exact hτI _ ⟨e,h⟩
      change Φ (τ t)=_
      rw[hF,show Φ (f t)=physicalStrip hd c (q t,A) from hProj _ (hq t ⟨ht.1,h⟩)]
      rw[highPhysicalArm,if_neg h.ne]
      have hLog:highLogArm η A A t=(q t:ℂ)+(2*Real.pi*A:ℝ)*I:=by simp [highLogArm,q]
      rw [physicalStrip_eq_angle_ray,hLog]
      simp only [rayPt,phaseAngle,exp_add,←ofReal_exp]
  let s:ℝ→ℂ:=fun t=>(1-t:ℝ) • a+t • z
  have hs:MapsTo s I₁ (S h):=by
    intro t ht
    exact (convex_S h) ha hz (sub_nonneg.2 ht.2) ht.1 (by ring)
  let v:ℝ→ℂ:=fun t=>l (s t)
  have hv:FullPath 𝔻 (l a) (l z) v:=⟨L.holo.continuousOn.comp (by fun_prop) hs,
    L.maps.comp hs,by simp[v,s],by simp[v,s]⟩
  let u:=actualDirectHighAccessBridge hd c A₀ A H η
  have hu:FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (H,A₀)) (directPhysicalStrip hd c (η,A)) u:=by
    let t:=min H η
    have ht:0<t:=lt_min hH hη
    exact (actual_high_join_path hd hc ht (s:=(H,A₀)) (e:=(η,A)) (min_le_left H η) (min_le_right H η)).mono inter_subset_right
  have he:Φ (l a)=directPhysicalStrip hd c (η,A):=by
    have H:=hProj η ⟨hη,hηlt⟩
    simpa only[physicalStrip_eq_angle_ray,directPhysicalStrip] using H
  have hu':FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (H,A₀)) (Φ (l a)) u:=he.symm ▸ hu
  let ω:=join u (Φ∘v)
  have hv':FullPath (positivePostcritical d c)ᶜ (Φ (l a)) (Φ (l z)) (Φ∘v):=hv.compOn hΦc hSafe
  have huK:FullPath Kallᶜ (directPhysicalStrip hd c (H,A₀)) (Φ (l a)) u:=by
    let v₀:=min H η
    have hv₀:0<v₀:=lt_min hH hη
    have U:=actual_high_join_path hd hc hv₀ (s:=(H,A₀)) (e:=(η,A)) (min_le_left H η) (min_le_right H η)
    rw[he]
    refine U.mono ?_
    intro w hw hW
    have hZero:=greenPotential_zero_of_mem_filled hd (hKG hW)
    have hw' : v₀≤greenPotential d c w:=hw.1
    rw [hZero] at hw'
    exact not_le_of_gt hv₀ hw'
  have hvK:FullPath Kallᶜ (Φ (l a)) (Φ (l z)) (Φ∘v):=by
    refine ⟨hv'.1,?_,hv'.2.2⟩
    intro t ht
    exact hRing _ (hs ht)
  refine ⟨ω,hu'.cat hv',huK.cat hvK,?_⟩
  intro r hr
  have hvr:=actual_same_disk_cap_reselection hΦc hSafe (hv.cat hr) hτ
  have hvr':Lnd (positivePostcritical d c)ᶜ (join (Φ∘v) (Φ∘r)) (highPhysicalArm hd c x η A A):=by
    have hJoin:Φ ∘ join v r=join (Φ ∘ v) (Φ ∘ r):=by
      funext t
      by_cases e:t≤1/2 <;> simp only [Function.comp_apply,GeneralMultibrot.ActualB13LandedPathClass.join,e,ite_true,ite_false]
    rw[hJoin] at hvr
    exact hvr.congr (fun _ _=>rfl) hτP
  have hRel:=hu'.refl_class.cat hvr' (by rw[join_zero,hu'.2.2.2,hv'.2.2.1])
  have hAssoc:=actual_landed_concat_assoc hu' hv' (hr.compOn hΦc hSafe).asLanded
  exact hAssoc.trans (hRel.trans (actual_high_arm_base_change hd hc hη hH hA))

end GeneralMultibrot.ActualNormalizedFilledEnd
