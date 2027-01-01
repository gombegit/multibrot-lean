/-
Private general-degree Multibrot. Complete annular filling, with all
genuine low annular coordinates retained. The arbitrary QC cap is
not falsely identified with the original low radial parameter: the
actual holomorphic injection on that portion is the inverse of the
straightened inner chart composed with the original physical projection.
Both definitions agree on an honest analytic overlap, and their images
exhaust exactly the filled disk minus its true lifted inner continuum.
-/
module
public import GeneralMultibrot.ActualJordanCollarFilling
public import GeneralMultibrot.ActualLowAnnularExhaustion

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.ActualCompleteAnnularFilling
open GeneralMultibrot.ActualFilledCollarStraightening
set_option maxHeartbeats 2200000

def ring (l T:ℝ):Set ℂ:={w:ℂ|l<‖w‖∧‖w‖<T}

lemma ring_open(l T:ℝ):IsOpen (ring l T):=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

structure CompleteFilledChart (K D₀:Set ℂ)(P:ℂ→ℂ)(l T:ℝ)
    (D C:Set ℂ)(Q J:ℂ→ℂ):Prop where
  disk:IsOpen D
  bounded:Bornology.IsBounded D
  diskHomeo:Nonempty ((ball (0:ℂ) T) ≃ₜ D)
  compact:IsCompact C
  contained:C⊆D
  physical:DifferentiableOn ℂ Q D
  unramified:∀z∈D,deriv Q z≠0
  inner:BijOn Q C K
  cap:∃ H:ℂ≃ₜℂ,H '' K=C∧H '' D₀⊆D∧DifferentiableOn ℂ H D₀∧EqOn (Q∘H) id D₀∧EqOn J (H∘P) (ring l 1)
  chart:DifferentiableOn ℂ J (ring l T)
  annular:BijOn J (ring l T) (D\C)
  relates:∀w∈ring l T,Q (J w)=P w

/-- True complete filled chart from an actual lower one-to-one
collar and a possibly globally many-to-one holomorphic outer
annular map. This preserves every original annular point. -/
theorem actual_complete_filled_annular_chart {K D₀:Set ℂ}{P:ℂ→ℂ}
    {Ω:ℂ≃ₜℂ}{μ:NoWanderingDomains.BeltramiCoeff}
    (hK:IsCompact K)(hKD:K⊆D₀)(hΩ:NoWanderingDomains.IsQCAnalytic Ω μ)
    (hΩBall:BijOn Ω (ball (0:ℂ) 1) D₀)
    {l r R T:ℝ}(hl:0<l)(hlr:l<r)(hr:r<1)(hR:1<R)(hRT:R<T)
    (hP:DifferentiableOn ℂ P (ring l T))
    (hPne:∀w∈ring l T,deriv P w≠0)
    (hEq:EqOn Ω P (ring r R))
    (hLow:BijOn P (ring l 1) (D₀\K)):
    ∃ D C:Set ℂ,∃ Q J:ℂ→ℂ,CompleteFilledChart K D₀ P l T D C Q J:=by
  have hr0:0<r:=hl.trans hlr
  have hrR:r<R:=hr.trans hR
  have hSub:ring r T⊆ring l T:=fun w hw=>⟨hlr.trans hw.1,hw.2⟩
  obtain ⟨E,Q,D,hDE,hDo,hDb,hQ,hQne,hQInner,hQOuter⟩:=actual_filled_annular_projection
    hΩ hr0 hrR hRT (hP.mono hSub) (fun w hw=>hPne w (hSub hw)) hEq
  let B:=E '' ball (0:ℂ) 1
  have hBo:IsOpen B:=E.isOpenMap _ isOpen_ball
  have hBD:B⊆D:=by rw [hDE];exact image_mono (ball_subset_ball (hR.trans hRT).le)
  have hQB:BijOn Q B D₀:=by
    have he:∀w∈ball (0:ℂ) 1,Q (E w)=Ω w:=fun w hw=>hQInner w (ball_subset_ball hR.le hw)
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨w,hw,rfl⟩;rw [he w hw];exact hΩBall.mapsTo hw
    · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h
      apply congrArg E
      apply Ω.injective
      rwa [←he u hu,←he v hv]
    · intro w hw
      obtain ⟨z,hz,rfl⟩:=hΩBall.surjOn hw
      exact ⟨E z,mem_image_of_mem _ hz,he z hz⟩
  let C:=(E∘Ω.symm) '' K
  have hCc:IsCompact C:=hK.image (E.continuous.comp Ω.symm.continuous)
  have hCB:C⊆B:=by
    rintro w ⟨z,hz,rfl⟩
    obtain ⟨u,hu,he⟩:=hΩBall.surjOn (hKD hz)
    refine ⟨u,hu,?_⟩
    change E u=E (Ω.symm z)
    rw [←he,Ω.symm_apply_apply]
  have hQC:BijOn Q C K:=by
    refine ⟨?_,hQB.injOn.mono hCB,?_⟩
    · rintro w ⟨z,hz,rfl⟩
      obtain ⟨u,hu,he⟩:=hΩBall.surjOn (hKD hz)
      rw [←he,Function.comp_apply,Ω.symm_apply_apply,hQInner u (ball_subset_ball hR.le hu),he]
      exact hz
    · intro z hz
      obtain ⟨u,hu,he⟩:=hΩBall.surjOn (hKD hz)
      refine ⟨(E∘Ω.symm) z,mem_image_of_mem _ hz,?_⟩
      rw [←he,Function.comp_apply,Ω.symm_apply_apply,hQInner u (ball_subset_ball hR.le hu)]
  let L:=invFunOn Q B
  have hLd:DifferentiableOn ℂ L D₀:=by
    have he:=DifferentiableOn.invFunOn (hQ.mono hBD) hBo hQB.injOn
    rw [hQB.image_eq] at he
    exact he
  have hLI:=hQB.invOn_invFunOn
  let H:=Ω.symm.trans E
  have hHC:H '' K=C:=rfl
  have hHB:H '' D₀⊆B:=by
    rintro _ ⟨w,hw,rfl⟩
    obtain ⟨z,hz,he⟩:=hΩBall.surjOn hw
    refine ⟨z,hz,?_⟩
    change E z=E (Ω.symm w)
    rw [←he,Ω.symm_apply_apply]
  have hHQ:EqOn (Q∘H) id D₀:=by
    intro w hw
    obtain ⟨z,hz,he⟩:=hΩBall.surjOn hw
    change Q (E (Ω.symm w))=w
    rw [←he,Ω.symm_apply_apply,hQInner z (ball_subset_ball hR.le hz)]
  have hHId:EqOn H L D₀:=by
    intro w hw
    have hB:H w∈B:=hHB (mem_image_of_mem _ hw)
    have he:Q (H w)=w:=hHQ hw
    exact (hLI.1 hB).symm.trans (congrArg L he)
  have hHd:DifferentiableOn ℂ H D₀:=hLd.congr hHId
  let J:ℂ→ℂ:=fun w=>if ‖w‖<1 then (E∘Ω.symm∘P) w else E w
  have hJlow:EqOn J (E∘Ω.symm∘P) (ring l 1):=fun w hw=>if_pos hw.2
  have hJlow':EqOn J (L∘P) (ring l 1):=by
    intro w hw
    obtain ⟨z,hz,he⟩:=hΩBall.surjOn (hLow.mapsTo hw).1
    have hJw:J w=E z:=by rw [hJlow hw];change E (Ω.symm (P w))=E z;rw [←he,Ω.symm_apply_apply]
    have hQw:Q (E z)=P w:=(hQInner z (ball_subset_ball hR.le hz)).trans he
    rw [hJw]
    change E z=L (P w)
    rw [←hQw]
    exact (hLI.1 (mem_image_of_mem E hz)).symm
  have hJhigh:EqOn J E (ring r T):=by
    intro w hw
    by_cases hn:‖w‖<1
    · have he:=hEq (show w∈ring r R from ⟨hw.1,hn.trans hR⟩)
      change (if ‖w‖<1 then (E∘Ω.symm∘P) w else E w)=E w
      rw [if_pos hn]
      change E (Ω.symm (P w))=E w
      rw [←he,Ω.symm_apply_apply]
    · exact if_neg hn
  have hEHigh:DifferentiableOn ℂ E (ring r T):=by
    -- The outer MRMT coordinate is analytic: its true inverse
    -- is local conformal on the annular source image. This follows
    -- also by local inversion of the two genuine projections. Here
    -- the actual physical Q and P agree under E, both unramified.
    intro w hw
    have hDmem:E w∈D:=by rw [hDE];exact mem_image_of_mem _ (mem_ball_zero_iff.mpr hw.2)
    have hQa:AnalyticAt ℂ Q (E w):=hQ.analyticAt (hDo.mem_nhds hDmem)
    obtain ⟨I,hIa,hI0,hId,hLeft,hRight⟩:=GeneralMultibrot.UnboundedPLYLin.exists_local_inverse
      hQa (hQOuter w hw) (hQa.differentiableAt.hasDerivAt) (hQne _ hDmem)
    have hEeq:(⇑E:ℂ→ℂ)=ᶠ[𝓝 w] (fun v=>I (P v)):=by
      filter_upwards [E.continuous.continuousAt.eventually hLeft,(ring_open r T).mem_nhds hw] with v hV hv
      rw [←hQOuter v hv]
      exact hV.symm
    have hPd: DifferentiableAt ℂ P w:=hP.differentiableAt ((ring_open l T).mem_nhds (hSub hw))
    have hIdAt:DifferentiableAt ℂ I (P w):=hIa.differentiableAt
    exact (hIdAt.comp w hPd).congr_of_eventuallyEq hEeq |>.differentiableWithinAt
  have hJd:DifferentiableOn ℂ J (ring l T):=by
    intro w hw
    by_cases hw1:‖w‖<1
    · have hwL:w∈ring l 1:=⟨hw.1,hw1⟩
      have hd:=hLd.comp (hP.mono (show ring l 1⊆ring l T from fun w hw=>⟨hw.1,hw.2.trans (hR.trans hRT)⟩))
        (fun w hw=>(hLow.mapsTo hw).1)
      exact ((hd.congr hJlow').differentiableAt ((ring_open l 1).mem_nhds hwL)).differentiableWithinAt
    · have hwR:w∈ring r T:=⟨hr.trans_le (le_of_not_gt hw1),hw.2⟩
      exact ((hEHigh.congr hJhigh).differentiableAt ((ring_open r T).mem_nhds hwR)).differentiableWithinAt
  have hJmaps:MapsTo J (ring l T) (D\C):=by
    intro w hw
    by_cases hw1:‖w‖<1
    · have hwL:w∈ring l 1:=⟨hw.1,hw1⟩
      obtain ⟨z,hz,he⟩:=hΩBall.surjOn (hLow.mapsTo hwL).1
      have hJw:J w=E z:=by rw [hJlow hwL];change E (Ω.symm (P w))=E z;rw [←he,Ω.symm_apply_apply]
      refine ⟨?_,?_⟩
      · rw [hJw];exact hBD (mem_image_of_mem _ hz)
      · intro hCw
        have hKz:=hQC.mapsTo hCw
        rw [hJw,hQInner z (ball_subset_ball hR.le hz),he] at hKz
        exact (hLow.mapsTo hwL).2 hKz
    · have he:J w=E w:=hJhigh ⟨hr.trans_le (le_of_not_gt hw1),hw.2⟩
      refine ⟨?_,?_⟩
      · rw [he,hDE];exact mem_image_of_mem _ (mem_ball_zero_iff.mpr hw.2)
      · intro hCw
        obtain ⟨z,hz,he'⟩:=hCB hCw
        have hz':z=w:=E.injective (he'.trans he)
        exact hw1 (hz' ▸ mem_ball_zero_iff.mp hz)
  have hJinj:InjOn J (ring l T):=by
    intro u hu v hv he
    by_cases hU:‖u‖<1 <;> by_cases hV:‖v‖<1
    · apply hLow.injOn ⟨hu.1,hU⟩ ⟨hv.1,hV⟩
      rw [hJlow ⟨hu.1,hU⟩,hJlow ⟨hv.1,hV⟩] at he
      exact Ω.symm.injective (E.injective he)
    · exfalso
      rw [hJlow ⟨hu.1,hU⟩,hJhigh ⟨hr.trans_le (le_of_not_gt hV),hv.2⟩] at he
      have he':Ω.symm (P u)=v:=E.injective he
      have hPu:=hΩBall.surjOn (hLow.mapsTo ⟨hu.1,hU⟩).1
      obtain ⟨z,hz,he''⟩:=hPu
      rw [←he'',Ω.symm_apply_apply] at he'
      exact hV (he' ▸ mem_ball_zero_iff.mp hz)
    · exfalso
      rw [hJhigh ⟨hr.trans_le (le_of_not_gt hU),hu.2⟩,hJlow ⟨hv.1,hV⟩] at he
      have he':Ω.symm (P v)=u:=(E.injective he).symm
      obtain ⟨z,hz,he''⟩:=hΩBall.surjOn (hLow.mapsTo ⟨hv.1,hV⟩).1
      rw [←he'',Ω.symm_apply_apply] at he'
      exact hU (he' ▸ mem_ball_zero_iff.mp hz)
    · exact E.injective (by rwa [←hJhigh ⟨hr.trans_le (le_of_not_gt hU),hu.2⟩,←hJhigh ⟨hr.trans_le (le_of_not_gt hV),hv.2⟩])
  have hJsurj:SurjOn J (ring l T) (D\C):=by
    intro w hw
    have hwD:w∈E '' ball (0:ℂ) T:=hDE ▸ hw.1
    obtain ⟨z,hz,rfl⟩:=hwD
    by_cases hn:‖z‖<1
    · have hz₀:Ω z∈D₀:=hΩBall.mapsTo (mem_ball_zero_iff.mpr hn)
      have hzK:Ω z∉K:=by intro he;apply hw.2;exact ⟨Ω z,he,by simp [Function.comp_def]⟩
      obtain ⟨u,hu,he⟩:=hLow.surjOn ⟨hz₀,hzK⟩
      refine ⟨u,⟨hu.1,hu.2.trans (hR.trans hRT)⟩,?_⟩
      rw [hJlow hu];change E (Ω.symm (P u))=E z;rw [he,Ω.symm_apply_apply]
    · exact ⟨z,⟨(hlr.trans hr).trans_le (le_of_not_gt hn),mem_ball_zero_iff.mp hz⟩,
        hJhigh ⟨hr.trans_le (le_of_not_gt hn),mem_ball_zero_iff.mp hz⟩⟩
  have hRel:∀w∈ring l T,Q (J w)=P w:=by
    intro w hw
    by_cases hn:‖w‖<1
    · rw [hJlow' ⟨hw.1,hn⟩];exact hLI.2 (hLow.mapsTo ⟨hw.1,hn⟩).1
    · have hwR:w∈ring r T:=⟨hr.trans_le (le_of_not_gt hn),hw.2⟩
      rw [hJhigh hwR];exact hQOuter w hwR
  have hHomeo:Nonempty ((ball (0:ℂ) T)≃ₜ D):=⟨(E.image (ball (0:ℂ) T)).trans (Homeomorph.setCongr hDE.symm)⟩
  exact ⟨D,C,Q,J,hDo,hDb,hHomeo,hCc,hCB.trans hBD,hQ,hQne,hQC,⟨H,hHC,hHB.trans hBD,hHd,hHQ,hJlow⟩,hJd,⟨hJmaps,hJinj,hJsurj⟩,hRel⟩

end GeneralMultibrot.ActualCompleteAnnularFilling
