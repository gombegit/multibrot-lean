/- SOURCE ONLY. Whole selected lower component transport through a
genuine inverse petal collar, not just a loop/deck endpoint. The same
based inverse maps the whole lifted target one-hole ring into the
source one-hole ring; its physical landing at the true child cap then
forces its actual source strip height to tend to zero. -/
module
public import GeneralMultibrot.ActualB13PhaseRingOnCollar
public import GeneralMultibrot.ActualB13BasedPetalInverseInjectivity
public import GeneralMultibrot.ActualPetalInverseLowPaths
public import GeneralMultibrot.ActualFullReservoirPetalMark
public import GeneralMultibrot.ActualFilledReturnCommutation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualFilledReturnCommutation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5500000
local notation "𝔻" => ball (0:ℂ) 1

/-- General physical one-hole collar version. All normalization
identities are pinned at the original common basepoint. No
surjectivity or injectivity of the global inverse G is used. -/
theorem actual_B13_based_cross_low_from_actual_collar
    {Y₀ Q₀ K₀ Y₁ Q₁ K₁ U V C₀ C₁:Set ℂ}
    {p₀ P₀ p₁ P₁:ℂ→ℂ}{h₀ h₁:ℝ}
    (M₀:BasedPetalMark Y₀ Q₀ K₀ p₀ P₀ h₀)(M₁:BasedPetalMark Y₁ Q₁ K₁ p₁ P₁ h₁)
    (hp₀:Univ Y₀ p₀)(hp₁:Univ Y₁ p₁)(hY₀:Y₀⊆𝔻)(hY₁:Y₁⊆𝔻)
    {F b₀ b₁ g₀ G:ℂ→ℂ}{a₀:ℂ}
    (hU:U=connectedComponentIn (F⁻¹'V) a₀)
    (hC₀U:C₀⊆U)(hC₀F:MapsTo F C₀ C₁)
    (hg₀c:ContinuousOn g₀ U)(hg₀m:MapsTo g₀ U 𝔻)(hg₀i:InjOn g₀ U)
    (hg₀phys:∀x∈U,b₀ (g₀ x)=x)
    (hW: g₀ '' U=M₀.W)(hK:g₀ '' C₀=K₀)
    (hb₀:DifferentiableOn ℂ b₀ 𝔻)(hb₀reg:∀z∈𝔻,deriv b₀ z≠0)
    (hb₁c:ContinuousOn b₁ 𝔻)
    (hb₁m:MapsTo b₁ (M₁.W\K₁) (V\C₁))
    (hAnchor:b₀ (p₀ 0)=a₀)(hgAnchor:g₀ a₀=p₀ 0)
    (hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)(hG0:G 0=0)
    (hBack:∀z∈𝔻,F (b₀ (p₀ (G z)))=b₁ (p₁ z))
    (E:AF Y₁ (𝓝ˢ K₁) P₁ h₁)(hK₁W:K₁⊆M₁.W)(hY₁K:Disjoint Y₁ K₁)
    (L₀:ActualLiftedEnd p₀ P₀ h₀)(L₁:ActualLiftedEnd p₁ P₁ h₁)
    {k₀ k₁:ℤ}
    (hLine₀:∀z∈S h₀,L₀.T' z=M₀.L.T' (z+k₀))
    (hLine₁:∀z∈S h₁,L₁.T' z=M₁.L.T' (z+k₁))
    {γ:ℝ→ℂ}(hγ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈S h₁)
    (hγLow:∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(γ t).im<ε)
    {x:ℂ}(hx:x∈C₀)
    (hLanding:Tendsto (fun t=>b₀ (p₀ (G (L₁.T' (γ t))))) (𝓝[>] (0:ℝ)) (𝓝 x)):
    ∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(L₀.T (G (L₁.T' (γ t)))).im<ε:=by
  classical
  let l₁:=M₁.L.T'∘M₁.R.T
  let η:=G∘l₁
  let u:=b₀∘p₀∘η
  obtain ⟨hl₁d,hl₁m,_,hl₁p,hl₁0,_⟩:=actual_based_petal_ring_lift_injective M₁
  have hηd:DifferentiableOn ℂ η (S M₁.A.h):=hGd.comp hl₁d hl₁m
  have hηm:MapsTo η (S M₁.A.h) 𝔻:=hGm.comp hl₁m
  have hη0:η M₁.a=0:=by exact (congrArg G hl₁0).trans hG0
  have hPc:ContinuousOn (p₀∘η) (S M₁.A.h):=hp₀.diff.continuousOn.comp hηd.continuousOn hηm
  have hPm:MapsTo (p₀∘η) (S M₁.A.h) 𝔻:=fun z hz=>hY₀ (hp₀.maps (hηm hz))
  have huc:ContinuousOn u (S M₁.A.h):=hb₀.continuousOn.comp hPc hPm
  have hu0:u M₁.a=a₀:=by change b₀ (p₀ (η M₁.a))=a₀;rw[hη0,hAnchor]
  have huV:∀z∈S M₁.A.h,F (u z)∈V\C₁:=by
    intro z hz
    change F (b₀ (p₀ (G (l₁ z))))∈V\C₁
    rw[hBack _ (hl₁m hz),hl₁p _ hz]
    exact hb₁m (M₁.A.chart.af.maps hz)
  have huU:MapsTo u (S M₁.A.h) U:=by
    have hConn:IsPreconnected (u '' S M₁.A.h):=(convex_S _).isPreconnected.image _ huc
    have hBase:a₀∈u '' S M₁.A.h:=⟨M₁.a,M₁.ma,hu0⟩
    have hSub:u '' S M₁.A.h⊆F⁻¹'V:=by rintro _ ⟨z,hz,rfl⟩;exact (huV _ hz).1
    rw[hU]
    intro z hz
    exact hConn.subset_connectedComponentIn hBase hSub (mem_image_of_mem u hz)
  have huFree:∀z∈S M₁.A.h,u z∉C₀:=fun z hz h=>(huV _ hz).2 (hC₀F h)
  have hNorm:EqOn (p₀∘η) (g₀∘u) (S M₁.A.h):=by
    refine actual_filled_lift_eq (Q:=b₀) (convex_S _).isPreconnected isOpen_ball hb₀ hb₀reg
      hPc (hg₀c.comp huc huU) hPm ?_ M₁.ma ?_
    · intro z hz
      change u z=b₀ (g₀ (u z))
      exact (hg₀phys _ (huU hz)).symm
    · change p₀ (η M₁.a)=g₀ (u M₁.a)
      rw[hη0,hu0,hgAnchor]
  have hFree:MapsTo (p₀∘η) (S M₁.A.h) (M₀.W\K₀):=by
    intro z hz
    rw[hNorm hz]
    refine ⟨hW ▸ mem_image_of_mem _ (huU hz),?_⟩
    intro h
    obtain ⟨w,hw,he⟩:=hK.symm ▸ h
    exact huFree _ hz (hg₀i (hC₀U hw) (huU hz) he ▸ hw)
  obtain ⟨w,hwd,hwm,hwP,hw0⟩:=M₀.A.chart.af.lift (S M₁.A.h) (isOpen_S _)
    (convex_S _) (p₀∘η) (hp₀.diff.comp hηd hηm) hFree M₁.a M₁.ma M₀.a M₀.ma
    (by change M₀.A.P M₀.a=p₀ (η M₁.a);rw[hη0,M₀.pa])
  let l₀:=M₀.L.T'∘M₀.R.T
  obtain ⟨hl₀d,hl₀m,_,hl₀p,hl₀0,_⟩:=actual_based_petal_ring_lift_injective M₀
  have hEta:EqOn η (l₀∘w) (S M₁.A.h):=by
    refine local_lift_eq (q:=p₀) (convex_S _).isPreconnected hηd.continuousOn
      (hl₀d.continuousOn.comp hwd.continuousOn hwm)
      (fun z hz=>hp₀.inj_near (mem_ball_zero_iff.1 (hηm hz))) ?_ M₁.ma ?_
    · intro z hz
      change p₀ (η z)=p₀ (l₀ (w z))
      exact (hwP _ hz).symm.trans (hl₀p _ (hwm hz)).symm
    · change η M₁.a=l₀ (w M₁.a)
      rw[hη0,hw0];exact hl₀0.symm
  let γ₁:=fun t:ℝ=>γ t+k₁
  have hγ₁:∀ᶠ t in 𝓝[>] (0:ℝ),γ₁ t∈S h₁:=hγ.mono fun t ht=>add_mem ht k₁
  have hγ₁Low:∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(γ₁ t).im<ε:=by
    intro ε hε
    simpa[γ₁,add_im] using hγLow ε hε
  obtain ⟨δ,hδ,O,hO,hCoverLow⟩:=actual_target_mark_low_lifts E M₁.A M₁.R.m
    (fun z hz=>by simpa only[id_eq] using M₁.R.c z hz) M₁.R.per (actual_end_transport_uniform_low M₁.R)
  have hTarget:∀O∈𝓝ˢ K₁,∀ᶠ t in 𝓝[>] (0:ℝ),P₁ (γ₁ t)∈O:=by
    intro O hO
    obtain ⟨ε,hε,hR⟩:=E.low O hO
    filter_upwards[hγ₁,hγ₁Low ε hε] with t ht ht'
    exact hR _ ht ht'
  have hCover:∀ᶠ t in 𝓝[>] (0:ℝ),∃z∈S M₁.A.h,M₁.R.T z=γ₁ t:=by
    filter_upwards[hγ₁,hγ₁Low δ hδ,hTarget O hO,
      hTarget M₁.W (M₁.openW.mem_nhdsSet.2 hK₁W)] with t ht ht' hOt hWt
    exact hCoverLow _ ht ht' hOt ⟨hWt,fun hk=>disjoint_left.1 hY₁K (E.maps ht) hk⟩
  let v:ℝ→ℂ:=fun t=>if h:∃z∈S M₁.A.h,M₁.R.T z=γ₁ t then Classical.choose h else 0
  have hv:∀ᶠ t in 𝓝[>] (0:ℝ),v t∈S M₁.A.h∧M₁.R.T (v t)=γ₁ t:=by
    filter_upwards[hCover] with t ht
    simpa[v,dif_pos ht] using Classical.choose_spec ht
  have hLiftOld:∀ᶠ t in 𝓝[>] (0:ℝ),η (v t)=G (L₁.T' (γ t)):=by
    filter_upwards[hv,hγ] with t ht hγt
    change G (M₁.L.T' (M₁.R.T (v t)))=G (L₁.T' (γ t))
    rw[ht.2,hLine₁ _ hγt]
  have hLanding':Tendsto (u∘v) (𝓝[>] (0:ℝ)) (𝓝 x):=by
    apply hLanding.congr'
    filter_upwards[hLiftOld] with t ht
    change b₀ (p₀ (G (L₁.T' (γ t))))=b₀ (p₀ (η (v t)))
    rw[ht]
  have hNormLanding:Tendsto (fun t=>M₀.A.P (w (v t))) (𝓝[>] (0:ℝ)) (𝓝 (g₀ x)):=by
    have H:=(hg₀c.continuousWithinAt (hC₀U hx)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hLanding',hv.mono fun _ ht=>huU ht.1⟩)
    apply H.congr'
    filter_upwards[hv] with t ht
    change g₀ (u (v t))=M₀.A.P (w (v t))
    rw[hwP _ ht.1]
    exact (hNorm ht.1).symm
  have hxK:g₀ x∈K₀:=hK ▸ mem_image_of_mem _ hx
  have hRingLow:=actual_ring_lift_low_of_project_to_hole M₀.A
    (hv.mono fun _ ht=>hwm ht.1)
    (fun O hO=>hNormLanding.eventually (mem_nhdsSet_iff_forall.1 hO _ hxK))
  intro ε hε
  obtain ⟨δ,hδ,hLow⟩:=actual_end_transport_uniform_low M₀.R ε hε
  filter_upwards[hv,hLiftOld,hRingLow δ hδ] with t ht hOld hLt
  have hEq:=hEta ht.1
  have hV:=M₀.R.m (hwm ht.1)
  have hAlt:M₀.L.T' (M₀.R.T (w (v t)))=G (L₁.T' (γ t)):=hEq.symm.trans hOld
  have hActual:L₀.T (G (L₁.T' (γ t)))=M₀.R.T (w (v t))-k₀:=by
    let z:=M₀.R.T (w (v t))-(k₀:ℂ)
    have hz:z∈S h₀:=by simpa[z,sub_eq_add_neg] using add_mem hV (-k₀)
    have hEqZ:L₀.T' z=G (L₁.T' (γ t)):=by
      rw[hLine₀ _ hz]
      simpa[z] using hAlt
    rw[←hEqZ,L₀.right _ hz]
  rw[hActual]
  simpa using hLow _ (hwm ht.1) hLt

end GeneralMultibrot.ActualNormalizedFilledEnd
