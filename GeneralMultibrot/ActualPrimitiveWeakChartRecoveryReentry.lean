/- Source-only literal Weak-closure to strict OO re-entry on a fixed
genuine model chart. The selected room law precedes the chart and
all exit sequences. No arbitrary polynomial cap root isolation. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
public import GeneralMultibrot.ActualPrimitiveChartRoomSequenceReentry
public import GeneralMultibrot.ActualPrimitiveWeakModelChart
public import GeneralMultibrot.ActualPrimitiveLinkedTargetClosure
public import GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedTargetClosure
open GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveChartNorm
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveChartCriticalScaleRecovery
open GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
open GeneralMultibrot.ActualPrimitiveChartRoomSequenceReentry
open GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
open GeneralMultibrot.CanonicalFullContinuum (bounded_simplyConnected_full)
namespace GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
set_option maxHeartbeats 5000000

def coeffScale (d n:ℕ)(σ:ℂ):ℂ→ℂ:=fun c=>(scalePolynomial d n σ).eval c

theorem coeff_scale_continuous (d n:ℕ)(σ:ℂ):Continuous (coeffScale d n σ):=
  (scalePolynomial d n σ).differentiable.continuous

/-- The literal locally-uniform limit remains locally uniform
on reindexing by a cofinal sequence, without selecting a new
model or adjusting the scale. -/
theorem actual_locally_uniform_reindex {F:ℕ→ℂ→ℂ}{G:ℂ→ℂ}{O:Set ℂ}
    (h:TendstoLocallyUniformlyOn F G atTop O){s:ℕ→ℕ}(hs:Tendsto s atTop atTop):
    TendstoLocallyUniformlyOn (fun j=>F (s j)) G atTop O:=by
  intro V hV z hz
  obtain ⟨W,hW,hOn⟩:=h V hV z hz
  exact ⟨W,hW,hs.eventually hOn⟩

/-- Exact center-link transfer from Weak broad target to its
actual selected, bounded full critical inverse component. -/
theorem actual_weak_source_full_and_link {d n:ℕ}(hd:2≤d)
    {G:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart G M U)
    (A:ℂ→ℂ){L:ℝ}{Uplus:Set ℂ}{a c:ℂ}
    (W:Weak d (n+1) A (X.nr d (n+1) A) X.R L Uplus X.Q X.H (closure X.W) a c):
    IsBounded W.source.V∧IsPreconnected W.source.Vᶜ∧
      Linked d (n+1) c W.source.E a:=by
  have hQb:IsBounded X.Q:=X.Qcompact.isBounded.subset subset_closure
  have hDomain:IsJordanDomain X.Q:=⟨X.Qopen,
    X.QJordan.isConnected_of_isOpen_of_isBounded X.Qopen hQb,hQb,X.QJordan⟩
  have hQf:IsPreconnected X.Qᶜ:=bounded_simplyConnected_full X.Qopen hDomain.isSimplyConnected hQb
  let E:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ (A c) W.scale
  have he:W.source.Vᶜ=E.symm '' X.Qᶜ:=by
    ext z
    constructor
    · intro hz
      exact ⟨E z,by intro h;exact hz (W.targetEq.symm ▸ h),E.symm_apply_apply z⟩
    · rintro ⟨v,hv,rfl⟩
      intro h
      rw [W.targetEq] at h
      have h':E (E.symm v)∈X.Q:=h
      rw[E.apply_symm_apply] at h'
      exact hv h'
  have hVf:IsPreconnected W.source.Vᶜ:=he.symm ▸
    hQf.image _ E.symm.continuous.continuousOn
  have hVb:IsBounded W.source.V:=isBounded_ball.subset W.room
  let J:ℂ≃ₜ↥W.source.V:=W.targetEq.symm ▸ scaleChart W.scale X.Qchart
  exact ⟨hVb,hVf,actual_admissible_target_link_to_source hd W.source W.component
    hVb hVf J W.endpoint W.link⟩

/-- Weak closure gives the actual linked source sequence; the
uniform fixed-model recovery law and actual compact chart fit
then restore strict OO along a cofinal tail of THAT sequence.
The local model G is normalized by its own actual critical
value β, which is nonzero. No independently chosen center. -/
theorem actual_weak_chart_limit_reenters
    {d:ℕ}(hd:2≤d){K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hK0:(0:ℂ)∈K)
    {δ b B ρ r C:ℝ}(hLaw:UniformRoomLaw d K δ b B ρ r C)
    {G:ℂ→ℂ}(hβ:G 0≠0)
    {U:Set ℂ}(X:ModelChart G ((fun z:ℂ=>G 0*z) ''K) U)
    {Uplus:Set ℂ}(hUplus:IsOpen Uplus)(hUplusc:IsCompact (closure Uplus))
    (hWUp:closure X.W⊆Uplus)(hG:DifferentiableOn ℂ G Uplus)
    (hUfit:MapsTo (fun z:ℂ=>z/G 0) (closure Uplus) (thickening (δ*Metric.diam K) K))
    (hQfit:MapsTo (fun z:ℂ=>z/G 0) (closure X.Q) (thickening (δ*Metric.diam K) K))
    (hTfit:MapsTo (fun z:ℂ=>z/G 0) (closure X.W) (thickening (δ*Metric.diam K) K))
    {L:ℝ}(hCap:‖G 0‖*(C*Metric.diam K)<L/2)
    {aModel:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d aModel)
    (hConj:∀z∈K,J (G (G 0*z)/(G 0))=criticalIter d aModel (J z))
    {n:ℕ→ℕ}(hp:∀j,3≤n j+1){c σ a:ℕ→ℂ}
    (hc:∀j,c j∈closure (X.openClass d (n j+1) (coeffScale d (n j) (σ j)) L Uplus (a j)))
    (hConv:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G atTop Uplus):
    ∃j,c j∈X.openClass d (n j+1) (coeffScale d (n j) (σ j)) L Uplus (a j):=by
  let A j:=coeffScale d (n j) (σ j)
  let Z j:=criticalOrbit d (c j) (n j+1)
  let β j:=actualReturn d (n j) (σ j) (c j) 0
  have hWeak:∀j,Nonempty (Weak d (n j+1) (A j) (X.nr d (n j+1) (A j)) X.R L
      Uplus X.Q X.H (closure X.W) (a j) (c j)):=fun j=>
    actual_model_chart_weak_of_closure hd (hp j) X (A j) (coeff_scale_continuous _ _ _) L Uplus (hc j)
  let W j:=Classical.choice (hWeak j)
  let D j:AdmissibleSource d (n j+1) (c j):=(W j).source
  have hD:∀j,IsBounded (D j).V∧IsPreconnected (D j).Vᶜ∧
      Linked d (n j+1) (c j) (D j).E (a j):=fun j=>actual_weak_source_full_and_link hd X (A j) (W j)
  have hA:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0:=fun j=>(W j).scale
  have hHUp:X.H⊆Uplus:=subset_closure.trans (X.HW.trans (subset_closure.trans hWUp))
  have h0Up:(0:ℂ)∈Uplus:=hHUp X.zero
  have hβLim:Tendsto β atTop (𝓝 (G 0)):=hConv.tendsto_at h0Up
  have hβEq(j:ℕ):β j=A j (c j)*Z j:=by
    change actualReturn d (n j) (σ j) (c j) 0=_
    rw[actual_return_at_zero,normalizedCriticalPolynomial_eval]
    rfl
  have hPre:IsOpen ((fun z:ℂ=>G 0*z)⁻¹'X.H):=
    X.Hopen.preimage (continuous_const.mul continuous_id)
  have hKPre:K⊆(fun z:ℂ=>G 0*z)⁻¹'X.H:=fun z hz=>X.core (mem_image_of_mem _ hz)
  obtain ⟨O,hOo,hKO,hOpre,hOc⟩:=exists_open_between_and_isCompact_closure hK hPre hKPre
  let N:=connectedComponentIn O 0
  have hNo:IsOpen N:=hOo.connectedComponentIn
  have hKN:K⊆N:=hKc.subset_connectedComponentIn hK0 hKO
  have hNc:IsCompact (closure N):=hOc.of_isClosed_subset isClosed_closure
    (closure_mono (connectedComponentIn_subset _ _))
  have hNpre:closure N⊆(fun z:ℂ=>G 0*z)⁻¹'X.H:=
    (closure_mono (connectedComponentIn_subset _ _)).trans hOpre
  have hMap:MapsTo (fun z:ℂ=>G 0*z) N Uplus:=fun z hz=>hHUp (hNpre (subset_closure hz))
  have hRoom:∀ᶠ j in atTop,∀w∈X.H,w/(scalePolynomial d (n j) (σ j)).eval (c j)∈(D j).E:=
    Eventually.of_forall fun j w hw=>(W j).inner w hw
  have hScale:=actual_chart_compact_source_room hA D X.Hopen X.zero hβ
    (hConv.mono hHUp) hRoom hNc hNpre
  obtain ⟨hZ,hCZ⟩:=actual_chart_limit_to_critical_value_limit hA hUplus h0Up
    hG.continuousOn hConv hβ hMap
  obtain ⟨j₀,hj₀⟩:=eventually_atTop.1 (hZ.and hScale)
  let s:ℕ→ℕ:=fun j=>j+j₀
  have hsat:Tendsto s atTop atTop:=tendsto_atTop.2 fun k=>
    (eventually_ge_atTop k).mono fun j hj=>by dsimp[s];omega
  have hZs:∀j,Z (s j)≠0:=fun j=>(hj₀ _ (by dsimp[s];omega)).1
  have hScaleS:∀j z,z∈N→Z (s j)*z∈(D (s j)).E:=
    fun j z hz=>(hj₀ _ (by dsimp[s];omega)).2 z (subset_closure hz)
  let g:ℂ→ℂ:=fun z=>G (G 0*z)/(G 0)
  have hg:ContinuousOn g N:=(hG.continuousOn.comp (continuous_const.mul continuous_id).continuousOn hMap).div_const _
  obtain ⟨hSamples,_⟩:=hLaw
    (p:=fun j=>n (s j)+1) (fun j=>by have:=hp (s j);omega)
    (c:=c∘s) (Z:=Z∘s) (a₀:=a∘s) (fun j=>D (s j))
    (fun j=>(W (s j)).component) (fun j=>(hD (s j)).1) (fun j=>(hD (s j)).2.1)
    (fun _=>rfl) hZs hNo isPreconnected_connectedComponentIn hKN hScaleS
    hg (actual_locally_uniform_reindex hCZ hsat) hJ0 hJ hConj (fun j=>(hD (s j)).2.2)
  have hβs:Tendsto (fun j=>(scalePolynomial d (n (s j)) (σ (s j))).eval (c (s j))*Z (s j))
      atTop (𝓝 (G 0)):=((hβLim.comp hsat).congr fun j=>hβEq (s j))
  have hNorm:∀ᶠ j in atTop,X.nr d (n j+1) (A j) (c j)<X.R:=by
    have hW:=((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact X.Wcompact).1
      (hConv.mono hWUp))
    rw[Metric.tendstoUniformlyOn_iff] at hW
    filter_upwards[hW _ (half_pos X.Rpos)] with j hj
    have hN:chartNorm d (n j+1) (A j) G (closure X.W) X.Wcompact X.gcont (c j)≤X.R/2:=
      (actual_chart_norm_pointwise d (n j+1) (A j) G (closure X.W) X.Wcompact X.gcont
        (c j) (half_pos X.Rpos).le).2 fun z hz=>by rw[dist_comm];exact (hj z hz).le
    exact hN.trans_lt (half_lt_self X.Rpos)
  have hQb:IsBounded X.Q:=X.Qcompact.isBounded.subset subset_closure
  have hDomain:IsJordanDomain X.Q:=⟨X.Qopen,
    X.QJordan.isConnected_of_isOpen_of_isBounded X.Qopen hQb,hQb,X.QJordan⟩
  have hPath:IsPathConnected X.Q:=X.Qopen.isConnected_iff_isPathConnected.1 hDomain.isConnected
  have hHQ:X.H⊆X.Q:=subset_closure.trans (X.HW.trans (subset_closure.trans X.WQ))
  have hEntry:=actual_strict_chart_reentry_eventually hd
    (n:=n∘s) (c:=c∘s) (σ:=σ∘s) (a:=a∘s) (Z:=Z∘s)
    (nr:=fun j=>X.nr d (n (s j)+1) (A (s j)) (c (s j))) (R:=X.R)
    hβ (fun j=>hA (s j)) hZs (fun _=>rfl) hβs (D:=fun j=>D (s j))
    hSamples hUplusc X.Qcompact X.Wcompact hUfit hQfit hTfit X.Qopen hPath
    (hHQ X.zero) (hHQ X.endMark) hCap
    (Eventually.of_forall fun j=>(W (s j)).param)
    (hsat.eventually hNorm)
  obtain ⟨j,hj⟩:=hEntry.exists
  exact ⟨s j,hj⟩

end GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
