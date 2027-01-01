/- Literal physical strict eligibility for a generic ModelChart,
including a genuine center chart. No normalization by G(0) enters
this proof: only the physical return, three traps and actual phase
avoidance are used. -/
module
public import GeneralMultibrot.ActualPrimitiveZeroModelRoomChart
public import GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph
public import GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
public import GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
public import GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
public import GeneralMultibrot.ActualPrimitiveCorridorFrameData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveWeakCorridorCompactGraph GeneralMultibrot.ActualPrimitiveWeakExactHybridEligibility
open GeneralMultibrot.ActualPrimitiveFrameUniversalTargetAnchor
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPrimitiveChartNorm GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveCenterRadius
namespace GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
set_option maxHeartbeats 3000000

def ModelRoomFits {d:ℕ}{F G:ℂ→ℂ}{K U:Set ℂ}
    (L:Frame d F)(X:ModelChart G K U)(Up:Set ℂ)(cap:ℝ):Prop:=
  closure Up⊆L.U∧closure X.Q⊆L.U∧fill L⊆X.Q∧
  (∀z∈closure X.W,dist (F z) (G z)<X.R/2)∧
  (∀z∈closure Up,‖F z‖<cap/2)

theorem actual_generic_model_room_original_fit_is_OO {d p:ℕ}(hd:2≤d){A:ℂ→ℂ}{c a:ℂ}
    (hA:A c≠0)(hc:‖c‖<4)(R:MarkedReturnData d p c)
    (hV:R.L.V⊆ball (0:ℂ) 8)
    (hPhase:∀i,0 < i → i<p→Disjoint ((criticalIter d c)^[i] ''R.L.U) R.L.V)
    (hLink:∀W,IsOpen W→littleFill R.L⊆W→Linked d p c W a)
    (L:Frame d (normalizedReturn d p A c))
    (hImage:L.U=(fun z:ℂ=>A c*z) ''R.L.U)
    (hFill:fill L=(fun z:ℂ=>A c*z) ''littleFill R.L)
    {G:ℂ→ℂ}{K U:Set ℂ}(X:ModelChart G K U)(Up:Set ℂ)(cap:ℝ)
    (hFit:ModelRoomFits L X Up cap):
    c∈X.openClass d p A cap Up a:=by
  obtain ⟨hUp,hQ,hKQ,hNear,hCap⟩:=hFit
  have hSrc:∀z∈L.U,z/A c∈R.L.U:=by
    intro z hz
    rw[hImage] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    rwa[show A c*w/A c=w by field_simp]
  have hFitQ:∀z∈closure X.Q,z/A c∈R.L.U:=fun z hz=>hSrc z (hQ hz)
  have hFitW:∀z∈closure X.W,z/A c∈R.L.U:=
    fun z hz=>hFitQ z (subset_closure (X.WQ hz))
  have hNear':X.nr d p A c<X.R:=
    ((actual_chart_norm_pointwise d p A G (closure X.W) X.Wcompact X.gcont c (half_pos X.Rpos).le).2
      (fun z hz=>(hNear z hz).le)).trans_lt (half_lt_self X.Rpos)
  change _∧_∧_∧_∧_∧_∧_
  refine ⟨hA,hc,hNear',hCap,?_,?_,?_⟩
  · intro z hz
    exact mem_ball_zero_iff.1 (hV ((subset_closure.trans R.L.closureIn) (hFitQ z hz)))
  · intro i hi hip z hz
    let w:=z/A c
    let y:=((criticalIter d c)^[i]) w
    have hw:w∈R.L.U:=hFitW z hz
    have hyV:((criticalIter d c)^[p]) w∈R.L.V:=R.L.maps hw
    have hy8:‖y‖<8:=by
      by_contra! hy
      have hEsc:=escape hd (r:=1) le_rfl (by linarith:‖c‖≤‖y‖)
        (by linarith:1+1≤‖y‖) (p-i)
      simp only[one_pow,one_mul] at hEsc
      have he:((criticalIter d c)^[p-i]) y=((criticalIter d c)^[p]) w:=by
        dsimp[y];rw[←iterate_add_apply,Nat.sub_add_cancel hip.le]
      rw[he] at hEsc
      exact not_lt_of_ge (hy.trans hEsc) (mem_ball_zero_iff.1 (hV hyV))
    refine ⟨hy8,?_⟩
    intro he
    have hU:y∈R.L.U:=by
      have hz:=hFitQ (A c*y) he
      rwa[show A c*y/A c=y by field_simp] at hz
    exact disjoint_left.1 (hPhase i hi hip) ⟨w,hw,rfl⟩ ((subset_closure.trans R.L.closureIn) hU)
  · apply hLink
    · exact X.Qopen.preimage (continuous_const.mul continuous_id)
    · intro z hz
      exact hKQ (hFill.symm ▸ mem_image_of_mem (fun w:ℂ=>A c*w) hz)

theorem actual_generic_model_room_frame_fit_strict_eligible {d n:ℕ}(hd:2≤d)(hp:3≤n+1)
    {Y:Set ℂ}(hYM:Y⊆multibrotSet d){b B C ρ:ℝ}
    {c a σ:ℂ}(hc:‖c‖<4)(hA:coeffScale d n σ c≠0)
    (R:MarkedReturnData d (n+1) c)
    (hV:R.L.V⊆ball (0:ℂ) 8)
    (hPhase:∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R.L.U) R.L.V)
    (hLink:∀W,IsOpen W→littleFill R.L⊆W→Linked d (n+1) c W a)
    (T:CorridorFrame d Y b B C ρ)
    (hP:T.P=normalizedReturn d (n+1) (coeffScale d n σ) c)
    (hImage:T.L.U=(fun z:ℂ=>coeffScale d n σ c*z) ''R.L.U)
    (hFill:fill T.L=(fun z:ℂ=>coeffScale d n σ c*z) ''littleFill R.L)
    {G:ℂ→ℂ}{Kmodel U:Set ℂ}(X:ModelChart G Kmodel U)(Up:Set ℂ)(cap:ℝ)
    (hFit:ModelRoomFits T.L X Up cap):
    c∈X.openClass d (n+1) (coeffScale d n σ) cap Up a∧
    (c,T.a)∈ActualEligibleGraph (d:=d) (n:=n) X σ cap Up a Y:=by
  let A:=coeffScale d n σ
  have hOO:c∈X.openClass d (n+1) A cap Up a:=
    by
      have helper (F:ℂ→ℂ)(L:Frame d F)(hF:F=normalizedReturn d (n+1) A c)
          (hI:L.U=(fun z:ℂ=>A c*z) ''R.L.U)
          (hK:fill L=(fun z:ℂ=>A c*z) ''littleFill R.L)
          (hFit':ModelRoomFits L X Up cap):
          c∈X.openClass d (n+1) A cap Up a:=by
        subst F
        exact actual_generic_model_room_original_fit_is_OO hd hA hc R hV hPhase hLink L hI hK X Up cap hFit'
      exact helper T.P T.L hP hImage hFill hFit
  obtain ⟨W⟩:=actual_model_chart_weak_of_closure hd hp X A (coeff_scale_continuous d n σ)
    cap Up (subset_closure hOO)
  let K:=fill T.L
  have hModel:T.a∈multibrotSet d:=hYM T.label
  have hEq:K=T.J.symm ''filledJuliaSet d T.a:=by
    rw[←T.img,image_image];simp[K]
  have hK:IsCompact K:=hEq.symm ▸ (isCompact_filledJuliaSet hd T.a).image T.J.symm.continuous
  have hKc:IsPreconnected K:=hEq.symm ▸
    ((connected_filledJulia_and_boundary hd hModel).1.isPreconnected).image _ T.J.symm.continuous.continuousOn
  have hKf:IsPreconnected Kᶜ:=by
    rw[hEq,←T.J.symm.image_compl]
    exact (filledJuliaSet_compl_connected hd T.a).isPreconnected.image _ T.J.symm.continuous.continuousOn
  have hZero:(0:ℂ)∈filledJuliaSet d T.a:=(mem_multibrotSet_iff_zero_mem_filled d T.a).1 hModel
  obtain ⟨v,hv,hvN⟩:=actual_model_uniform_filled_anchor hd hModel
  have hv0:v≠0:=norm_ne_zero_iff.1 (ne_of_gt ((by norm_num:0<(1/4:ℝ)).trans_le hvN))
  have hKn:K.Nontrivial:=hEq.symm ▸
    ⟨T.J.symm 0,mem_image_of_mem _ hZero,T.J.symm v,mem_image_of_mem _ hv,
      fun he=>hv0 (T.J.symm.injective he).symm⟩
  have hKQ:K⊆X.Q:=hFit.2.2.1
  obtain ⟨R',hRU,hRV,hM,hExact,hSep,hLinked,J,β,hQC,hJ0,hJImg,O,hO,hKO,hConj,hAE⟩:=
    actual_weak_exact_hybrid_eligibility hd (by omega:0<n+1) X A W hK hKc hKf hKn
      T.zero hKQ T.qc T.center T.img T.Oopen T.core
      (fun z hz=>by rw[←hP];exact T.conj z hz) T.ae
  exact ⟨hOO,T.label,subset_closure hOO,W,R',hRU,hRV,hM,hSep,hLinked,J,β,hQC,hJ0,hJImg,O,hO,hKO,hConj,hAE⟩
end GeneralMultibrot.ActualPrimitiveGenericModelRoomStrictEligible
