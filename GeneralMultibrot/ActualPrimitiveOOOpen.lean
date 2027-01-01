/- Openness of the literal strict OO class, including the
same-center marked path condition. Every strict uniform field is
preserved on its actual fixed compact chart by a product-tube
argument. No topology of Multibrot parameter fibers is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakModelChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveLinkedOpenContinuation
open GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakModelChart
open GeneralMultibrot.ActualPrimitiveChartNorm
namespace GeneralMultibrot.ActualPrimitiveOOOpen
set_option autoImplicit false
set_option maxHeartbeats 3500000

theorem actual_scaled_target_link_locally_open {d p:ℕ}{c a:ℂ}
    (A:ℂ→ℂ)(hA:Continuous A)(Q:Set ℂ)(hQ:IsOpen Q)
    (hLink:Linked d p c (target A Q c) a):
    ∀ᶠ x in 𝓝 c,Linked d p x (target A Q x) a:=by
  obtain ⟨γ,hγQ,hγ⟩:=hLink
  obtain ⟨r,hr,hMark⟩:=moved_marked_near hγ.target_mem
  let G:C(ℂ×unitInterval,ℂ):=moved d p c γ
  have hG:Continuous (fun q:ℂ×unitInterval=>A q.1*G q):=
    (hA.comp continuous_fst).mul G.continuous
  have hNear:∀ᶠ x in 𝓝 c,∀u∈(univ:Set unitInterval),A x*G (x,u)∈Q:=
    isCompact_univ.eventually_forall_of_forall_eventually fun u _=>
      hG.continuousAt.eventually_mem (hQ.mem_nhds (by
        have hz:=hγQ (mem_range_self u)
        simpa[G,moved,target] using hz))
  filter_upwards[ball_mem_nhds c hr,hNear] with x hx hQx
  let γx:C(unitInterval,ℂ):=G.curry x
  have hγx:range γx⊆target A Q x:=by
    rintro _ ⟨u,rfl⟩
    exact hQx u (mem_univ u)
  exact ⟨γx,hγx,hγ.trans (moved_joined_on_ball hr hMark hx)⟩

theorem actual_scaled_iter_joint_continuousAt {d i:ℕ}{A:ℂ→ℂ}{c:ℂ}
    (hA:Continuous A)(hAc:A c≠0)(w:ℂ):
    ContinuousAt (fun q:ℂ × ℂ=>((criticalIter d q.1)^[i]) (q.2/A q.1)) (c,w):=
  (continuous_orbitPoint_joint d i).continuousAt.comp
    (continuousAt_fst.prodMk
      (continuousAt_snd.div (hA.comp continuous_fst).continuousAt (show (A ∘ Prod.fst) (c,w) ≠ 0 from hAc)))

theorem actual_OO_isOpen {d p:ℕ}
    (A:ℂ→ℂ)(hA:Continuous A)(nr:ℂ→ℝ)
    (hNrCont:∀c:ℂ,A c≠0→ContinuousAt nr c)
    (R L:ℝ)(Uplus Q T:Set ℂ)
    (hUp:IsCompact (closure Uplus))(hQc:IsCompact (closure Q))(hTc:IsCompact T)
    (hQ:IsOpen Q)(a:ℂ):
    IsOpen (OO d p A nr R L Uplus Q T a):=by
  rw[isOpen_iff_mem_nhds]
  rintro c ⟨hAc,hc,hNr,hRet,hQb,hPhase,hLink⟩
  have h1:∀ᶠ x in 𝓝 c,A x≠0:=hA.continuousAt.eventually_ne hAc
  have h2:∀ᶠ x in 𝓝 c,‖x‖<4:=continuous_norm.continuousAt.eventually_lt_const hc
  have h3:∀ᶠ x in 𝓝 c,nr x<R:=(hNrCont c hAc).eventually_lt_const hNr
  have h4:∀ᶠ x in 𝓝 c,∀z∈closure Uplus,‖normalizedReturn d p A x z‖<L/2:=by
    apply hUp.eventually_forall_of_forall_eventually
    intro z hz
    exact ((hA.comp continuous_fst).continuousAt.mul
      (actual_scaled_iter_joint_continuousAt (d:=d) (i:=p) hA hAc z)).norm.eventually_lt_const (hRet z hz)
  have h5:∀ᶠ x in 𝓝 c,∀z∈closure Q,‖z/A x‖<8:=by
    apply hQc.eventually_forall_of_forall_eventually
    intro z hz
    exact (continuousAt_snd.div (hA.comp continuous_fst).continuousAt (show (A ∘ Prod.fst) (c,z) ≠ 0 from hAc)).norm.eventually_lt_const (hQb z hz)
  have h6:∀ᶠ x in 𝓝 c,∀i∈Finset.Ico 1 p,∀z∈T,
      ‖((criticalIter d x)^[i]) (z/A x)‖<8∧
      A x*((criticalIter d x)^[i]) (z/A x)∉closure Q:=by
    rw[eventually_all_finset]
    intro i hi
    rw[Finset.mem_Ico] at hi
    apply hTc.eventually_forall_of_forall_eventually
    intro z hz
    have hPhasez:=hPhase i (by omega) hi.2 z hz
    have hCont:=actual_scaled_iter_joint_continuousAt (d:=d) (i:=i) hA hAc z
    exact (hCont.norm.eventually_lt_const hPhasez.1).and
      (((hA.comp continuous_fst).continuousAt.mul hCont).eventually_mem
        (isClosed_closure.isOpen_compl.mem_nhds hPhasez.2))
  have h7:=actual_scaled_target_link_locally_open A hA Q hQ hLink
  filter_upwards[h1,h2,h3,h4,h5,h6,h7] with x hxA hxc hxn hxRet hxQ hxPhase hxLink
  exact ⟨hxA,hxc,hxn,hxRet,hxQ,fun i hi hip z hz=>hxPhase i (Finset.mem_Ico.2 ⟨by omega,hip⟩) z hz,hxLink⟩

/-- Exact actual openClass of the fixed model chart is open. -/
theorem actual_model_openClass_isOpen {g:ℂ→ℂ}{K U:Set ℂ}
    (X:ModelChart g K U)(d p:ℕ)(A:ℂ→ℂ)(hA:Continuous A)(L:ℝ)
    (Uplus:Set ℂ)(hUp:IsCompact (closure Uplus))(a:ℂ):
    IsOpen (X.openClass d p A L Uplus a):=
  actual_OO_isOpen A hA (X.nr d p A)
    (fun c hc=>actual_chart_norm_continuousAt d p A hA g (closure X.W) X.Wcompact X.gcont hc)
    X.R L Uplus X.Q (closure X.W) hUp X.Qcompact X.Wcompact X.Qopen a

end GeneralMultibrot.ActualPrimitiveOOOpen
