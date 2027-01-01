/-
Global linked primitive graph closure connector, independent of a
pre-existing weak chart. The normalized filled-set limit has upper
semicontinuity on every open neighborhood. A smaller fixed target
disk is chosen INSIDE the limiting physical primitive return target.
Its marked path class is transferred from nearby genuine returns,
and then restricted to EVERY open neighborhood of the limiting
little fill.

Jaswal, The size of primitive copies of the Multibrot sets and local
connectivity , DOI 10.5281/zenodo.25428419, Lemma 4.2.
-/
module
public import GeneralMultibrot.ActualPrimitiveGlobalFrameReturn
public import GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedAdmissibleContinuation
open GeneralMultibrot.ActualPrimitiveLinkedTargetClosure
open GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
namespace GeneralMultibrot.ActualPrimitiveGlobalFrameLinkedLimit
set_option autoImplicit false
set_option maxHeartbeats 2800000

theorem actual_global_frame_linked_every_neighborhood_of_limit
    {ι:Type*}{l:Filter ι}[NeBot l]{d p:ℕ}(hd:2≤d)(hp:0<p)
    {a c₀:ℂ}{c:ι→ℂ}(hc:Tendsto c l (𝓝 c₀))
    (A:ℂ→ℂ)(hA:Continuous A)(hA₀:A c₀≠0)
    (R:∀j,MarkedReturnData d p (c j))(R₀:MarkedReturnData d p c₀)
    (hLink:∀j V,IsOpen V→littleFill (R j).L⊆V→Linked d p (c j) V a)
    (hPhase₀:∀i,0 < i → i<p→Disjoint ((criticalIter d c₀)^[i] ''R₀.L.U) R₀.L.V)
    (hUpper:∀Q:Set ℂ,IsOpen Q→(fun z:ℂ=>A c₀*z) ''littleFill R₀.L⊆Q→
      ∀ᶠ j in l,(fun z:ℂ=>A (c j)*z) ''littleFill (R j).L⊆Q)
    {Q:Set ℂ}(hQ:IsOpen Q)(J:ℂ≃ₜ↥Q)
    (hKQ:(fun z:ℂ=>A c₀*z) ''littleFill R₀.L⊆Q)
    (hQroom:closure Q⊆(fun z:ℂ=>A c₀*z) ''R₀.L.V):
    ∀V:Set ℂ,IsOpen V→littleFill R₀.L⊆V→Linked d p c₀ V a:=by
  let D:AdmissibleSource d p c₀:=⟨R₀.L.U,R₀.L.V,R₀.L.Uopen,R₀.L.Vopen,
    subset_closure.trans R₀.L.closureIn,littleFill_subset_U R₀.L R₀.zero,hPhase₀,R₀.L.maps⟩
  have hEnd:criticalOrbit d c₀ p∈littleFill R₀.L:=
    littleFill_return_invariant R₀.L R₀.zero
  have hCfg:=actual_admissible_config_of_end D (littleFill_subset_U R₀.L hEnd)
  have hAvoid(i:Fin p)(hi:0 < i.val):A c₀*criticalOrbit d c₀ i.val∉closure Q:=by
    intro hz
    obtain ⟨z,hzV,he⟩:=hQroom hz
    have he':z=criticalOrbit d c₀ i.val:=mul_left_cancel₀ hA₀ he
    exact actual_admissible_target_avoids_marks D i hi (he' ▸ hzV)
  have hEv:∀ᶠ j in l,∀i:Fin p,0 < i.val → criticalOrbit d (c j) i.val∉target A Q (c j):=by
    rw[Filter.eventually_all]
    intro i
    by_cases hi:0 < i.val
    · have hF:Continuous (fun x:ℂ=>A x*criticalOrbit d x i.val):=
        hA.mul (continuous_criticalOrbit d i.val)
      have he:∀ᶠ j in l,A (c j)*criticalOrbit d (c j) i.val∈(closure Q)ᶜ:=
        (hF.continuousAt.tendsto.comp hc).eventually
          (isClosed_closure.isOpen_compl.mem_nhds (hAvoid i hi))
      exact he.mono (fun j hj _ hbad=>hj (subset_closure hbad))
    · exact Eventually.of_forall (fun j h=>False.elim (hi h))
  have hNear:∀ᶠ j in l,Linked d p (c j) (target A Q (c j)) a∧
      ∀i:Fin p,0 < i.val → criticalOrbit d (c j) i.val∉target A Q (c j):=by
    filter_upwards[hUpper Q hQ hKQ,hEv] with j hj hj'
    have hOp:IsOpen (target A Q (c j)):=hQ.preimage (continuous_const.mul continuous_id)
    exact ⟨hLink j _ hOp (fun z hz=>hj (mem_image_of_mem _ hz)),hj'⟩
  have hFr:∃ᶠ x in 𝓝 c₀,Linked d p x (target A Q x) a∧
      ∀i:Fin p,0 < i.val → criticalOrbit d x i.val∉target A Q x:=by
    by_contra hNo
    have hNo':∀ᶠ x in 𝓝 c₀,¬(Linked d p x (target A Q x) a∧
      ∀i:Fin p,0 < i.val → criticalOrbit d x i.val∉target A Q x):=not_frequently.1 hNo
    obtain ⟨j,hj,hBad⟩:=(hNear.and (hc.eventually hNo')).exists
    exact hBad hj
  have hLinkQ:=actual_scaled_target_link_of_frequently A hA hA₀ Q hQ J hCfg
    (hKQ (mem_image_of_mem _ R₀.zero)) (hKQ (mem_image_of_mem _ hEnd))
    (fun i hi hz=>hAvoid i hi (subset_closure hz)) hFr
  obtain ⟨_,hConn,_,_⟩:=actual_little_fill_geometry hd hp R₀.L R₀.component
    R₀.bounded R₀.full R₀.skip R₀.zero
  let E:=scaleChart hA₀ J
  intro V hV hKV
  let B:=V∩target A Q c₀
  have hB:IsOpen B:=hV.inter (hQ.preimage (continuous_const.mul continuous_id))
  have hKB:littleFill R₀.L⊆B:=fun z hz=>⟨hKV hz,hKQ (mem_image_of_mem _ hz)⟩
  have hComp:littleFill R₀.L⊆connectedComponentIn B 0:=
    hConn.subset_connectedComponentIn R₀.zero hKB
  have hPath:IsPathConnected (connectedComponentIn B (0:ℂ)):=
    (hB.connectedComponentIn).isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.mpr (hKB R₀.zero))
  obtain ⟨η,hη⟩:=hPath.joinedIn 0 (hComp R₀.zero) (criticalOrbit d c₀ p) (hComp hEnd)
  let η':C(unitInterval,ℂ):=η.toContinuousMap
  have hηB:range η'⊆B:=by
    rintro _ ⟨t,rfl⟩
    exact connectedComponentIn_subset _ _ (hη t)
  have hηM:(c₀,η')∈MarkedPaths d p:=by
    refine ⟨hCfg,η.source,η.target,?_⟩
    intro t i hi he
    exact hAvoid i hi (subset_closure (he ▸ (hηB (mem_range_self t)).2))
  obtain ⟨γ,hγ,hJoin⟩:=hLinkQ
  exact ⟨η',fun z hz=>(hηB hz).1,hJoin.trans
    (actual_disk_paths_joined E (fun i hi hz=>hAvoid i hi (subset_closure hz))
      hJoin.target_mem hηM hγ (fun z hz=>(hηB hz).2))⟩

end GeneralMultibrot.ActualPrimitiveGlobalFrameLinkedLimit
