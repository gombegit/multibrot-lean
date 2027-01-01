/- A same-class scalar-zero core on a weak chart parameter is an actual
connected primitive return of the original polynomial, provided its
literal normalized compact invariant core lies inside the old target.
Recover the true selected component, properness, phase separation and
all-neighborhood same-center Linked. No pseudo-map enters here. -/
module
public import GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
public import GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
public import GeneralMultibrot.ActualLittleFillProperties
public import GeneralMultibrot.ActualGRLocalReturnShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology TauCeti
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveWeakModelChart GeneralMultibrot.ActualPrimitiveWeakChartRecoveryReentry
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap GeneralMultibrot.ActualPrimitiveOOWeakClosure
open GeneralMultibrot.ActualPrimitiveWeakChartPhases GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure GeneralMultibrot.ActualPrimitiveCompactPhaseFullness
open GeneralMultibrot.CanonicalFullContinuum (bounded_simplyConnected_full)
namespace GeneralMultibrot.ActualPrimitiveWeakActualConnectedReturn
set_option maxHeartbeats 4000000

theorem actual_weak_connected_core_gives_true_linked_return {d p:ℕ}(hd:2≤d)(hp:0<p)
    {g:ℂ→ℂ}{M U:Set ℂ}(X:ModelChart g M U)
    (A:ℂ→ℂ){Lcap:ℝ}{Up:Set ℂ}{a c:ℂ}
    (W:Weak d p A (X.nr d p A) X.R Lcap Up X.Q X.H (closure X.W) a c)
    {K:Set ℂ}(hKc:IsPreconnected K)(hK0:(0:ℂ)∈K)(hKQ:K⊆X.Q)
    (hInv:MapsTo (normalizedReturn d p A c) K K):
    ∃R:MarkedReturnData d p c,R.L.U=W.source.E∧R.L.V=W.source.V∧
      c∈multibrotSet d∧
      (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))∧
      (∀O:Set ℂ,IsOpen O→littleFill R.L⊆O→Linked d p c O a):=by
  let D:=W.source
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  let α:=A c
  have hα:α≠0:=W.scale
  let S:=Homeomorph.mulLeft₀ α hα
  have hS(z:ℂ):S z=α*z:=rfl
  have hSi(z:ℂ):S.symm z=z/α:=by apply S.injective;rw[S.apply_symm_apply,hS];field_simp
  have hFcont:Continuous F:=(iterate_holo d c p).continuous
  have hVimage:D.V=S.symm ''X.Q:=by
    ext z
    constructor
    · intro hz
      refine ⟨S z,?_,S.symm_apply_apply _⟩
      rw[W.targetEq] at hz
      exact hz
    · rintro ⟨w,hw,rfl⟩
      rw[W.targetEq]
      change α*S.symm w∈X.Q
      rw[←hS,S.apply_symm_apply]
      exact hw
  have hQb:IsBounded X.Q:=X.Qcompact.isBounded.subset subset_closure
  have hDomain:IsJordanDomain X.Q:=⟨X.Qopen,
    X.QJordan.isConnected_of_isOpen_of_isBounded X.Qopen hQb,hQb,X.QJordan⟩
  have hVc:IsPreconnected D.V:=by rw[hVimage];exact hDomain.isConnected.isPreconnected.image _ S.symm.continuous.continuousOn
  have hVb:IsBounded D.V:=isBounded_ball.subset W.room
  have hVf:IsPreconnected D.Vᶜ:=by
    rw[hVimage,←S.symm.image_compl]
    exact (bounded_simplyConnected_full X.Qopen hDomain.isSimplyConnected hQb).image _ S.symm.continuous.continuousOn
  have hClos:closure D.E⊆D.V:=by
    intro z hz
    have hC:closure D.E⊆S ⁻¹' closure X.W:=closure_minimal
      (fun w hw=>W.trap w hw) (isClosed_closure.preimage S.continuous)
    rw[W.targetEq]
    exact X.WQ (hC hz)
  have hComp:IsCompact (closure D.E):=
    isCompact_of_isClosed_isBounded isClosed_closure (hVb.subset D.inner).closure
  have hFront:∀z∈frontier D.E,F z∉D.V:=by
    intro z hz
    rw[W.component] at hz
    exact TauCeti.frontier_connectedComponentIn_subset_compl (D.openV.preimage hFcont) 0 hz
  have hSkip:∀z∈D.E,∀i:ℕ,0 < i → i<p→(criticalIter d c)^[i] z≠0:=by
    intro z hz i hi hip he
    exact disjoint_left.1 (D.phase i hi hip) ⟨z,hz,he⟩ (D.inner D.zero)
  have hCrit:∀z∈D.E,z≠0→deriv F z≠0:=by
    intro z hz hz0 he
    change deriv ((criticalIter d c)^[p]) z=0 at he
    rw[deriv_iterate_eq_cycleMultiplier] at he
    obtain ⟨i,hi,hi0⟩:=(cycleMultiplier_eq_zero_iff hd c z p).1 he
    by_cases h:i=0
    · subst i;exact hz0 (by simpa[orbitPoint] using hi0)
    · exact hSkip z hz i (Nat.pos_of_ne_zero h) hi hi0
  let L:LittleReturn d c p:=⟨D.E,D.V,D.openE,D.openV,hComp,hClos,D.ret,hFront,hCrit⟩
  let Kphys:=S.symm ''K
  have hKphys:IsPreconnected Kphys:=hKc.image _ S.symm.continuous.continuousOn
  have hKphys0:(0:ℂ)∈Kphys:=⟨0,hK0,by rw[hSi,zero_div]⟩
  have hKphysV:Kphys⊆D.V:=by rw[hVimage];exact image_mono hKQ
  have hKphysInv:MapsTo F Kphys Kphys:=by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨normalizedReturn d p A c z,hInv hz,?_⟩
    rw[hSi,hSi]
    change (α*F (z/α))/α=F (z/α)
    field_simp
  have hKphysE:Kphys⊆D.E:=by
    rw[W.component]
    exact hKphys.subset_connectedComponentIn hKphys0 (fun z hz=>hKphysV (hKphysInv hz))
  have hL0:(0:ℂ)∈littleFill L:=fun k=>hKphysE (hKphysInv.iterate k hKphys0)
  let R:MarkedReturnData d p c:=⟨L,W.component,hVc,hVb,hVf,hSkip,hL0⟩
  have hM:c∈multibrotSet d:=(mem_multibrotSet_iff_zero_mem_filled d c).2
    (littleCycle_subset_filled hp L (mem_littleCycle.2 ⟨0,hp,0,hL0,rfl⟩))
  have hFillGeom:=actual_little_fill_geometry hd hp L W.component hVb hVf hSkip hL0
  have hPhases:∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill L)
      ((criticalIter d c)^[j] ''littleFill L):=by
    have hOrder:∀i j,i<j→j<p→Disjoint ((criticalIter d c)^[i] ''littleFill L)
      ((criticalIter d c)^[j] ''littleFill L):=by
      intro i j hij hj
      apply disjoint_left.2
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      have hEq:=congrArg ((criticalIter d c)^[p-j]) he
      rw[←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel hj.le] at hEq
      have hxE:x∈D.E:=littleFill_subset_U L hx
      have hyRet:F y∈D.V:=D.ret (littleFill_subset_U L hy)
      exact disjoint_left.1 (D.phase (p-j+i) (by omega) (by omega)) ⟨x,hxE,rfl⟩ (hEq ▸ hyRet)
    intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact hOrder i j h hj
    · exact (hOrder j i h hi).symm
  have hAllLink:∀O:Set ℂ,IsOpen O→littleFill L⊆O→Linked d p c O a:=by
    intro O hO hKO
    obtain ⟨γ,hγ,hJoin⟩:=W.link
    let B:=O∩D.V
    have hBo:IsOpen B:=hO.inter D.openV
    have hKB:littleFill L⊆B:=fun z hz=>⟨hKO hz,D.inner (littleFill_subset_U L hz)⟩
    have hKc':IsPreconnected (littleFill L):=hFillGeom.2.1
    have hBC:littleFill L⊆connectedComponentIn B 0:=
      hKc'.subset_connectedComponentIn hL0 hKB
    have hPath:IsPathConnected (connectedComponentIn B (0:ℂ)):=
      (hBo.connectedComponentIn).isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.mpr (hKB hL0))
    have hZ:(criticalIter d c)^[p] 0∈littleFill L:=littleFill_return_invariant L hL0
    have hZ':criticalOrbit d c p∈littleFill L:=by simpa[criticalOrbit] using hZ
    obtain ⟨η,hη⟩:=hPath.joinedIn 0 (hBC hL0) (criticalOrbit d c p) (hBC hZ')
    have hηB:range η⊆B:=by rintro _ ⟨t,rfl⟩;exact connectedComponentIn_subset _ _ (hη t)
    have hAvoid(i:Fin p)(hi:0 < i.val):criticalOrbit d c i.val∉D.V:=by
      intro he
      exact disjoint_left.1 (D.phase i.val hi i.isLt) ⟨0,D.zero,rfl⟩ he
    let η':C(unitInterval,ℂ):=⟨η,η.continuous⟩
    have hηMem:(c,η')∈MarkedPaths d p:=by
      refine ⟨hJoin.target_mem.1,η.source,η.target,?_⟩
      intro t i hi he
      exact hAvoid i hi (he ▸ (hηB (mem_range_self t)).2)
    let E:ℂ≃ₜ↥D.V:=W.targetEq.symm ▸ scaleChart W.scale X.Qchart
    exact ⟨η',fun z hz=>(hηB hz).1,hJoin.trans
      (actual_disk_paths_joined E hAvoid hJoin.target_mem hηMem hγ (fun z hz=>(hηB hz).2))⟩
  exact ⟨R,rfl,rfl,hM,hPhases,hAllLink⟩
end GeneralMultibrot.ActualPrimitiveWeakActualConnectedReturn
