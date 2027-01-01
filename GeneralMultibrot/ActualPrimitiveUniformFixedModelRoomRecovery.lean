/- Source-only stronger actual near-class sequence recovery consumer, retaining literal inner and target room for fixed hybrid charts. The measured width
premise is on the literal complete canonical diagram of the
corrected real finite-horizon map. Every other input concerns the
given original returns or the actual normalized boundary hybrid
limit. The source does not assume connected original approximants
and does not straighten the globally repeatedly corrected map. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
public import GeneralMultibrot.ActualPrimitiveMeasuredRecoveryRoomSample
public import GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
public import GeneralMultibrot.ActualPrimitiveRecoveredSampleLimit
public import GeneralMultibrot.ActualPrimitiveNearClassCycleBundle
public import GeneralMultibrot.ActualPrimitivePseudoCompleteDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open scoped Classical BigOperators
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveNearClassActualCycle
open GeneralMultibrot.ActualPrimitiveNearClassCycleBundle
open GeneralMultibrot.ActualPrimitiveNearClassCriticalMarks
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitivePseudoCompleteDiagram
open GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
open GeneralMultibrot.ActualPrimitiveRecoveredSampleLimit
open GeneralMultibrot.ActualPrimitiveJetFreeFrameLimit
open GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveMeasuredRecoveryRoomSample
namespace GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
set_option maxHeartbeats 5000000

/-- The recovered central room and outer target cap are selected
once from the actual fixed normalized compact model K and the
degree-only corrected height. All subsequent parameter sequences,
absolute periods, selected admissible sources and model chart
neighborhoods are universally quantified AFTER these constants. -/
theorem actual_uniform_room_recovery_for_fixed_model {d:ℕ}(hd:2≤d)
    {ν:ℝ}(hν:0<ν)(hWidth:CorrectedMeasuredHeightBound d ν)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
    (hFull:IsPreconnected Kᶜ)(hNon:K.Nontrivial)(hK0:0∈K):
    ∃δ b B ρ r C:ℝ,0<δ∧0<C∧0<b∧0<B∧ρ<1∧r<1∧
      ∀{p:ℕ→ℕ}(hp:∀j,2≤p j){c Z a₀:ℕ→ℂ}
      (D:∀j,AdmissibleSource d (p j) (c j))
      (hE:∀j,(D j).E=connectedComponentIn (((criticalIter d (c j))^[p j])⁻¹'(D j).V) 0)
      (hVb:∀j,IsBounded (D j).V)(hVf:∀j,IsPreconnected (D j).Vᶜ)
      (hZ:∀j,Z j=(criticalIter d (c j))^[p j] 0)(hZ0:∀j,Z j≠0)
      {N:Set ℂ}(hN:IsOpen N)(hNc:IsPreconnected N)(hKN:K⊆N)
      (hScale:∀j,∀z∈N,Z j*z∈(D j).E)
      {g:ℂ→ℂ}(hg:ContinuousOn g N)
      (hConv:TendstoLocallyUniformlyOn
        (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) g atTop N)
      {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d a)
      (hConj:∀z∈K,J (g z)=criticalIter d a (J z))
      (hLink:∀j,Linked d (p j) (c j) (D j).E (a₀ j)),
      (∀ᶠ j in atTop,∃S:Sample d (p j) (c j) (Z j) (a₀ j) K b B ρ r,
        S.source.V⊆ball (0:ℂ) 8∧
        (∀z∈(fun x:ℂ=>Z j*x) ''K,
          ball z (δ*Metric.diam ((fun x:ℂ=>Z j*x) ''K))⊆S.source.E)∧
        Metric.diam S.source.V≤C*Metric.diam ((fun x:ℂ=>Z j*x) ''K))∧
      ∃P:ℂ→ℂ,∃L:RecoveryFrame d P,
        K⊆L.U∧K⊆L.source.φ ''closedBall (0:ℂ) r∧
        fill L=K∧EqOn P g (L.U∩N):=by
  classical
  have hDiam:0<Metric.diam K:=Metric.diam_pos hNon hK.isBounded
  obtain ⟨b,e,b₀,B,ρ,r,C,hC,hb,hb16,he,he1000,hb₀,hB,hρ,hρ1,hr,hr1,hSample⟩:=
    actual_sample_with_room_from_corrected_measured_height hd hν hDiam
  refine ⟨b,b₀,B,ρ,r,C,hb,hC,hb₀,hB,hρ1,hr1,?_⟩
  intro p hp c Z a₀ D hE hVb hVf hZ hZ0 N hN hNc hKN hScale g hg hConv a J hJ0 hJ hConj hLink
  obtain ⟨_,hK1⟩:=actual_normalized_hybrid_critical_value hd hZ hZ0 hK0 hKN hConv hJ hConj
  have he4:e≤1/4:=he1000.trans (by norm_num)
  have hCycles:=actual_near_class_cycle_bundle hd hp D hE hVb hVf hZ hZ0
    hK hConn hFull hNon hK0 hN hNc hKN hScale hConv hJ0 hJ hConj hLink b hb hb16 e he he4
  have hSamples:∀ᶠ j in atTop,∃S:Sample d (p j) (c j) (Z j) (a₀ j) K b₀ B ρ r,
      S.source.V⊆ball (0:ℂ) 8∧
      (∀z∈(fun x:ℂ=>Z j*x) ''K,ball z (b*Metric.diam ((fun x:ℂ=>Z j*x) ''K))⊆S.source.E)∧
      Metric.diam S.source.V≤C*Metric.diam ((fun x:ℂ=>Z j*x) ''K):=by
    filter_upwards[hCycles] with j hj
    obtain ⟨T,hc,hP,hC,hInv,hMark,hMem,hEnd,hCfg,hLinked⟩:=hj
    letI:NeZero (p j):=⟨by have:=hp j;omega⟩
    let F:=criticalIter d (c j)∘T.φ
    let A:=(fun z:ℂ=>Z j*z) ''K
    let Kᵢ:=fun i:Fin (p j)=>F^[i.val] ''A
    let O:=ball (0:ℂ) 8
    have hA0:(0:ℂ)∈A:=⟨0,hK0,by simp⟩
    obtain ⟨M⟩:=actual_pseudo_cycle_mark_data hd (hp j) T.fix hA0
      (fun i=>T.phaseCompact i.val) (fun i=>T.phaseConnected i.val)
      (fun i=>T.phaseFull i.val i.isLt) (fun i=>T.phaseNontrivial i.val i.isLt)
      (fun i j hij=>T.phaseDisjoint i.val i.isLt j.val j.isLt (fun h=>hij (Fin.ext h)))
      T.returnEq T.complete
    obtain ⟨β,hβ⟩:=qc_smallPerturbation T.smooth (fun z=>(T.derivative z).trans he4)
    have hQC:IsQCAnalytic T.φ β:=by
      convert hβ using 1
      funext z;exact T.eq z
    have hKO:∀i:Fin (p j),Kᵢ i⊆O:=fun i=>(hP i.val i.isLt).trans (closedBall_subset_ball (by norm_num))
    have hPre:F⁻¹'O⊆O:=(preimage_mono ball_subset_closedBall).trans hInv
    have hAllFull:IsPreconnected (⋃i:Fin (p j),Kᵢ i)ᶜ:=by
      let Lall:PhysicalHoles (univ:Set ℂ) Kᵢ:=⟨hp j,isOpen_univ,M.compact,fun _=>subset_univ _,fun i n h=>M.disjoint h⟩
      have heq:(⋃i,Kᵢ i)ᶜ=physicalDomain univ Kᵢ:=by ext z;simp[physicalDomain]
      rw[heq]
      exact physical_domain_preconnected Lall (convex_univ.isSimplyConnected univ_nonempty) M.connected M.full M.nontriv
    let GoalAt (r₀:ℝ) : Prop :=
      let F:=criticalIter d (c j)∘T.φ
      let K:=fun i:Fin (p j)=>F^[i.val] '' A
      let κ:ℝ:=(1+e)^2/(1-2*e)
        ∃L:PhysicalHoles (ball (0:ℂ) r₀) K,
        ∃(P:Option (Fin (p j))→ℂ→ℂ)(h:Option (Fin (p j))→ℝ)
        (H:Sys (physicalDomain (ball (0:ℂ) r₀) K) (physicalF (ball (0:ℂ) r₀) K) P h)
        (φ' θ:Fin (p j)→ℂ→ℂ)(m:ℕ)(a:Fin m→Arc P h)(M:MeasuredCanonicalFamily H a)
        (A':Arcs (p j) (κ^2) ((1/h (some (phase 0)))/κ) (1/h none) 53)
        (b:A'.Arc→Arc P h)(idx:A'.Arc→Fin m)(forward:A'.Arc→Bool),
        EndExhaustion (U:=ball (0:ℂ) r₀) (K:=K) P h∧
        (∀i,ExteriorPair (K i) (φ' i) (θ i))∧
        (∀i,UniversalEnd (physicalDomain (ball (0:ℂ) r₀) K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))∧
        (1/h none≤(2*Real.pi)/Real.log 2)∧
        (∀i,((1/h (some (phase 0)))/κ)/(d:ℝ)≤A'.lw i)∧
        (∀α,b α=if forward α then a (idx α) else (a (idx α)).rev H.pos)∧
        (∀α,idx (A'.rev α)=idx α∧forward (A'.rev α)= !(forward α))∧
        (∀α,A'.X α=M.X (idx α)∧A'.X α=(b α).wid-2)∧
        (∀α,(b α).e=some (phase (A'.asrc α)))∧
        (∀α,(b α).f=some (phase (A'.atgt α)))∧
        (∀i,A'.lw i=1/h (some (phase i)))∧
        (∀u:Arc P h,u.e≠none→u.f≠none→2<u.wid→∃α,u.Eqv (b α)∧A'.X α=u.wid-2)∧
        (∀α β,α≠β→¬(b α).Eqv (b β))∧
        A'.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else M.X j
    have hDiag : GoalAt (2 * 4) :=
      actual_pseudo_complete_measured_diagram_at_radius hd (hp j) (D j) M hQC T.fix T.compact T.source
        T.smooth T.eq T.off he.le he1000 T.derivative 4 (by norm_num)
        (fun i=>hP i.val i.isLt) hC (by rw[show (2:ℝ)*4=8 by norm_num];exact hPre)
    rw [show (2:ℝ)*4=8 by norm_num] at hDiag
    unfold GoalAt at hDiag
    obtain ⟨L,P,h,H,φ',θ,m,arcs,C,A',mark,idx,forward,Ex,E',B',hOut,hLower,hRep,hRev,hMass,hSrc,hTgt,hLw,hComp,hDistinct,hSum⟩:=hDiag
    have hHeight:=hWidth (hp j) hb hb16 he he1000 (D j) T hLinked L H (φ':=φ') (θ:=θ) (m:=m) (arcs:=arcs) C A' mark idx forward
      Ex E' B' hOut hLower hRep hRev hMass hSrc hTgt hLw hComp hDistinct hSum
    exact hSample (hp j) (hZ0 j) hK hConn hK0 hK1 rfl (D j) T hKO hPre (hZ j) hLinked H
      hHeight E' B' hAllFull
  let l:Ultrafilter ℕ:=Ultrafilter.of atTop
  have hl:(l:Filter ℕ)≤atTop:=Ultrafilter.of_le _
  have hPlain:∀ᶠ j in atTop,Nonempty (Sample d (p j) (c j) (Z j) (a₀ j) K b₀ B ρ r):=
    hSamples.mono fun _ hj=>let ⟨S,_⟩:=hj;⟨S⟩
  exact ⟨hSamples,
    actual_recovered_samples_limit l hd hb₀ hρ1 hr1 (hPlain.filter_mono hl) hN hg hKN
      (by intro u hu x hx; obtain ⟨t,ht,he⟩:=hConv u hu x hx; exact ⟨t,ht,he.filter_mono hl⟩) hK hConn hFull hNon hK0 hJ0 hJ hConj⟩


/-- The fixed-model recovery law after its six constants have
been selected, with no actual parameter family frozen. -/
def UniformRoomLaw (d:ℕ)(K:Set ℂ)(δ b B ρ r C:ℝ):Prop:=
      ∀{p:ℕ→ℕ}(hp:∀j,2≤p j){c Z a₀:ℕ→ℂ}
      (D:∀j,AdmissibleSource d (p j) (c j))
      (hE:∀j,(D j).E=connectedComponentIn (((criticalIter d (c j))^[p j])⁻¹'(D j).V) 0)
      (hVb:∀j,IsBounded (D j).V)(hVf:∀j,IsPreconnected (D j).Vᶜ)
      (hZ:∀j,Z j=(criticalIter d (c j))^[p j] 0)(hZ0:∀j,Z j≠0)
      {N:Set ℂ}(hN:IsOpen N)(hNc:IsPreconnected N)(hKN:K⊆N)
      (hScale:∀j,∀z∈N,Z j*z∈(D j).E)
      {g:ℂ→ℂ}(hg:ContinuousOn g N)
      (hConv:TendstoLocallyUniformlyOn
        (fun j z=>(criticalIter d (c j))^[p j] (Z j*z)/Z j) g atTop N)
      {a:ℂ}{J:ℂ≃ₜℂ}(hJ0:J 0=0)(hJ:J ''K=filledJuliaSet d a)
      (hConj:∀z∈K,J (g z)=criticalIter d a (J z))
      (hLink:∀j,Linked d (p j) (c j) (D j).E (a₀ j)),
      (∀ᶠ j in atTop,∃S:Sample d (p j) (c j) (Z j) (a₀ j) K b B ρ r,
        S.source.V⊆ball (0:ℂ) 8∧
        (∀z∈(fun x:ℂ=>Z j*x) ''K,
          ball z (δ*Metric.diam ((fun x:ℂ=>Z j*x) ''K))⊆S.source.E)∧
        Metric.diam S.source.V≤C*Metric.diam ((fun x:ℂ=>Z j*x) ''K))∧
      ∃P:ℂ→ℂ,∃L:RecoveryFrame d P,
        K⊆L.U∧K⊆L.source.φ ''closedBall (0:ℂ) r∧
        fill L=K∧EqOn P g (L.U∩N)

theorem actual_fixed_model_has_uniform_room_law {d:ℕ}(hd:2≤d)
    {ν:ℝ}(hν:0<ν)(hWidth:CorrectedMeasuredHeightBound d ν)
    {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
    (hFull:IsPreconnected Kᶜ)(hNon:K.Nontrivial)(hK0:0∈K):
    ∃δ b B ρ r C:ℝ,0<δ∧0<C∧0<b∧0<B∧ρ<1∧r<1∧
      UniformRoomLaw d K δ b B ρ r C:=
  actual_uniform_room_recovery_for_fixed_model hd hν hWidth hK hConn hFull hNon hK0

end GeneralMultibrot.ActualPrimitiveUniformFixedModelRoomRecovery
