/- Carry the actual complete ordinary mark fibre from the source
petal to the target cap through one genuine marked immersion.
All actual outside target tree contacts are covered: any such
approach lifts to compact source tree, a unit ordinary cluster
is forced by exact cap injectivity, and the actual low end
transport identifies the same selected source mark. -/
module
public import GeneralMultibrot.ActualDLGlobalOrdinaryReturn
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric Bornology
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ExteriorWinding
namespace GeneralMultibrot.ActualDLCommonCapMarkFibre
set_option maxHeartbeats 2000000

/-- Actual target cap mark set and source/target fibre equivalence.
This uses only one literal locally injective physical cap, not a
second arbitrary ordinary angular marking. It applies to the
nonidentity sewn ψ-PL inclusion as well as original identity. -/
theorem actual_common_cap_complete_mark_fibre {U K T V Q E:Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates V Q)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {ι:ℂ→ℂ}(J:EndTransport A.P B.P ι A.h B.h)
    (hT:IsCompact T)(hTK:K⊆T)(hTU:T⊆U)(hi:ContinuousOn ι T)(hij:InjOn ι T)
    (hImage:ι ''T=E)(hKimage:ι ''K=Q)
    {d:ℕ}(p:Fin d→ℂ)(hPN:∀j,‖p j‖=1)(hPi:Injective p)
    (hMark:∀u∈closure (A.theta ''(T\K)),‖u‖=1→u∈range p):
    ∃r:Fin d→ℂ,Injective r∧(∀j,‖r j‖=1)∧
      (∀x:ℝ,RB.axisPhase (J.k x)∈range r↔RA.axisPhase x∈range p)∧
      ∀u∈closure (B.theta ''(E\Q)),‖u‖=1→u∈range r:=by
  classical
  choose x hx using fun j=>RA.axisPhase_onto_sphere (hPN j)
  let r:Fin d→ℂ:=fun j=>RB.axisPhase (J.k (x j))
  have hJp:∀x:ℝ,∀n:ℤ,J.k (x+n)=J.k x+n:=by
    intro x n;simpa using actual_real_return_integer_period (D:=1) (by simpa using J.kp) x n
  have hEq(a b:ℝ):RB.axisPhase (J.k a)=RB.axisPhase (J.k b)↔RA.axisPhase a=RA.axisPhase b:=by
    constructor
    · intro h
      obtain ⟨n,hn⟩:=RB.axisPhase_fibers.1 h
      have he:J.k b=J.k (a+n):=by rw[hJp];exact hn
      exact RA.axisPhase_fibers.2 ⟨n,J.km.injective he⟩
    · intro h
      obtain ⟨n,hn⟩:=RA.axisPhase_fibers.1 h
      exact RB.axisPhase_fibers.2 ⟨n,by rw[hn,hJp]⟩
  have hR:Injective r:=by
    intro i j he;apply hPi;rw[←hx i,←hx j];exact (hEq _ _).1 he
  have hF(a:ℝ):RB.axisPhase (J.k a)∈range r↔RA.axisPhase a∈range p:=by
    constructor
    · rintro ⟨i,hi⟩;exact ⟨i,(hx i).symm.trans ((hEq _ _).1 hi)⟩
    · rintro ⟨i,hi⟩;exact ⟨i,(hEq _ _).2 ((hx i).trans hi)⟩
  refine ⟨r,hR,fun _=>RB.axisPhase_norm _,hF,?_⟩
  intro u hu hU
  obtain ⟨z,hz,hLim⟩:=mem_closure_iff_seq_limit.1 hu
  choose v hv hvEq using hz
  have hv':∀n,v n∈E\Q:=hv
  have hVL:Tendsto (B.theta∘v) atTop (𝓝 u):=hLim.congr' (Eventually.of_forall fun n=>(hvEq n).symm)
  have hPre(n:ℕ):∃w∈T\K,ι w=v n:=by
    obtain ⟨w,hw,he⟩:=hImage.symm ▸ (hv' n).1
    exact ⟨w,⟨hw,fun h=> (hv' n).2 (hKimage ▸ (show v n∈ι '' K from ⟨w,h,he⟩))⟩,he⟩
  choose w hw hwEq using hPre
  obtain ⟨R,hR⟩:=hT.isBounded.exists_norm_le
  obtain ⟨Bnd,hBnd⟩:=A.exteriorPair.theta_bdd (R+1)
  have hB(n:ℕ):A.theta (w n)∈closedBall 0 Bnd:=by
    rw[mem_closedBall,dist_zero_right];exact hBnd _ (hw n).2 (lt_of_le_of_lt (hR _ (hw n).1) (by linarith))
  obtain ⟨p₀,hp₀,k,hk,hP⟩:=(isCompact_closedBall (0:ℂ) Bnd).tendsto_subseq (x:=A.theta∘w) hB
  have hP1:1≤‖p₀‖:=le_of_tendsto_of_tendsto' tendsto_const_nhds (continuous_norm.continuousAt.tendsto.comp hP)
    (fun n=>(A.exteriorPair.theta_maps (hw (k n)).2).le)
  have hpC:p₀∈closure (A.theta ''(T\K)):=isClosed_closure.mem_of_tendsto hP
    (Eventually.of_forall fun n=>subset_closure (mem_image_of_mem _ (hw (k n))))
  have hPV:Tendsto (v∘k) atTop (𝓝 (ι (A.phi p₀)))∨‖p₀‖=1:=by
    by_cases he:‖p₀‖=1
    · exact Or.inr he
    · left
      have hpE:p₀∈exterior:=lt_of_le_of_ne hP1 (Ne.symm he)
      have hϕ:=((A.exteriorPair.phi_diff.continuousOn.continuousAt (isOpen_lt continuous_const continuous_norm |>.mem_nhds hpE)).tendsto.comp hP)
      have hwL:Tendsto (w∘k) atTop (𝓝 (A.phi p₀)):=hϕ.congr' (Eventually.of_forall fun n=>A.exteriorPair.right _ (hw (k n)).2)
      have hpT:A.phi p₀∈T:=hT.isClosed.mem_of_tendsto hwL (Eventually.of_forall fun n=>(hw (k n)).1)
      have hWL:Tendsto (w∘k) atTop (𝓝[T] (A.phi p₀)):=tendsto_nhdsWithin_iff.2 ⟨hwL,Eventually.of_forall fun n=>(hw (k n)).1⟩
      exact ((hi (A.phi p₀) hpT).tendsto.comp hWL).congr' (Eventually.of_forall fun n=>hwEq (k n))
  have hp1:‖p₀‖=1:=by
    rcases hPV with hV|he
    · by_contra hne
      have hpE:p₀∈exterior:=lt_of_le_of_ne hP1 (Ne.symm hne)
      have hpOut:A.phi p₀∉K:=A.exteriorPair.phi_maps hpE
      have hpTL:Tendsto (w∘k) atTop (𝓝 (A.phi p₀)):=
        ((A.exteriorPair.phi_diff.continuousOn.continuousAt (isOpen_lt continuous_const continuous_norm |>.mem_nhds hpE)).tendsto.comp hP).congr'
          (Eventually.of_forall fun n=>A.exteriorPair.right _ (hw (k n)).2)
      have hpT:A.phi p₀∈T:=hT.isClosed.mem_of_tendsto hpTL (Eventually.of_forall fun n=>(hw (k n)).1)
      have hOut:ι (A.phi p₀)∉Q:=by
        intro hh
        obtain ⟨b,hb,hbe⟩:=hKimage.symm ▸ hh
        exact hpOut (hij (hTK hb) hpT hbe ▸ hb)
      have hVout:Tendsto (v∘k) atTop (𝓝[Qᶜ] (ι (A.phi p₀))):=tendsto_nhdsWithin_iff.2 ⟨hV,Eventually.of_forall fun n=>(hv' (k n)).2⟩
      have hθ:ContinuousWithinAt B.theta Qᶜ (ι (A.phi p₀)):=B.exteriorPair.theta_diff.continuousOn _ hOut
      have hEq:B.theta (ι (A.phi p₀))=u:=tendsto_nhds_unique (hθ.tendsto.comp hVout) (hVL.comp hk.tendsto_atTop)
      have hh:1<‖B.theta (ι (A.phi p₀))‖:=B.exteriorPair.theta_maps hOut
      rw[hEq,hU] at hh;exact (lt_irrefl _ hh).elim
    · exact he
  obtain ⟨j,hj⟩:=hMark p₀ hpC hp1
  have hPhase:Tendsto (A.theta∘(w∘k)) atTop (𝓝 (RA.axisPhase (x j))):=by rw[hx,hj];exact hP
  have hJT:Tendsto J.T (𝓝[S A.h] (x j:ℂ)) (𝓝[S B.h] (J.k (x j):ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨J.low _,eventually_mem_nhdsWithin.mono J.m⟩
  have hComm:∀ᶠ z in 𝓝[S A.h] (x j:ℂ),B.P (J.T z)=ι (A.P z):=eventually_mem_nhdsWithin.mono fun _ hz=>J.c _ hz
  have hMarkRet:=actual_filtered_mark_return_low_germ A.exteriorPair A.chart.af (show U\K⊆Kᶜ from fun _ hz=>hz.2)
    RA RB hJT hComm (Eventually.of_forall fun n=>⟨hTU (hw (k n)).1,(hw (k n)).2⟩) hPhase
  have hh:Tendsto (B.theta∘v∘k) atTop (𝓝 (r j)):=hMarkRet.congr' (Eventually.of_forall fun n=>congrArg B.theta (hwEq (k n)))
  exact ⟨j,tendsto_nhds_unique hh (hVL.comp hk.tendsto_atTop)⟩

end GeneralMultibrot.ActualDLCommonCapMarkFibre
