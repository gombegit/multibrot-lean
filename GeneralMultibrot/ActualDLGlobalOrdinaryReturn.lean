/-
The true local annular return need not be a conformal covering of
the full old physical ambient rings. Transfer its actual ideal
boundary to the exact chosen global ordinary coordinates via the
degree-one same-hole transports. The resulting real lift is
strictly increasing, continuous, surjective and has the genuine
local physical deck degree; its return identity holds as an
actual low germ at EVERY global ideal real mark.
-/
module
public import GeneralMultibrot.ActualDLLocalReturnGlobalGerm
public import GeneralMultibrot.ActualDLTranslatedSideCalibration
public import GeneralMultibrot.ActualDLFilteredOrdinaryAccess
public import GeneralMultibrot.ActualDLInverseFiniteSideMarks

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

/-- Genuine globally normalized ordinary return lift of the local
physical ring return, using the already chosen physical global
ordinary end charts. -/
theorem actual_global_ordinary_return {X U Y V K T:Set ℂ}
    (hX:IsOpen X)(hKX:K⊆X)
    (A₀:RingCoordinates X K)(A:RingCoordinates U K)
    (B₀:RingCoordinates Y T)(B:RingCoordinates V T)
    (Es:EndTransport A₀.P A.P id A₀.h A.h)
    (Et:EndTransport B₀.P B.P id B₀.h B.h)
    {F f:ℂ→ℂ}(Fm:MapsTo F (S A₀.h) (S B₀.h))
    (Fe:∀z∈S A₀.h,B₀.P (F z)=f (A₀.P z))
    {b:ℝ→ℝ}{e:ℕ}(he:0<e)(bc:Continuous b)(bm:StrictMono b)
    (bp:∀x,b (x+1)=b x+(e:ℝ))
    (bL:∀x:ℝ,Tendsto F (𝓝[S A₀.h] (x:ℂ)) (𝓝 (b x:ℂ))):
    ∃μ:ℝ→ℝ,Continuous μ∧StrictMono μ∧Surjective μ∧
      (∀x,μ (x+1)=μ x+(e:ℝ))∧
      (∀x,μ (Es.k x)=Et.k (b x))∧
      ∃L:ℂ→ℂ,∀x:ℝ,
        Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S B.h] (μ x:ℂ))∧
        (∀ᶠ z in 𝓝[S A.h] (x:ℂ),B.P (L z)=f (A.P z)):=by
  let H:=invFun Es.k
  have hLeft:LeftInverse H Es.k:=leftInverse_invFun Es.km.injective
  have hRight:RightInverse H Es.k:=rightInverse_invFun Es.ks
  have hHm:StrictMono H:=by
    intro x y hxy
    apply Es.km.lt_iff_lt.mp
    rw [hRight,hRight]
    exact hxy
  have hHs:Surjective H:=hLeft.surjective
  have hHc:Continuous H:=hHm.monotone.continuous_of_surjective hHs
  have hHp:∀x,H (x+1)=H x+1:=by
    intro x
    apply Es.km.injective
    rw [hRight,Es.kp,hRight]
  have hbs:Surjective b:=actual_periodic_real_cover_surjective (e:=(e:ℤ))
    (by omega) bc (by simpa using bp)
  let μ:=Et.k∘b∘H
  have hμc:Continuous μ:=Et.kc.comp (bc.comp hHc)
  have hμm:StrictMono μ:=Et.km.comp (bm.comp hHm)
  have hμs:Surjective μ:=Et.ks.comp (hbs.comp hHs)
  have hμp:∀x,μ (x+1)=μ x+(e:ℝ):=by
    intro x
    change Et.k (b (H (x+1)))=Et.k (b (H x))+(e:ℝ)
    rw [hHp,bp]
    have hEt:=actual_real_return_integer_period (D:=1) (ν:=Et.k) (by simpa using Et.kp) (b (H x)) (e:ℤ)
    simpa using hEt
  have hEq:∀x,μ (Es.k x)=Et.k (b x):=fun x=>by
    change Et.k (b (H (Es.k x)))=Et.k (b x)
    rw [hLeft]
  obtain ⟨L,hL⟩:=actual_local_return_global_germ hX hKX A₀ A B₀ B Es Et Fm Fe bL
  refine ⟨μ,hμc,hμm,hμs,hμp,hEq,L,fun x=>?_⟩
  obtain ⟨y,hy⟩:=Es.ks x
  have h:=hL y
  rw [←hEq y,hy] at h
  exact h

/-- Actual approach transport through the true low global
return germ (rather than through a globally defined return
cover of the entire ambient annulus). -/
theorem actual_filtered_mark_return_low_germ
    {K U:Set ℂ}{φ θ θ' P Q F L:ℂ→ℂ}{h k:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(A:AF U N P h)(hUK:U⊆Kᶜ)
    (RA:ReflectedOrdinaryEnd θ P h)(RB:ReflectedOrdinaryEnd θ' Q k)
    {μ:ℝ→ℝ}{x:ℝ}
    (hL:Tendsto L (𝓝[S h] (x:ℂ)) (𝓝[S k] (μ x:ℂ)))
    (hComm:∀ᶠ z in 𝓝[S h] (x:ℂ),Q (L z)=F (P z))
    {ι:Type*}{l:Filter ι}{γ:ι→ℂ}(hγ:∀ᶠ t in l,γ t∈U)
    (hPhase:Tendsto (θ∘γ) l (𝓝 (RA.axisPhase x))):
    Tendsto (θ'∘F∘γ) l (𝓝 (RB.axisPhase (μ x))):=by
  obtain ⟨ζ,hζ,hProj⟩:=GeneralMultibrot.ActualDLFilteredOrdinaryAccess.actual_filtered_physical_approach_lifts_to_mark
    E hUK A RA x hγ hPhase
  have hZ:=(actual_reflected_general_phase RB (μ x)).comp (hL.comp hζ)
  refine hZ.congr' ?_
  filter_upwards [hζ.eventually hComm,hProj] with t ht htP
  change θ' (Q (L (ζ t)))=θ' (F (γ t))
  rw [ht,htP]

/-- A true global low-germ mark return sends every actual circular
closure contact of the whole source obstacle to a true closure
contact of the whole target obstacle. -/
theorem actual_global_obstacle_mark_preimage {K K' U V X T T':Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates V K')
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (hT:IsCompact T)(hTU:T⊆U)(hX:IsOpen X)(hKX:K⊆X)
    {f L:ℂ→ℂ}{μ:ℝ→ℝ}
    (hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S B.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),B.P (L z)=f (A.P z))
    (hMap:∀z∈T\K,z∈X\K→f z∈T'\K')
    {x:ℝ}(hMark:RA.axisPhase x∈closure (A.theta '' (T\K))):
    RB.axisPhase (μ x)∈closure (B.theta '' (T'\K')):=by
  obtain ⟨v,hv,hvL⟩:=mem_closure_iff_seq_limit.mp hMark
  choose z hz he using hv
  have hLim:Tendsto (A.theta∘z) atTop (𝓝 (RA.axisPhase x)):=
    hvL.congr' (Eventually.of_forall fun n=>(he n).symm)
  have hzT:∀ᶠ n in atTop,z n∈T\K:=Eventually.of_forall hz
  have hzX:=GeneralMultibrot.ActualDLFreeSidePullback.actual_compact_obstacle_approach_mem
    A.exteriorPair hT hX hKX (RA.axisPhase_norm x) hzT hLim
  have hzU:∀ᶠ n in atTop,z n∈U\K:=hzT.mono fun _ hn=>⟨hTU hn.1,hn.2⟩
  have hRet:=actual_filtered_mark_return_low_germ A.exteriorPair A.chart.af
    (fun _ hz=>hz.2) RA RB (hL x) (hComm x) hzU hLim
  apply isClosed_closure.mem_of_tendsto hRet
  filter_upwards [hzT,hzX] with n hn hnX
  exact subset_closure (mem_image_of_mem _ (hMap _ hn hnX))

end GeneralMultibrot.ActualDLRealAttachment
