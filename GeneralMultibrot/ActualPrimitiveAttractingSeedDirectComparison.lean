/- A moved attracting canonical seed and an independent selected
direct attracting scalar have the identical actual physical
multiplier germ. Retain the literal normalization scale and the
witness's own smaller cap. This gives exact weighted multiplicity
comparison at a moving root, including arbitrary chosen charts. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteAttractingCanonicalSeedWeights
public import GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
public import GeneralMultibrot.ActualPrimitivePhysicalMultiplierBranchOverlap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData (cap)
open GeneralMultibrot.ActualPrimitiveFiniteAttractingCanonicalSeedWeights
open GeneralMultibrot.ActualPrimitivePhysicalMultiplierBranchOverlap
open GeneralMultibrot.ActualPrimitiveAttractingResidualGerm
open GeneralMultibrot.ActualPrimitiveRawResidualMultiplicity
namespace GeneralMultibrot.ActualPrimitiveAttractingSeedDirectComparison
set_option maxHeartbeats 3000000

theorem actual_attracting_seed_witness_residual {d p:ℕ}(hd:2≤d)(hp:0<p)
    {V O:Set ℂ}{y w c:ℂ}(hy:y∈multibrotSet d)
    (hw:criticalIter d y w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1)
    {A:ℂ→ℂ}{q:ℂ→Tan d V}(hq:ContinuousAt q c)
    (hRet:∀ᶠ t in 𝓝 c,EqOn (fn (q t)) (normalizedReturn d p A t) (closure V))
    (hScale:∀ᶠ t in 𝓝 c,A t≠0)
    {F:Tan d V→ℂ}(hWitness:AttractingSeedWitness (O:=O) y w (q c) F):
    Nonempty (AttractingResidual d p y c (F∘q)):=by
  obtain ⟨H,β,hH,hH0,hHAE,hConj,s,hs,hV,ξ,μ,hξ,hξ0,hFix,hμ,hμAn,hμBase,hF⟩:=hWitness
  let W:=cap d y H s
  let q':ℂ→Tan d W:=tanRestrict hV∘q
  have hW:IsOpen W:=(actual_mated_open_cap hd hy H hs).1
  have hq':ContinuousAt q' c:=(tanRestrict hV).continuous.continuousAt.comp hq
  have hRet':∀ᶠ t in 𝓝 c,EqOn (fn (q' t)) (normalizedReturn d p A t) (closure W):=by
    filter_upwards[hRet] with t ht z hz
    dsimp only [q',Function.comp_apply]
    rw[fn_tanRestrict_eq hV (q t) hz]
    exact ht (closure_mono hV hz)
  have hPhys:∀ᶠ t in 𝓝 c,ξ (q' t)∈W∧fn (q' t) (ξ (q' t))=ξ (q' t)∧
      μ (q' t)=deriv (fn (q' t)) (ξ (q' t)):=by
    filter_upwards[hq'.tendsto.eventually hFix] with t ht
    exact ⟨ht.2,ht.1,hμ (q' t)⟩
  have hμAtt:∀ᶠ t in 𝓝 c,‖μ (q' t)‖<1:=by
    have hn:‖μ (tanRestrict hV (q c))‖<1:=by rw[hμBase];exact hAtt
    exact (hμAn.continuousAt.norm.tendsto.comp hq'.tendsto).eventually_mem (Iio_mem_nhds hn)
  have hPeriod:=actual_normalized_physical_fixed_multiplier hW q' ξ μ hRet' hScale hPhys
  let M(t:ℂ):ℂ:=μ (q' t)
  let x(t:ℂ):ℂ:=ξ (q' t)/A t
  let «λ»:ℂ→ℂ:=fun _=>(d:ℂ)*w^(d-1)
  let ζ:ℂ→ℂ:=fun _=>w
  have hP:∀ᶠ t in 𝓝 c,PeriodicPointOfPeriod d t (x t) p∧
      M t=cycleMultiplier d t (x t) p∧‖M t‖<1:=by
    filter_upwards[hPeriod,hμAtt] with t ht hA
    exact ⟨⟨hp,ht.1⟩,ht.2,hA⟩
  have hModel:PeriodicPointOfPeriod d y (ζ y) 1∧«λ» y=cycleMultiplier d y (ζ y) 1∧‖«λ» y‖<1:=
    ⟨⟨by omega,by simpa[ζ,orbitPoint] using hw⟩,by simp[«λ»,ζ],hAtt⟩
  exact ⟨⟨M,«λ»,x,ζ,hP,hModel,Eventually.of_forall fun t=>hF (q t)⟩⟩

theorem actual_attracting_seed_direct_weight {d p:ℕ}(hd:2≤d)(hp:0<p)
    {V O:Set ℂ}{y w c:ℂ}(hy:y∈multibrotSet d)
    (hw:criticalIter d y w=w)(hAtt:‖(d:ℂ)*w^(d-1)‖<1)
    {A:ℂ→ℂ}{q:ℂ→Tan d V}(hq:ContinuousAt q c)
    (hRet:∀ᶠ t in 𝓝 c,EqOn (fn (q t)) (normalizedReturn d p A t) (closure V))
    (hScale:∀ᶠ t in 𝓝 c,A t≠0)
    {F:Tan d V→ℂ}(hWitness:AttractingSeedWitness (O:=O) y w (q c) F)
    {f:ℂ→ℂ}(hDirect:AttractingResidual d p y c f):
    analyticOrderNatAt (F∘q) c=analyticOrderNatAt f c:=by
  obtain ⟨hA⟩:=actual_attracting_seed_witness_residual hd hp hy hw hAtt hq hRet hScale hWitness
  have he:=actual_attracting_residual_germs_equal hd hA hDirect
  change (analyticOrderAt (F∘q) c).toNat=(analyticOrderAt f c).toNat
  rw[analyticOrderAt_congr he]
end GeneralMultibrot.ActualPrimitiveAttractingSeedDirectComparison
