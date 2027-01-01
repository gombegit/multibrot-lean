/- The actual H1 selected star inverse reference uses the very
SAME analytic sheet already counted by the oriented corner/metric
registry. Compare the two full analytic lifts on an actual central
point (from the true lower coordinate limit); disjoint central
supports force identical sheet index. Thus S3 completion preserves
literal metric index, both physical compact labels, and the exact
normalized model inverse star. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
public import GeneralMultibrot.ActualALLagH1PrescribedWideReference

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalActualProperClassHomotopy
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualPhaseAStarPathClassification
noncomputable section
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList (actualSideSetoid)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000

/-- Actual distinct analytic trim sheets of the SAME canonical
rectangle cannot agree at a central point of one literal path. -/
theorem actual_AL_same_prescribed_sheet_from_central_path {p m e:ℕ}{Y X:Set ℂ}
    {N:Option (Fin p)→Filter ℂ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    {H:Sys Y N P h}(a:Fin m→Arc P h)(M:∀i,FullMarkedFlower H (a i))
    (Wset:Finset (Fin m)){F:ℂ→ℂ}(B:WideSheetFamily (X:=X) (F:=F) (e:=e) a M Wset)
    (k:Wset){j l:Fin e}{u v:ℝ→ℂ}(um:MapsTo u (Ioo 0 1) (FoliatedRectangleFlow.Bx (M k.val).M.R.W))
    {x:ℝ}(hx:x∈Icc 2 ((M k.val).M.R.W-2))
    (h₀:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
    (hJ:∀r∈Ioo (0:ℝ) 1,v r=B.L k j (u r))
    (hL:∀r∈Ioo (0:ℝ) 1,v r=B.L k l (u r)):j=l:=by
  have hX:x∈Ioo 1 ((M k.val).M.R.W-1):=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hRe:Tendsto (fun r=>(u r).re) (𝓝[>] (0:ℝ)) (𝓝 x):=by
    simpa [Function.comp_def] using (continuous_re.tendsto (x:ℂ)).comp h₀
  have hN:∀ᶠ r in 𝓝[>] (0:ℝ),(u r).re∈Ioo 1 ((M k.val).M.R.W-1):=
    hRe.eventually (isOpen_Ioo.mem_nhds hX)
  obtain ⟨r,hr,hre⟩:=((Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (one_pos : (0:ℝ) < 1))).and hN).exists
  have hz:u r∈trim M Wset k:=⟨hre,(um hr).2⟩
  have hEq:B.Q k j (u r)=B.Q k l (u r):=by
    rw [←(B.fullLift k j).2.2.2 hz,←(B.fullLift k l).2.2.2 hz,←hJ r hr,←hL r hr]
  by_contra h
  exact disjoint_left.1 (B.disj k h) (mem_image_of_mem _ hz) ⟨u r,hz,hEq.symm⟩

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (Z:CoarseMarkAtlas A M P)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (J₀:LagH1EndAtlas A M P U Z C₁ L₀ L₁)(C:LagChosenModelCutCells A M)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))(Wset:Finset (Fin m))

/-- Exact selected analytic metric index `l` and actual H1 star
reference of the SAME original oriented literal gap. This is a
pure identity/geometry bridge; the actual unit metric gain is
provided by the same already chosen sheet and retained by caller. -/
theorem actual_AL_measured_same_sheet_reference
    (t:ℕ)(D:RelativeFineTimeData A M t)(Lt:LagEmbeddedDisk A t)
    (B:WideSheetFamily (X:=actualSewnFineDomain A M t D) (F:=D.R.G) (e:=d^t) a Mrect Wset)
    {q:Quotient (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b)}{γ:C(I,ℂ)}{i₀ i₁:Fin D.P.m}
    (G:LagCanonicalGap A M P U Z C₁ L₀ L₁ J₀ C a Mrect t D q γ i₀ i₁)
    (hK:G.k∈Wset)(l:Fin (d^t))
    {u v:ℝ→ℂ}(ud:DifferentiableOn ℝ u (Ioo 0 1))(vd:DifferentiableOn ℝ v (Ioo 0 1))
    (hLiteral:∀r:J,actualALOrientPath G.rev γ ⟨r.1,r.2.1.le,r.2.2.le⟩=v r)
    (um:MapsTo u (Ioo 0 1) (FoliatedRectangleFlow.Bx (Mrect G.k).M.R.W))
    (vm:MapsTo v (Ioo 0 1) (actualSewnFineDomain A M t D))
    (hRel:∀r∈Ioo (0:ℝ) 1,D.R.G (v r)=ActualALWideSheetAtlas.k a Mrect Wset ⟨G.k,hK⟩ (u r))
    {x y:ℝ}(hx:x∈Icc 2 ((Mrect G.k).M.R.W-2))(hy:y∈Ioo 0 (Mrect G.k).M.R.W)
    (h₀:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))(h₁:Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I)))
    (hL:∀r∈Ioo (0:ℝ) 1,v r=B.L ⟨G.k,hK⟩ l (u r)):
    let Δ:=actualStarDisk (M.Z i).cell C G.Ref.x
    let Ω:=J₀.D₀.emb '' (A.support.J.symm '' Δ)
    let K:=A.support.J∘(A.time.A t).Q
    let ξs:=actualALOrientPath G.rev G.Ref.ξs
    ∃W:Set ℂ,∃z:ℂ,∃βstar:J→actualSewnFineDomain A M t D,∃β ψ:C(I,ℂ),
      z∈W∧D.R.G z=J₀.D₀.emb (A.support.J.symm G.Ref.x.1)∧
      W=connectedComponentIn (actualSewnFineDomain A M t D∩D.R.G⁻¹'Ω) z∧
      (∀w∈W,D.R.G w=J₀.D₀.emb (A.support.J.symm G.Ref.x.1)→w=z)∧
      K '' W=connectedComponentIn (((criticalIter d A.support.a)^[t])⁻¹'Δ) (K z)∧
      ((criticalIter d A.support.a)^[t]) (K z)=G.Ref.x.1∧
      (∀r,β r∈(A.time.A t).D)∧(∀r,D.R.G (β r)=ξs r)∧
      (∀r:J,β ⟨r.1,r.2.1.le,r.2.2.le⟩=(βstar r:ℂ))∧
      (∃H:I×J→actualSewnFineDomain A M t D,IsProperMap H∧
        (∀r:J,(H (0,r):ℂ)=B.Q ⟨G.k,hK⟩ l ((((Mrect G.k).M.R.W/2:ℝ):ℂ)+(r.1:ℂ)*Complex.I))∧
        ∀r:J,H (1,r)=βstar r)∧
      β 0∈actualSewnFineHole A M t D G.low∧β 1∈actualSewnFineHole A M t D G.high∧
      (∀r,ψ r=K (β r))∧ψ 0∈D.P.L G.low∧ψ 1∈D.P.L G.high∧
      (∀r∈Ioo (0:I) 1,β r∈W)∧
      (∀r∈Ioo (0:I) 1,ψ r∈connectedComponentIn (((criticalIter d A.support.a)^[t])⁻¹'Δ) (K z)):=by
  intro Δ Ω K ξs
  let ξm:=actualALOrientPath G.rev G.Ref.ξm
  have hξ:∀r,ξs r∈(A.time.A 0).D:=fun r=>(G.Ref.geom (actualALOrientTime G.rev r)).2.2.2.1
  obtain ⟨_,hEmbed,hStar,_,_⟩:=G.oriented_reference_geometry
  obtain ⟨W,z,βstar,hW,_,hAnchor,hTest⟩:=actual_AL_lag_H1_prescribed_wide_reference A M P U Z C₁ L₀ L₁ J₀
    a Mrect Wset t D Lt B ⟨G.k,hK⟩ G.wide C G.Ref.x G.ζ ξm ξs hξ hStar (fun r _=>hEmbed r) G.refTrace
  obtain ⟨l',hPath,_,β,ψ,hβD,hβRet,hβstar,hβ0,hβ1,hψ,hψ0,hψ1,hβW,hψW⟩:=
    hTest (actualALOrientPath G.rev γ) G.low G.high G.γ0 G.γ1 ud vd hLiteral um vm hRel hx hy h₀ h₁
  have he:=actual_AL_same_prescribed_sheet_from_central_path a Mrect Wset B ⟨G.k,hK⟩ um hx h₀ hL hPath
  subst l'
  obtain ⟨hz,hzRet,hWq,hUniq,hImg,hCenter⟩:=hW l
  exact ⟨W l,z l,βstar l,β,ψ,hz,hzRet,hWq,hUniq,hImg,hCenter,hβD,hβRet,hβstar,hAnchor l,hβ0,hβ1,hψ,hψ0,hψ1,hβW,hψW⟩

end GeneralMultibrot.ActualALMeasuredSelection
