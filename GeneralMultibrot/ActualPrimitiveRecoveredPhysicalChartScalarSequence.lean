/- Exact hTransSeq analytic engine once the SAME recovered limiting
frame and actual new chart have been selected. The compact common
Banach source contains both literal measured closures and a compact
restriction of the recovered frame. All physical scalar maps are
the already selected maps, compared by exact restriction uniqueness.
Source only. -/
module
public import GeneralMultibrot.ActualPrimitiveRecoveredFramePhysicalScalarRatio
public import GeneralMultibrot.ActualPrimitiveCommonPhysicalTanLimit
public import GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
public import GeneralMultibrot.ActualPrimitiveCopyCorridorJetAtlasWeakLimitCommonFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveBanachSlice GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveCopyCorridorRoomAtlas
open GeneralMultibrot.ActualPrimitiveCopyCorridorJetFits
open GeneralMultibrot.ActualPrimitiveBoundaryScalarChartPacket
open GeneralMultibrot.ActualPrimitiveRobustReverseBoundaryGood
open GeneralMultibrot.ActualPrimitiveBoundaryScalarRobustTransversality
open GeneralMultibrot.ActualPrimitiveTinyClassOppositeScalarUnit
open GeneralMultibrot.ActualPrimitiveRecoveredFramePhysicalScalarRatio
open GeneralMultibrot.ActualPrimitiveCommonPhysicalTanLimit
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveActualJetChartPhysicalDomain
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
namespace GeneralMultibrot.ActualPrimitiveRecoveredPhysicalChartScalarSequence
set_option maxHeartbeats 7000000

theorem actual_recovered_physical_chart_scalar_sequence
    {d:ℕ}(hd:2≤d)(X₁ X₂:JetChart d hd){y:ℂ}(hy:y∈frontier (multibrotSet d))
    (hy0:y≠0)(hy₁:X₁.a=y)(hy₂:X₂.a=y)
    {Δ ξ:ℝ}(D₁:RobustReverseBoundaryScalarDatum X₁.toCopyCorridorRoomChart Δ ξ)
    (D₂:RobustReverseBoundaryScalarDatum X₂.toCopyCorridorRoomChart Δ ξ)
    {G P:ℂ→ℂ}(M:Frame d P)
    {Up:Set ℂ}(hUp:IsOpen Up)
    (hW₂:closure X₂.model.W⊆Up)(hMU:closure M.U⊆Up)
    (hKQ₁:fill M⊆X₁.model.Q)(hKQ₂:fill M⊆X₂.model.Q)
    (J:ℂ≃ₜℂ)(β:BeltramiCoeff)(hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hMap:J ''fill M=filledJuliaSet d y)(hAE:∀ᵐ z:ℂ,z∈fill M→DifferentiableAt ℂ J z)
    {O:Set ℂ}(hO:IsOpen O)(hKO:fill M⊆O)(hOM:O⊆M.U)
    (hConj:∀z∈O,J (P z)=criticalIter d y (J z))
    {r₀ ρ₀ s b₀ M₀:ℝ}(hr₀:0<r₀)(hr₀1:r₀<1)
    (hρ0:0≤ρ₀)(hρr:ρ₀<r₀^d)(hs0:(1:ℝ)/2<s)(hs1:s<1)(hsρ:ρ₀<s^d)
    (hb₀:0<b₀)(hM₀:0<M₀)
    (hBound:∀z∈closure M.U,‖M.target.ψ z‖≤ρ₀)
    (hSource:b₀≤‖deriv M.source.φ 0‖)
    (hTarget:∀α∈closedBall (0:ℂ) (1/2),‖deriv M.target.φ α‖≤M₀)
    (hUniform:∀{F:ℂ→ℂ}(N:Frame d F)(hZero:(0:ℂ)∈fill N)
      (hCut:∀z∈closure N.U,‖N.target.ψ z‖≤(1+ρ₀/s^d)/2)
      (hRat:‖deriv N.target.φ 0‖≤(4*M₀/b₀)*‖deriv N.source.φ 0‖)
      (J₀:ℂ≃ₜℂ)(β₀:BeltramiCoeff)(hJ₀:IsQCAnalytic J₀ β₀)(hJ₀0:J₀ 0=0)
      (hJ₀Img:J₀ ''fill N=filledJuliaSet d y)
      {O:Set ℂ}(hO:IsOpen O)(hKO:fill N⊆O)
      (hConj₀:∀z∈O,J₀ (F z)=criticalIter d y (J₀ z))
      (hAE₀:∀ᵐ z:ℂ,z∈fill N→DifferentiableAt ℂ J₀ z),
      ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧β.K≤Δ∧J 0=0∧
        J ''fill N=filledJuliaSet d y∧
        (∀ᵐ z:ℂ,z∈fill N→DifferentiableAt ℂ J z)∧
        (∀z,greenPotential d y (J z)<ξ→J (F z)=criticalIter d y (J z)))
    (l:Ultrafilter ℕ)(hl:(l:Filter ℕ)≤atTop)
    {n:ℕ→ℕ}{σ c:ℕ→ℂ}(hσ:∀j,(σ j)^(d-1)=(d:ℂ)^(n j))
    (hScale:∀ᶠ j in l,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
    (hConvG:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) G l X₁.Up)
    (hConvP:TendstoLocallyUniformlyOn (fun j=>actualReturn d (n j) (σ j) (c j)) P l Up)
    (hCloseG:∀z∈closure X₁.model.W,dist (G z) (X₁.G z)≤X₁.model.R)
    (hCloseP:∀z∈closure X₂.model.W,dist (P z) (X₂.G z)≤X₂.model.R)
    (p₁:Tan d (cap d X₁.a X₁.J.symm D₁.datum.e))
    (hp₁:EqOn (fn p₁) G (closure (cap d X₁.a X₁.J.symm D₁.datum.e)))
    (hZero₁:D₁.datum.Ψ p₁=0)
    (q₁:ℕ→ℂ→Tan d (cap d X₁.a X₁.J.symm D₁.datum.e))
    (q₂:ℕ→ℂ→Tan d (cap d X₂.a X₂.J.symm D₂.datum.e))
    (Ψ₁ Ψ₂:ℕ→ℂ→ℂ)
    (hΨ₁:∀j z,Ψ₁ j z=D₁.datum.Ψ (q₁ j z))
    (hΨ₂:∀j z,Ψ₂ j z=D₂.datum.Ψ (q₂ j z))
    {Good:ℕ→Prop}(hGood:∀ᶠ j in l,Good j)
    (hEq₁:∀j,Good j→∀ᶠ z in 𝓝 (c j),EqOn (fn (q₁ j z)) (actualReturn d (n j) (σ j) z)
      (closure (cap d X₁.a X₁.J.symm D₁.datum.e)))
    (hEq₂:∀j,Good j→∀ᶠ z in 𝓝 (c j),EqOn (fn (q₂ j z)) (actualReturn d (n j) (σ j) z)
      (closure (cap d X₂.a X₂.J.symm D₂.datum.e))):
    ∃κ>0,∃t:ℕ→ℕ,Tendsto t atTop atTop∧∀ᶠ j in atTop,Good (t j)∧
      (∀ᶠ z in 𝓝 (c (t j)),‖Ψ₂ (t j) z‖≤κ*‖Ψ₁ (t j) z‖):=by
  obtain ⟨Z₁,hZ₁,hWZ₁,hZ₁Up,hZ₁c⟩:=exists_open_between_and_isCompact_closure
    X₁.model.Wcompact X₁.Upopen X₁.Wsub
  obtain ⟨Z₂,hZ₂,hWZ₂,hZ₂Up,hZ₂c⟩:=exists_open_between_and_isCompact_closure
    (X₂.model.Wcompact.union M.compact) hUp ((union_subset_iff).2 ⟨hW₂,hMU⟩)
  let X:=Z₁∪Z₂
  have hX:IsOpen X:=hZ₁.union hZ₂
  have hXc:IsCompact (closure X):=by rw[closure_union];exact hZ₁c.union hZ₂c
  have hX0:(0:ℂ)∈X:=Or.inl (hWZ₁ (subset_closure (X₁.model.HW (subset_closure X₁.model.zero))))
  have hW₁:closure X₁.model.W⊆closure X:=hWZ₁.trans (subset_union_left.trans subset_closure)
  have hW₂':closure X₂.model.W⊆closure X:=
    subset_union_left.trans (hWZ₂.trans (subset_union_right.trans subset_closure))
  have hV₁:cap d X₁.a X₁.J.symm D₁.datum.e⊆X:=
    subset_closure.trans (D₁.datum.room.trans (subset_closure.trans (hWZ₁.trans subset_union_left)))
  have hV₂:cap d X₂.a X₂.J.symm D₂.datum.e⊆X:=
    subset_closure.trans (D₂.datum.room.trans (subset_closure.trans (subset_union_left.trans (hWZ₂.trans subset_union_right))))
  have hMC:closure M.U⊆X:=subset_union_right.trans (hWZ₂.trans subset_union_right)
  obtain ⟨t,ht,hGoodT,p,hpG,hpP,q,hq,hEq,hLim⟩:=actual_common_physical_tan_limit hd
    X₁.Upopen hUp hZ₁ hZ₂ hZ₁c hZ₂c hZ₁Up hZ₂Up hX0 l hl hσ hScale hConvG hConvP hGood
  have hClose₁:∀z∈closure X₁.model.W,dist (fn p z) (X₁.G z)≤X₁.model.R:=by
    intro z hz; rw[hpG (subset_closure (hWZ₁ hz))];exact hCloseG z hz
  have hClose₂:∀z∈closure X₂.model.W,dist (fn p z) (X₂.G z)≤X₂.model.R:=by
    intro z hz;rw[hpP (subset_closure (hWZ₂ (Or.inl hz)))];exact hCloseP z hz
  have hNear₁:‖tanRestrict hV₁ p-D₁.datum.p₀‖≤X₁.model.R:=by
    apply tan_dist_le X₁.model.Rpos.le
    intro z hz
    rw[fn_tanRestrict_eq hV₁ p hz,D₁.datum.base hz]
    simpa only[dist_eq_norm] using hClose₁ z (subset_closure (D₁.datum.room hz))
  have hNear₂:‖tanRestrict hV₂ p-D₂.datum.p₀‖≤X₂.model.R:=by
    apply tan_dist_le X₂.model.Rpos.le
    intro z hz
    rw[fn_tanRestrict_eq hV₂ p hz,D₂.datum.base hz]
    simpa only[dist_eq_norm] using hClose₂ z (subset_closure (D₂.datum.room hz))
  have hp₁Op:tanRestrict hV₁ p∈ball D₁.datum.p₀ D₁.rOp:=
    mem_ball.2 (by rw[dist_eq_norm];exact hNear₁.trans_lt D₁.radiusOp)
  have hp₂Op:tanRestrict hV₂ p∈ball D₂.datum.p₀ D₂.rOp:=
    mem_ball.2 (by rw[dist_eq_norm];exact hNear₂.trans_lt D₂.radiusOp)
  have hEq₀:tanRestrict hV₁ p=p₁:=by
    apply Subtype.ext
    ext z
    have h:= (fn_tanRestrict_eq hV₁ p z.2).trans
      ((hpG (subset_closure (hWZ₁ (subset_closure (D₁.datum.room z.2))))).trans (hp₁ z.2).symm)
    rw[fn_of _ z.2,fn_of _ z.2] at h
    exact add_right_cancel h
  have hAna₁:=D₁.datum.analytic _ (ball_subset_ball D₁.rOpLe hp₁Op)
  have hAna₂:=D₂.datum.analytic _ (ball_subset_ball D₂.rOpLe hp₂Op)
  have hD₁:=D₁.transverseAll _ hp₁Op (hXc.isBounded.subset subset_closure) hV₁
  have hD₂:=D₂.transverseAll _ hp₂Op (hXc.isBounded.subset subset_closure) hV₂
  have hPM:EqOn P (fn p) M.U:=fun z hz=>
    (hpP (subset_closure (hWZ₂ (Or.inr (subset_closure hz))))).symm
  obtain ⟨κ,hκ,hRatio⟩:=actual_recovered_frame_physical_scalar_ratio hd hX
    (hXc.isBounded.subset subset_closure) hX0 M hMC hPM hr₀ hr₀1 hρ0 hρr hs0 hs1 hsρ hb₀ hM₀
    hBound hSource hTarget hy hy0 J β hJ hJ0 hMap hAE hO hKO hOM hConj
    X₁.toCopyCorridorRoomChart X₂.toCopyCorridorRoomChart D₁.datum D₂.datum hy₁ hy₂ hKQ₁ hKQ₂
    D₁.reverseLarge D₂.reverseLarge D₁.reverseMargin D₂.reverseMargin hW₁ hW₂' hV₁ hV₂
    hClose₁ hClose₂ hAna₁ hAna₂ hD₁ hD₂  hUniform
    (fun j=>(hq j).continuousAt) hLim
  refine ⟨κ,hκ,t,ht,?_⟩
  filter_upwards[hRatio 1 zero_lt_one] with j hj
  refine ⟨hGoodT j,?_⟩
  filter_upwards[hj.2,hEq j,hEq₁ (t j) (hGoodT j),hEq₂ (t j) (hGoodT j)] with z hz hCommon hOld hNew
  have hOldEq:tanRestrict hV₁ (q j z)=q₁ (t j) z:=by
    apply Subtype.ext
    ext w
    have h:fn (tanRestrict hV₁ (q j z)) w=fn (q₁ (t j) z) w:=by
      rw[fn_tanRestrict_eq hV₁ _ w.2,hCommon (closure_mono hV₁ w.2),hOld w.2]
    rw[fn_of _ w.2,fn_of _ w.2] at h
    exact add_right_cancel h
  have hNewEq:tanRestrict hV₂ (q j z)=q₂ (t j) z:=by
    apply Subtype.ext
    ext w
    have h:fn (tanRestrict hV₂ (q j z)) w=fn (q₂ (t j) z) w:=by
      rw[fn_tanRestrict_eq hV₂ _ w.2,hCommon (closure_mono hV₂ w.2),hNew w.2]
    rw[fn_of _ w.2,fn_of _ w.2] at h
    exact add_right_cancel h
  rwa[hOldEq,hNewEq,←hΨ₁,←hΨ₂] at hz

end GeneralMultibrot.ActualPrimitiveRecoveredPhysicalChartScalarSequence
