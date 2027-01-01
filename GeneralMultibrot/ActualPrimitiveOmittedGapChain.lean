/- Exact omitted retained physical gap tests. Original unbuilt drafts retained with SHA archive. Namespaces and declarations preserved. -/
module
public import GeneralMultibrot.ActualPrimitiveSourceEndIntegration
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
public import GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
public import GeneralMultibrot.ActualPrimitiveTrimmedEndGeometryChain
public import GeneralMultibrot.ActualSmoothSubsegmentLength
public import GeneralMultibrot.PrimitiveQuantitative
@[expose] public section
/- Preserved original source: ActualPrimitiveSourceLowSeeds.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths
namespace GeneralMultibrot.ActualPrimitiveSourceLowSeeds
set_option maxHeartbeats 2500000

/-- A genuine original end's low physical neighborhood with
controlled target lift height, for any positive chosen test bound. -/
theorem actual_source_low_test_neighborhood {X K:Set ℂ}{P T:ℂ→ℂ}{h k:ℝ}
    (A:AF X (𝓝ˢ K) P h)
    (Aonto:∀s>0,∃O∈𝓝ˢ K,O∩X⊆P '' S (min s h))
    (hTm:MapsTo T (S h) (S k))
    (hLow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε)
    {ε:ℝ}(hε:0<ε):
    ∃O:Set ℂ,IsOpen O∧K⊆O∧∀z∈O∩X,∃u∈S h,P u=z∧T u∈S ε:=by
  obtain ⟨δ,hδ,hT⟩:=hLow ε hε
  obtain ⟨W,hW,hIm⟩:=Aonto δ hδ
  obtain ⟨O,hOo,hKO,hOW⟩:=mem_nhdsSet_iff_exists.1 hW
  refine ⟨O,hOo,hKO,?_⟩
  intro z hz
  obtain ⟨u,hu,hP⟩:=hIm ⟨hOW hz.1,hz.2⟩
  have hu':u∈S h:=S_mono (min_le_right _ _) hu
  exact ⟨u,hu',hP,⟨(hTm hu').1,hT u hu' (hu.2.trans_le (min_le_left _ _))⟩⟩

/-- The same original source end's physical neighborhood works for
the finitely many chosen tests. -/
theorem actual_source_all_low_tests {ξ:Type}[Fintype ξ]
    {X K:Set ℂ}{P T:ℂ→ℂ}{h k:ℝ}
    (A:AF X (𝓝ˢ K) P h)
    (Aonto:∀s>0,∃O∈𝓝ˢ K,O∩X⊆P '' S (min s h))
    (hTm:MapsTo T (S h) (S k))
    (hLow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε)
    (ε:ξ→ℝ)(hε:∀j,0<ε j):
    ∃O:Set ℂ,IsOpen O∧K⊆O∧∀j,∀z∈O∩X,∃u∈S h,P u=z∧T u∈S (ε j):=by
  classical
  choose O hOo hKO hAll using fun j=>actual_source_low_test_neighborhood A Aonto hTm hLow (hε j)
  refine ⟨⋂j,O j,isOpen_iInter_of_finite hOo,subset_iInter hKO,?_⟩
  intro j z hz
  exact hAll j z ⟨mem_iInter.1 hz.1 j,hz.2⟩

/-- A completed actual normalized gap whose initial point lies in
the fixed uniform neighborhood yields its genuine source strip seed
at any desired sufficiently early positive time. -/
theorem actual_source_gap_low_seed {X O:Set ℂ}{P T:ℂ→ℂ}{h ε:ℝ}
    (hOo:IsOpen O)
    (hSeeds:∀z∈O∩X,∃u∈S h,P u=z∧T u∈S ε)
    (γ:C(unitInterval,ℂ))(h0:γ 0∈O)
    (hX:∀t:J,γ (toClosed t)∈X)
    {s:ℝ}(hs:0<s):
    ∃t₀:J,(t₀:ℝ)<s∧(t₀:ℝ)<1/4∧∃u₀∈S h,P u₀=γ (toClosed t₀)∧T u₀∈S ε:=by
  have hN:γ ⁻¹' O∈𝓝 (0:unitInterval):=γ.continuous.continuousAt.preimage_mem_nhds (hOo.mem_nhds h0)
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 hN
  let a:ℝ:=min r (min s (1/4))/2
  have ha:0<a:=half_pos (lt_min hr (lt_min hs (by norm_num)))
  have hMin:a<min r (min s (1/4)):=half_lt_self (lt_min hr (lt_min hs (by norm_num)))
  have har:a<r:=hMin.trans_le (min_le_left _ _)
  have has:a<s:=hMin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ha4:a<1/4:=hMin.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let t₀:J:=⟨a,ha,ha4.trans (by norm_num)⟩
  have ht₀:toClosed t₀∈γ ⁻¹' O:=by
    apply hR
    change dist a 0<r
    simpa [Real.dist_eq,abs_of_pos ha] using har
  obtain ⟨u,hu,hP,hT⟩:=hSeeds _ ⟨ht₀,hX t₀⟩
  exact ⟨t₀,has,ha4,u,hu,hP,hT⟩

end GeneralMultibrot.ActualPrimitiveSourceLowSeeds

end

/- Preserved original source: ActualPrimitiveTrimmedGapTails.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitivePhysicalGapPaths
namespace GeneralMultibrot.ActualPrimitiveTrimmedGapTails
set_option maxHeartbeats 3500000

variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (L Lsmall:LowSystem H)(a:Option (Fin p)→ℝ)(ha:∀i,0≤a i∧a i<L.k i/2)
    (haSmall:∀i,a i<Lsmall.k i)(hZero:a none=0)
    (hPos:∀i,0<a (some i))
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)

/-- Physical completed start/finish at a true trimmed boundary. -/
def AtEnd (x:ℂ)(e:Option (Fin p)):Prop:=
  match e with
  |none=>x∉U
  |some _=>∃z:ℂ,z.im=a e∧P e z=x

include ha haSmall hZero hPos hEi Ex in
/-- Any actual path asymptotically approaching such a completed
endpoint has its two prescribed low raw collars and arbitrary
pulled low original collars. This statement uses a neighborhood
filter, so the start and terminal cases have the same proof. -/
theorem actual_trimmed_endpoint_neighborhood (e:Option (Fin p)){x:ℂ}(hx:AtEnd (U:=U) (P:=P) a x e):
    (∃O:Set ℂ,IsOpen O∧x∈O∧∀z:trimmed H L a,(z:ℂ)∈O→(z:ℂ)∈P e '' S (L.k e))∧
    (∃O:Set ℂ,IsOpen O∧x∈O∧∀z:trimmed H L a,(z:ℂ)∈O→(z:ℂ)∈P e '' S (Lsmall.k e))∧
    ∀ε>0,∃O:Set ℂ,IsOpen O∧x∈O∧∀z:trimmed H L a,(z:ℂ)∈O→(E.symm z:ℂ)∈P e '' S ε:=by
  cases e with
  |none=>
    have hx':x∈endBoundary U K none:=hx
    have hRaw:∀s>0,∃O:Set ℂ,IsOpen O∧x∈O∧∀z:trimmed H L a,(z:ℂ)∈O→(z:ℂ)∈P none '' S s:=by
      intro s hs
      obtain ⟨O,hOo,hxO,hLow⟩:=actual_end_neighborhood Ex none hx' hs
      exact ⟨O,hOo,hxO,fun z hz=>hLow ⟨hz,z.2.1⟩⟩
    refine ⟨hRaw _ (L.pos _),hRaw _ (Lsmall.pos _),?_⟩
    intro ε hε
    obtain ⟨O,hOo,hxO,hLow⟩:=hRaw (min ε (L.k none)) (lt_min hε (L.pos _))
    refine ⟨O,hOo,hxO,?_⟩
    intro z hz
    obtain ⟨w,hw,hwP⟩:=hLow z hz
    have hwS:w∈S (L.k none):=S_mono (min_le_right _ _) hw
    have hPull:(E.symm z:ℂ)=P none w:=by
      rw [actual_trim_inverse_formula H L a ha hEi hwS hwP,hZero]
      have he:radialPull 0 (L.k none/2) w.im=w.im:=by simp [radialPull]
      rw [radialLift_fixed he]
    exact ⟨w,S_mono (min_le_left _ _) hw,hPull.symm⟩
  |some i=>
    obtain ⟨z,hz,hzP⟩:=hx
    let e:=some i
    have hRaw(k:ℝ)(hk:a e<k)(hkH:k≤h e):
        ∃O:Set ℂ,IsOpen O∧x∈O∧∀w:trimmed H L a,(w:ℂ)∈O→(w:ℂ)∈P e '' S k:=by
      have hSub:S k⊆S (h e):=S_mono hkH
      have hzS:z∈S k:=by change z.im∈Ioo 0 k;rw [hz];exact ⟨hPos i,hk⟩
      exact ⟨P e '' S k,image_open (H.af e) (isOpen_S _) hSub,⟨z,hzS,hzP⟩,fun w hw=>hw⟩
    have hLa:a e<L.k e:=(ha e).2.trans (half_lt_self (L.pos _))
    have hLh:L.k e≤h e:=(L.half e).trans (half_le_self (H.pos e).le)
    have hSH:Lsmall.k e≤h e:=(Lsmall.half e).trans (half_le_self (H.pos e).le)
    refine ⟨hRaw _ hLa hLh,hRaw _ (haSmall e) hSH,?_⟩
    intro ε hε
    obtain ⟨O,hOo,hO,hLow⟩:=actual_trim_inverse_contour_neighborhood H L a ha hEi e (hPos i) hz hε
    exact ⟨O,hOo,hzP ▸ hO,hLow⟩

end GeneralMultibrot.ActualPrimitiveTrimmedGapTails

end

/- Preserved original source: ActualPrimitiveOmittedGapTest.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitiveTrimmedGapTails GeneralMultibrot.ActualPrimitiveSourceLowSeeds
open GeneralMultibrot.ActualPrimitiveSourceMarkedGapLift GeneralMultibrot.ActualPrimitiveMarkedGapLength
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitiveOmittedGapTest
set_option maxHeartbeats 4200000
local notation "I"=>unitInterval

/-- Continuous actual completed endpoint gives precisely each
prescribed punctured neighborhood for small open-interval times. -/
theorem actual_gap_start_near {g:C(I,ℂ)}{O:Set ℂ}(hOo:IsOpen O)(hg:g 0∈O):
    ∃s>0,∀t:J,(t:ℝ)<s → g (toClosed t)∈O:=by
  have hN:g ⁻¹' O∈𝓝 (0:I):=g.continuous.continuousAt.preimage_mem_nhds (hOo.mem_nhds hg)
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 hN
  refine ⟨r,hr,fun t ht=>hR ?_⟩
  change dist (t:ℝ) 0<r
  simpa [Real.dist_eq,abs_of_pos t.2.1] using ht

theorem actual_gap_finish_near {g:C(I,ℂ)}{O:Set ℂ}(hOo:IsOpen O)(hg:g 1∈O):
    ∃s>0,∀t:J,1-s<(t:ℝ) → g (toClosed t)∈O:=by
  have hN:g ⁻¹' O∈𝓝 (1:I):=g.continuous.continuousAt.preimage_mem_nhds (hOo.mem_nhds hg)
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.1 hN
  refine ⟨r,hr,fun t ht=>hR ?_⟩
  change dist (t:ℝ) 1<r
  rw [Real.dist_eq,abs_of_neg (sub_neg.2 t.2.2)]
  linarith

/-- One actual omitted gap of the physical original source flows.
Its true complete endpoints lie at the two chosen thin contours,
or final untrimmed outer boundary. No abstract unit-length
premise occurs. -/
theorem actual_completed_omitted_gap_length {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (L Lsmall:LowSystem H)(a:Option (Fin p)→ℝ)(ha:∀i,0≤a i∧a i<L.k i/2)
    (haSmall:∀i,a i<Lsmall.k i)(hZero:a none=0)(hPos:∀i,0<a (some i))
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (hY:IsOpen (physicalDomain U K))
    (hCompact:∀C:Set ℂ,IsCompact C→C⊆physicalDomain U K→∀i,Cᶜ∈physicalF U K i)
    {X O:Set ℂ}{P₀ T R F:ℂ→ℂ}{h₀:ℝ}{N₀:Filter ℂ}(A₀:AF X N₀ P₀ h₀)
    (hX:IsOpen X)(hFd:Differentiable ℂ F)
    (e f:Option (Fin p))(Td:DifferentiableOn ℂ T (S h₀))(Tm:MapsTo T (S h₀) (S (h e)))
    (hRT:∀z∈S h₀,R (T z)=z)(hT:∀z∈S h₀,P e (T z)=F (P₀ z))
    {κ:Type}[Fintype κ](b:κ→Arc P h)(l r:κ→ℝ)(hBE:∀i,(b i).e=e)(hJ:∀i,Icc (l i) (r i)⊆(b i).J)
    {δ ε:ℝ}(hδ:0<δ)(hδL:δ≤L.k e)(hδE:δ≤ε*h e)(hε:0<ε)
    (hFar:∀i,∀w∈S (h (b i).e),w.re∈Icc (l i) (r i)→h (b i).e-δ<w.im→(b i).T w∈S (L.k (b i).f))
    (hMiddle:∀i j z w,z∈S (h i)→w∈S (Lsmall.k j)→P i z=P j w→z.im<δ∨h i-δ<z.im)
    {ρ:ℂ→ℝ≥0∞}
    (hMetric:TargetLiftMetricControl P₀ R (h e) ε ((·/(h e)) '' Cm (fun i=> -r i) (fun i=> -l i)) ρ)
    (hOo:IsOpen O)(hSeeds:∀z∈O∩X,∃u∈S h₀,P₀ u=z∧T u∈S (min (ε*h e) (L.k e)))
    (γ:C(I,ℂ))(hγ0:γ 0∈O)(hγ:∀t:J,γ (toClosed t)∈X)
    (β:J→trimmed H L a)(hβ:Continuous β)(hProj:∀t,F (γ (toClosed t))=(β t:ℂ))
    (hEnd0:AtEnd (U:=U) (P:=P) a (F (γ 0)) e)(hEnd1:AtEnd (U:=U) (P:=P) a (F (γ 1)) f)
    (hNon:¬PTriv (pulledPath H L a (E:=E) β))
    (hNoSel:∀i,¬∃B:MarkedPath (Y:=physicalDomain U K) (b i),B.path=pulledPath H L a (E:=E) β)
    {g v:ℝ→ℂ}(hg:∀t:J,g t=γ (toClosed t))
    (hV:∀t∈Ioo 0 1,HasDerivAt g (v t) t)(hVc:ContinuousOn v (Ioo 0 1)):
    1≤∫⁻u in Ioo (0:ℝ) 1,ρ (g u)*‖v u‖ₑ:=by
  let η:C(I,ℂ):=⟨F∘γ,hFd.continuous.comp γ.continuous⟩
  have hη(t:J):η (toClosed t)=(β t:ℂ):=hProj t
  obtain ⟨hStart,hStartSmall,hStartPull⟩:=actual_trimmed_endpoint_neighborhood H L Lsmall a ha haSmall hZero hPos hEi Ex e hEnd0
  obtain ⟨hFinish,hFinishSmall,hFinishPull⟩:=actual_trimmed_endpoint_neighborhood H L Lsmall a ha haSmall hZero hPos hEi Ex f hEnd1
  obtain ⟨O₁,hO₁,hη₀,hR₁⟩:=hStart
  obtain ⟨s,hs,hσ⟩:=actual_gap_start_near (g:=η) hO₁ hη₀
  have hST:∀t:J,(t:ℝ)<s→(β t:ℂ)∈P e '' S (L.k e):=fun t ht=>hR₁ _ ((hη t) ▸ hσ t ht)
  have hSP:∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S ε:=by
    intro ε hε
    obtain ⟨W,hWo,hη₀,hW⟩:=hStartPull ε hε
    obtain ⟨u,hu,hU⟩:=actual_gap_start_near (g:=η) hWo hη₀
    exact ⟨u,hu,fun t ht=>hW _ ((hη t) ▸ hU t ht)⟩
  obtain ⟨O₂,hO₂,hη₁,hR₂⟩:=hFinish
  obtain ⟨s₂,hs₂,hσ₂⟩:=actual_gap_finish_near (g:=η) hO₂ hη₁
  have hFT:∃s>0,∀t:J,1-s<(t:ℝ)→(β t:ℂ)∈P f '' S (L.k f):=
    ⟨s₂,hs₂,fun t ht=>hR₂ _ ((hη t) ▸ hσ₂ t ht)⟩
  obtain ⟨O₃,hO₃,hη₁',hR₃⟩:=hFinishSmall
  obtain ⟨s₃,hs₃,hσ₃⟩:=actual_gap_finish_near (g:=η) hO₃ hη₁'
  have hFS:∃s>0,∀t:J,1-s<(t:ℝ)→(β t:ℂ)∈P f '' S (Lsmall.k f):=
    ⟨s₃,hs₃,fun t ht=>hR₃ _ ((hη t) ▸ hσ₃ t ht)⟩
  have hFP:∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(pulledPath H L a (E:=E) β t:ℂ)∈P f '' S ε:=by
    intro ε hε
    obtain ⟨W,hWo,hη₁,hW⟩:=hFinishPull ε hε
    obtain ⟨u,hu,hU⟩:=actual_gap_finish_near (g:=η) hWo hη₁
    exact ⟨u,hu,fun t ht=>hW _ ((hη t) ▸ hU t ht)⟩
  obtain ⟨t₀,ht₀,ht₀',u,hu,hPu,hTu⟩:=actual_source_gap_low_seed hOo hSeeds γ hγ0 hγ hs
  let w:C(J,ℂ):=⟨fun t=>γ (toClosed t),γ.continuous.comp toClosed_cont⟩
  obtain ⟨z,t₁,ht₁,hZ,hZP,hZR,hZ0,hZ1,hC⟩:=
    actual_source_based_gap_ends H L Lsmall a ha hEi hY hCompact A₀ hX e f Td Tm hRT hT
      b l r hBE hJ hδ hδL hδE hFar hMiddle w hγ β hβ hProj hNon hNoSel hs hST hSP
      t₀ ht₀ ht₀' u hu hPu (S_mono (min_le_right _ _) hTu) (hTu.2.trans_le (min_le_left _ _)).le
      hFT hFS hFP
  have hPath(t:J):P e (z t)=F (g t):=by rw [hZP,hg,hProj]
  have hPhys(t:J):g t=P₀ (R (z t)):=by rw [hg];exact hZR t
  have hFarC:-(z t₁).re/h e∈((·/(h e)) '' Cm (fun i=> -r i) (fun i=> -l i)):=
    ⟨-(z t₁).re,hC,rfl⟩
  exact actual_source_based_gap_unit_length (H.af e) hFd hε.le hMetric hV hVc z t₀ t₁ ht₁ hZ hPath hPhys hZ0 hZ1 hFarC

end GeneralMultibrot.ActualPrimitiveOmittedGapTest

end

/- Preserved original source: ActualPrimitiveGapFlowLength.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualSmoothSubsegmentLength GeneralMultibrot.ActualMeasuredVerticalWidth
open GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitiveGapFlowLength
set_option maxHeartbeats 1800000

/-- Reverse affine physical subsegments, with the same metric area
length. The orientation reversal changes no metric length. -/
theorem actual_smooth_reverse_subsegment_length {g:ℝ→ℂ} (gd:DifferentiableOn ℝ g Ipar)
    {p q:ℝ} (hp:0≤p) (hpq:p<q) (hq:q≤1)
    {ρ:ℂ→ℝ≥0∞} (hρ:Measurable ρ):
    ∃sd:DifferentiableOn ℝ (fun t:ℝ=>g (q+t*(p-q))) Ipar,
      length (smoothCurve (fun t:ℝ=>g (q+t*(p-q))) sd.continuousOn) ρ=∫⁻t in Ioo p q,‖deriv g t‖ₑ*ρ (g t):=by
  let a:=p-q
  have ha:a<0:=sub_neg.mpr hpq
  let τ:ℝ→ℝ:=fun t=>q+t*a
  have hImg:τ '' Ipar=Ioo p q:=by
    ext y;constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨by nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hpq)],by nlinarith [mul_pos ht.1 (sub_pos.mpr hpq)]⟩
    · intro hy
      let t:=(q-y)/(q-p)
      have ht:t∈Ipar:=⟨div_pos (sub_pos.mpr hy.2) (sub_pos.mpr hpq),(div_lt_one (sub_pos.mpr hpq)).2 (by linarith [hy.1])⟩
      refine ⟨t,ht,?_⟩
      dsimp [t,τ,a]
      field_simp [sub_ne_zero.mpr hpq.ne'];ring
  have hMaps:MapsTo τ Ipar Ipar:=by
    intro t ht
    have hMem:τ t∈Ioo p q:=hImg ▸ mem_image_of_mem τ ht
    exact ⟨hp.trans_lt hMem.1,hMem.2.trans_le hq⟩
  have τd:Differentiable ℝ τ:=by unfold τ;fun_prop
  have sd:DifferentiableOn ℝ (g∘τ) Ipar:=gd.comp τd.differentiableOn hMaps
  refine ⟨sd,?_⟩
  change length (smoothCurve (g∘τ) sd.continuousOn) ρ=∫⁻t in Ioo p q,‖deriv g t‖ₑ*ρ (g t)
  rw [actual_smooth_length_integral sd hρ]
  have hτder(t:ℝ):HasDerivAt τ a t:=by
    convert (hasDerivAt_const t q).add ((hasDerivAt_id' t).mul_const a) using 1
    <;> first | rfl | simp [Pi.add_apply]
  have hComp(t:ℝ)(ht:t∈Ipar):deriv (g∘τ) t=a•deriv g (τ t):=
    ((gd.differentiableAt (isOpen_Ioo.mem_nhds (hMaps ht))).hasDerivAt.scomp t (hτder t)).deriv
  have hInj:InjOn τ Ipar:=by
    intro x hx y hy he
    change q+x*a=q+y*a at he
    exact mul_right_cancel₀ ha.ne (add_left_cancel he)
  have hF:∀t∈Ipar,HasFDerivWithinAt τ (ContinuousLinearMap.toSpanSingleton ℝ a) Ipar t:=fun t _=>(hτder t).hasFDerivAt.hasFDerivWithinAt
  have hChange:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume measurableSet_Ioo hF hInj
    (fun t:ℝ=>‖deriv g t‖ₑ*ρ (g t))
  rw [hImg] at hChange
  have hLen:(∫⁻t in Ipar,‖deriv (g∘τ) t‖ₑ*ρ (g (τ t)))=∫⁻t in Ioo p q,‖deriv g t‖ₑ*ρ (g t):=by
    rw [hChange]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    change ‖deriv (g∘τ) t‖ₑ*ρ (g (τ t))=ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ a).det| * (‖deriv g (τ t)‖ₑ*ρ (g (τ t)))
    rw [hComp t ht,ContinuousLinearMap.det_toSpanSingleton,←ofReal_norm,norm_smul,Real.norm_eq_abs,
      ENNReal.ofReal_mul (abs_nonneg a),ofReal_norm,mul_assoc]
  exact hLen


/-- A normalized true gap of the original physical leaf gives its
actual Flow.len bound on the retained piece. No smooth extension to
the excluded endpoints and no change to flow mass is required. -/
theorem actual_normalized_gap_to_flow_length {Λ:Type}[MeasurableSpace Λ]{μ:Measure Λ}{A:Measure ℂ}{κ:ℝ≥0∞}
    (F:Flow μ A κ)(ℓ:Λ){g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {s t:ℝ}(hs:0≤s)(hst:s<t)(ht:t≤1){J:Set ℝ}(hSub:Ioo s t⊆J)
    (hPos:∀u∈Ioo s t,F.pos (ℓ,u)=g u)(hSpeed:∀u∈Ioo s t,F.speed (ℓ,u)=‖deriv g u‖ₑ)
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)
    (hTest:1≤∫⁻u in Ipar,ρ (g (s+u*(t-s)))*‖deriv (fun v:ℝ=>g (s+v*(t-s))) u‖ₑ):
    1≤F.len ρ ℓ J:=by
  obtain ⟨sd,hLen⟩:=actual_smooth_subsegment_length gd hs hst ht hρ
  rw [actual_smooth_length_integral sd hρ] at hLen
  have hOne:1≤∫⁻u in Ioo s t,‖deriv g u‖ₑ*ρ (g u):=by
    rw [←hLen]
    simpa only [mul_comm] using hTest
  calc 1≤∫⁻u in Ioo s t,‖deriv g u‖ₑ*ρ (g u):=hOne
    _=F.len ρ ℓ (Ioo s t):=by
      unfold Flow.len
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      change ‖deriv g u‖ₑ*ρ (g u)=ρ (F.pos (ℓ,u))*F.speed (ℓ,u)
      rw [hPos _ hu,hSpeed _ hu,mul_comm]
    _≤F.len ρ ℓ J:=F.len_mono_set hSub

/-- A normalized true gap of the original physical leaf gives its
actual Flow.len bound on the retained piece. No smooth extension to
the excluded endpoints and no change to flow mass is required. -/
theorem actual_normalized_reverse_gap_to_flow_length {Λ:Type}[MeasurableSpace Λ]{μ:Measure Λ}{A:Measure ℂ}{κ:ℝ≥0∞}
    (F:Flow μ A κ)(ℓ:Λ){g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    {s t:ℝ}(hs:0≤s)(hst:s<t)(ht:t≤1){J:Set ℝ}(hSub:Ioo s t⊆J)
    (hPos:∀u∈Ioo s t,F.pos (ℓ,u)=g u)(hSpeed:∀u∈Ioo s t,F.speed (ℓ,u)=‖deriv g u‖ₑ)
    {ρ:ℂ→ℝ≥0∞}(hρ:Measurable ρ)
    (hTest:1≤∫⁻u in Ipar,ρ (g (t+u*(s-t)))*‖deriv (fun v:ℝ=>g (t+v*(s-t))) u‖ₑ):
    1≤F.len ρ ℓ J:=by
  obtain ⟨sd,hLen⟩:=actual_smooth_reverse_subsegment_length gd hs hst ht hρ
  rw [actual_smooth_length_integral sd hρ] at hLen
  have hOne:1≤∫⁻u in Ioo s t,‖deriv g u‖ₑ*ρ (g u):=by
    rw [←hLen]
    simpa only [mul_comm] using hTest
  calc 1≤∫⁻u in Ioo s t,‖deriv g u‖ₑ*ρ (g u):=hOne
    _=F.len ρ ℓ (Ioo s t):=by
      unfold Flow.len
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro u hu
      change ‖deriv g u‖ₑ*ρ (g u)=ρ (F.pos (ℓ,u))*F.speed (ℓ,u)
      rw [hPos _ hu,hSpeed _ hu,mul_comm]
    _≤F.len ρ ℓ J:=F.len_mono_set hSub

end GeneralMultibrot.ActualPrimitiveGapFlowLength

end
