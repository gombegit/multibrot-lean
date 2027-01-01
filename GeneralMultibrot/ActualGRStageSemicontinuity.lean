/- The genuine finite marked little fills, including every physical
phase image, are upper semicontinuous on the compact third-copy family
away from the two earlier roots. Derived from the true moving-ray
survivor closed graph and compact projection (not a tuning assumption). -/
module
public import GeneralMultibrot.ActualGRSurvivorClosedGraph
public import GeneralMultibrot.ActualGRFiniteStages
public import GeneralMultibrot.ActualRawPhaseCapture
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualGRSurvivorClosedGraph GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualNarrowPuzzleRegion GeneralMultibrot.ActualRawPhaseCapture
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalRaySectors
namespace GeneralMultibrot.ActualGRStageSemicontinuity
set_option maxHeartbeats 2000000

/-- The true narrow value-return survivor determined by the actual phase pair. -/
def stageValueSurvivor {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}
    (S:Stage hd E a p q)(c:ℂ):Set ℂ:=
  {z|∀j:ℕ,((criticalIter d c)^[(p*q)])^[j] z∈closure (narrowPuzzle hd c (p*q) S.A S.B)}

/-- The true critical-zero little fill is the entire first inverse fiber
of that value-return survivor. -/
def stageZeroSurvivor {d:ℕ}{hd:2≤d}{E:ExteriorData d}{a:ℂ}{p q:ℕ}
    (S:Stage hd E a p q)(c:ℂ):Set ℂ:=(criticalIter d c)⁻¹' stageValueSurvivor S c

theorem actual_stage_zero_survivor_is_littleFill {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){a:ℂ}{p q:ℕ}(S:Stage hd E a p q)
    {c:ℂ}(hc:c∈S.copy)(hne:c≠S.r):
    ∃ L:LittleReturn d c (p*q),
      L.U=connectedComponentIn (((criticalIter d c)^[p*q])⁻¹' L.V) 0∧
      IsPreconnected L.V∧Bornology.IsBounded L.V∧IsPreconnected L.Vᶜ∧
      (∀ z ∈ L.U, ∀ i : ℕ, 0 < i → i < p*q → (criticalIter d c)^[i] z ≠ 0)∧
      (0:ℂ)∈littleFill L∧stageZeroSurvivor S c=littleFill L:=by
  obtain ⟨y,hy,hyR,hyA,hyB,hcS,L,hU,hVc,hVb,hVf,hSkip,h0,hyK,hcK,hCon,hGl,hEq,hRet,hLower⟩:=S.phase hE hc hne
  refine ⟨L,hU,hVc,hVb,hVf,hSkip,h0,?_⟩
  unfold stageZeroSurvivor stageValueSurvivor
  rw [←hEq]
  exact actual_first_phase_fill_full_preimage hd S.pos L hU h0

/-- The entire physical survivor relation has closed graph on any parameter
subspace contained in the genuine open wake and in the true copy. -/
theorem actual_stage_value_survivor_closed_graph {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){a:ℂ}{p q:ℕ}(S:Stage hd E a p q)
    {T:Set ℂ}(hT:T⊆S.copy\{S.r}):
    IsClosed {x:T × ℂ|x.2∈stageValueSurvivor S x.1}:=by
  have hTM:T⊆multibrotSet d:=fun c hc=>(hT hc).1.1
  have hTW:T⊆S.wake:=by
    intro c hc
    rcases (S.copy_in_wake_or_root (hT hc).1).2 with h|h
    · exact h
    · exact False.elim ((hT hc).2 h)
  have hmark(c:T):∃y:ℂ,ExactPeriodicPoint d c y p∧1<‖cycleMultiplier d c y p‖∧
      S.A∈landingAngles d hd c y∧S.B∈landingAngles d hd c y∧
      (∀j:ℕ,landingAngles d hd a (orbitPoint d a S.x j)=landingAngles d hd c (orbitPoint d c y j))∧
      (c:ℂ)∈gapSector hd c y S.A S.B∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),α∉Ioo S.A S.B)∧
      (∀j:ℕ,∀α∈landingAngles d hd c (orbitPoint d c y j),Disjoint
        (actualClosedRay hd c α (orbitPoint d c y j)) (gapSector hd c y S.A S.B)):=S.mark hE (hTM c.2) (hTW c.2)
  choose Y hPer hRep hA hB hEqual hcS hEx hAvoid using hmark
  have hY(c:T):PeriodicPointOfPeriod d c (Y c) (p*q)∧1<‖cycleMultiplier d c (Y c) (p*q)‖:=by
    refine ⟨⟨S.pos,(show IsPeriodicPt (criticalIter d c) p (Y c) from (hPer c).periodic.2).mul_const q⟩,?_⟩
    rw [cycleMultiplier_multiple (hPer c).periodic q,norm_pow]
    exact one_lt_pow₀ (hRep c) (by have:=S.q_ge;omega:q≠0)
  apply isClosed_iff_forall_filter.2
  intro x l hNe hMem hLim
  letI : NeBot l:=hNe
  have hP:Tendsto (Prod.fst:T × ℂ→T) l (𝓝 x.1):=(continuous_fst.tendsto x).mono_left hLim
  have hZ:Tendsto (Prod.snd:T × ℂ→ℂ) l (𝓝 x.2):=(continuous_snd.tendsto x).mono_left hLim
  have hOrbit:∀ᶠ i in l,∀j:ℕ,((criticalIter d (i.1:T))^[p*q])^[j] i.2∈closure (narrowPuzzle hd i.1 (p*q) S.A S.B):=by
    exact Filter.le_principal_iff.1 hMem
  exact actual_narrow_survivor_closed_graph_independent_path hd S.pos hTM S.AB S.B1 S.AP S.BP S.AM hY hA hB x.1
    (hcS x.1) (hEx x.1) (hAvoid x.1) hP hZ hOrbit

theorem actual_stage_zero_survivor_closed_graph {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){a:ℂ}{p q:ℕ}(S:Stage hd E a p q)
    {T:Set ℂ}(hT:T⊆S.copy\{S.r}):
    IsClosed {x:T × ℂ|x.2∈stageZeroSurvivor S x.1}:=by
  have hG:=actual_stage_value_survivor_closed_graph hd E hE S hT
  have hC:Continuous (fun x:T × ℂ=>(x.1,criticalIter d x.1 x.2)):=continuous_fst.prodMk
    ((continuous_orbitPoint_joint d 1).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  exact hG.preimage hC

/-- Compact projection translates a genuine closed graph and uniform
physical bound into upper semicontinuity of every continuous phase map. -/
theorem actual_compact_graph_image_upper {T:Type*}[TopologicalSpace T]
    {K:T→Set ℂ}{F:T × ℂ→ℂ}(hF:Continuous F)
    (hG:IsClosed {x:T × ℂ|x.2∈K x.1}){R:ℝ}(hB:∀c:T,K c⊆closedBall 0 R)
    {O:Set ℂ}(hO:IsOpen O)(c₀:T)(hInc:(fun z=>F (c₀,z)) '' K c₀⊆O):
    ∀ᶠ c in 𝓝 c₀,(fun z=>F (c,z)) '' K c⊆O:=by
  let D:=closedBall (0:ℂ) R
  letI:CompactSpace D:=isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let M:T × D→T × ℂ:=fun x=>(x.1,x.2.val)
  have hM:Continuous M:=continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let Bad:Set (T × D):={x|x.2.val∈K x.1∧F (x.1,x.2.val)∉O}
  have hBad:IsClosed Bad:=(hG.preimage hM).inter (hO.isClosed_compl.preimage (hF.comp hM))
  have hProj:IsClosed (Prod.fst '' Bad):=isClosedMap_fst_of_compactSpace Bad hBad
  have hNot:c₀∉Prod.fst '' Bad:=by
    rintro ⟨⟨c,z⟩,hz,he⟩
    change c=c₀ at he
    subst c
    exact hz.2 (hInc (mem_image_of_mem _ hz.1))
  filter_upwards [hProj.isOpen_compl.mem_nhds hNot] with c hc
  rintro _ ⟨z,hz,rfl⟩
  by_contra h
  exact hc ⟨(c,⟨z,hB c hz⟩),⟨hz,h⟩,rfl⟩

/-- Every true physical phase image of the Stage little filled set is
upper semicontinuous on the earlier-root-free copy family. -/
theorem actual_stage_phase_image_upper {d:ℕ}(hd:2≤d)(E:ExteriorData d)
    (hE:∀c,E.chart c=parameterPhi d hd c){a:ℂ}{p q:ℕ}(S:Stage hd E a p q)
    {T:Set ℂ}(hT:T⊆S.copy\{S.r})(i:ℕ){O:Set ℂ}(hO:IsOpen O)(c₀:T)
    (hInc:(criticalIter d c₀)^[i] '' stageZeroSurvivor S c₀⊆O):
    ∀ᶠ c : T in 𝓝 c₀,(criticalIter d c)^[i] '' stageZeroSurvivor S c⊆O:=by
  let F:T × ℂ→ℂ:=fun x=>orbitPoint d x.1 x.2 i
  have hF:Continuous F:=(continuous_orbitPoint_joint d i).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hG:=actual_stage_zero_survivor_closed_graph hd E hE S hT
  have hBound(c:T):stageZeroSurvivor S c⊆closedBall (0:ℂ) 3:=by
    have hc:((c:ℂ))∈S.copy:=(hT c.2).1
    have hne:(c:ℂ)≠S.r:=fun h=>(hT c.2).2 (mem_singleton_iff.2 h)
    obtain ⟨L,_,_,_,_,_,_,he⟩:=actual_stage_zero_survivor_is_littleFill hd E hE S hc hne
    rw [he]
    have hK:littleFill L⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled S.pos L
      (mem_littleCycle.2 ⟨0,S.pos,z,hz,by simp⟩)
    have hcn:‖(c:ℂ)‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hc.1)
    exact hK.trans ((filledJuliaSet_subset_closedBall hd c).trans (closedBall_subset_closedBall (by linarith)))
  exact actual_compact_graph_image_upper hF hG hBound hO c₀ hInc
end GeneralMultibrot.ActualGRStageSemicontinuity
