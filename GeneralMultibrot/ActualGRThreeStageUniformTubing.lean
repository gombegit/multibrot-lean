/- Actual compact THREE-level family, excluding both earlier roots.
The true critical-zero little fill has a global QC straightening
with uniform dilatation, and its physical collar is contained in
Green<1 and avoids every noncentral younger-phase bush. -/
module
public import GeneralMultibrot.ActualGRLocalControlledReturn
public import GeneralMultibrot.ActualGRMarkTypes
public import GeneralMultibrot.ActualGRSiblingBouquetExclusion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualGRFiniteStages
open GeneralMultibrot.ActualGRMarkTypes GeneralMultibrot.ActualGRSiblingBouquetExclusion
open GeneralMultibrot.ActualGRLocalControlledReturn GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualGRThreeStageUniformTubing
set_option maxHeartbeats 2200000

/-- Actual GR source/target, globally extended controlled QC map,
and the exact central exclusion property at the younger level. -/
structure GRStep (d n m:ℕ)(c:ℂ)(K Knext:Set ℂ)(Δ:ℝ) where
  V₀:Set ℂ
  G:ControlledReturn d n c K V₀ Δ
  green:G.R.L.V⊆{z|greenPotential d c z<3/4}
  exclude:∀ j : ℕ, j < m → j % n ≠ 0 → Disjoint G.R.L.V ((criticalIter d c)^[j] '' Knext)

def GRStep.weaken {d n m:ℕ}{c:ℂ}{K Knext:Set ℂ}{Δ Δ':ℝ}
    (G:GRStep d n m c K Knext Δ)(h:Δ≤Δ'):GRStep d n m c K Knext Δ':=
  ⟨G.V₀,{ G.G with Kbound:=G.G.Kbound.trans h },G.green,G.exclude⟩

/-- The physical fixed reference target can be chosen compactly in
the actual initial Green collar and disjoint every younger sibling
phase. The sibling avoidance persists in a whole relative
neighborhood by true finite-stage upper semicontinuity. -/
theorem actual_local_three_stage_tubing
    {d:ℕ}(hd:2≤d)(E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}{p q s t:ℕ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (D:Stage hd E a ((p*q)*s) t)(c₀:D.copy):
    ∃ Δ≥1,∀ᶠ c:D.copy in 𝓝 c₀,
      Nonempty (GRStep d (p*q) ((p*q)*s) c (stageZeroSurvivor P c) (stageZeroSurvivor C c) Δ):=by
  let X:=D.copy
  let n:=p*q
  let m:=n*s
  let K₀:X→Set ℂ:=fun c=>stageZeroSurvivor P c
  let K₁:X→Set ℂ:=fun c=>stageZeroSurvivor C c
  obtain ⟨hX,_,hEarlier⟩:=actual_third_copy_avoids_both_earlier_roots hd E hE P C D
  have hXP:X⊆P.copy\{P.r}:=fun c hc=>(hEarlier hc).1
  have hXC:X⊆C.copy\{C.r}:=fun c hc=>(hEarlier hc).2
  have hReturns(c:X):∃R:MarkedReturnData d n c,littleFill R.L=K₀ c:=by
    obtain ⟨L,hComp,hCon,hB,hFull,hSkip,h0,hEq⟩:=actual_stage_zero_survivor_is_littleFill hd E hE P
      (hXP c.2).1 (fun he=>(hXP c.2).2 (mem_singleton_iff.2 he))
    exact ⟨⟨L,hComp,hCon,hB,hFull,hSkip,h0⟩,hEq.symm⟩
  obtain ⟨R₀,hK₀⟩:=hReturns c₀
  have hcC:(c₀:ℂ)∈C.copy:=(hXC c₀.2).1
  have hnC:(c₀:ℂ)≠C.r:=fun he=>(hXC c₀.2).2 (mem_singleton_iff.2 he)
  obtain ⟨L₁,hU₁,_,hB₁,hFull₁,hSkip₁,h01,hK₁⟩:=
    actual_stage_zero_survivor_is_littleFill hd E hE C hcC hnC
  have hK₁c:IsCompact (K₁ c₀):=by
    change IsCompact (stageZeroSurvivor C c₀)
    rw [hK₁]
    exact littleFill_isCompact L₁
  let I:Finset ℕ:=(Finset.range m).filter (fun j=>j%n≠0)
  let Bad:Set ℂ:=⋃j∈I,((criticalIter d c₀)^[j]) '' K₁ c₀
  have hBad:IsCompact Bad:=I.isCompact_biUnion (fun j _=>hK₁c.image ((return_continuous d c₀ j)))
  have hDis:Disjoint (K₀ c₀) Bad:=by
    refine disjoint_left.2 ?_
    intro z hz hB
    obtain ⟨j,hj,hz'⟩:=mem_iUnion₂.1 hB
    have hj' := Finset.mem_filter.1 hj
    exact disjoint_left.1 (actual_older_fill_excludes_sibling_younger_phase hd E hE P C hcC hnC
      (Finset.mem_range.1 hj'.1) hj'.2) hz hz'
  let O:Set ℂ:={z|greenPotential d c₀ z<1/2}∩Badᶜ
  have hGo:IsOpen {z|greenPotential d c₀ z<1/2}:=isOpen_lt
    ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hO:IsOpen O:=hGo.inter hBad.isClosed.isOpen_compl
  have hInc:littleFill R₀.L⊆O:=by
    intro z hz
    have hKz: z∈filledJuliaSet d c₀:=littleCycle_subset_filled P.pos R₀.L
      (mem_littleCycle.2 ⟨0,P.pos,z,hz,by simp⟩)
    exact ⟨by change greenPotential d c₀ z<1/2;rw [greenPotential_zero_of_mem_filled hd hKz];norm_num,
      fun hzB=>disjoint_left.1 hDis (hK₀ ▸ hz) hzB⟩
  obtain ⟨R,hRFill,hVcomp,hVinc⟩:=actual_little_return_shrink_into_open hd P.pos R₀ hO hInc
  have hKNear:∀ᶠ c:X in 𝓝 c₀,K₀ c⊆R.L.U:=by
    have hSub:stageZeroSurvivor P c₀⊆R.L.U:=by
      change K₀ c₀⊆R.L.U
      rw [←hK₀,←hRFill]
      exact littleFill_subset_U R.L
    have hEv:=actual_stage_phase_image_upper hd E hE P hXP 0 R.L.Uopen c₀ (by simpa using hSub)
    simpa [K₀] using hEv
  have hGreenNear:∀ᶠ c:X in 𝓝 c₀,∀z∈closure R.L.V,greenPotential d c z<3/4:=by
    apply hVcomp.eventually_forall_of_forall_eventually
    intro z hz
    have hCont:ContinuousAt (fun r:X × ℂ=>greenPotential d r.1 r.2) (c₀,z):=
      ((continuous_greenPotential d hd).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousAt
    exact hCont.eventually (Iio_mem_nhds ((hVinc hz).1.trans (by norm_num)))
  have hEach : ∀ j∈I,∀ᶠ c:X in 𝓝 c₀,((criticalIter d c)^[j]) '' K₁ c⊆(closure R.L.V)ᶜ:=by
    intro j hj
    have hIni:((criticalIter d c₀)^[j]) '' K₁ c₀⊆(closure R.L.V)ᶜ:=by
      intro z hz hzc
      exact (hVinc hzc).2 (mem_iUnion₂.2 ⟨j,hj,hz⟩)
    exact actual_stage_phase_image_upper hd E hE C hXC j isClosed_closure.isOpen_compl c₀ hIni
  have hAll:∀ᶠ c:X in 𝓝 c₀,∀j∈I,((criticalIter d c)^[j]) '' K₁ c⊆(closure R.L.V)ᶜ:=
    (Filter.eventually_all_finite I.finite_toSet).2 hEach
  obtain ⟨Δ,hΔ,hLoc⟩:=actual_local_controlled_return hd P.pos c₀ R K₀ hReturns hKNear
  refine ⟨Δ,hΔ,?_⟩
  filter_upwards [hLoc,hGreenNear,hAll] with c hG hg hx
  obtain ⟨G⟩:=hG
  refine ⟨⟨R.L.V,G,fun z hz=>hg z (subset_closure (G.targetSub hz)),?_⟩⟩
  intro j hj hmod
  have hi:j∈I:=Finset.mem_filter.2 ⟨Finset.mem_range.2 hj,hmod⟩
  exact disjoint_left.2 (fun z hz hz' => hx j hi hz' (subset_closure (G.targetSub hz)))

/-- Genuine uniform distortion over any single complete marked
three-stage copy; the finite-cover argument is in the ACTUAL
compact parameter set, not a formal boundedness assumption. -/
theorem actual_fixed_three_stage_uniform_tubing
    {d:ℕ}(hd:2≤d)(E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a:ℂ}{p q s t:ℕ}(P:Stage hd E a p q)(C:Stage hd E a (p*q) s)
    (D:Stage hd E a ((p*q)*s) t):
    ∃ Δ≥1,∀ c∈D.copy,
      Nonempty (GRStep d (p*q) ((p*q)*s) c (stageZeroSurvivor P c) (stageZeroSurvivor C c) Δ):=by
  let X:=D.copy
  letI : CompactSpace X :=isCompact_iff_compactSpace.1 (D.compact_root hE).1
  have hLoc:=fun c:X=>actual_local_three_stage_tubing hd E hE P C D c
  choose Δ hΔ hEv using hLoc
  let U:X→Set X:=fun c₀=>{c|Nonempty (GRStep d (p*q) ((p*q)*s) c (stageZeroSurvivor P c) (stageZeroSurvivor C c) (Δ c₀))}
  have hN:∀c,U c∈𝓝 c:=hEv
  obtain ⟨I,hI⟩:=CompactSpace.elim_nhds_subcover U hN
  let Δ':ℝ:=1+∑ x∈I,Δ x
  have hΔ':1≤Δ':=by dsimp[Δ'];have h:=Finset.sum_nonneg (s:=I) (f:=Δ) (fun x _=>(show 0≤Δ x from zero_le_one.trans (hΔ x)));linarith
  refine ⟨Δ',hΔ',?_⟩
  intro c hc
  let x:X:=⟨c,hc⟩
  obtain ⟨v,hv,hx⟩:=mem_iUnion₂.1 (show x∈⋃v∈I,U v by rw [hI];exact mem_univ _)
  obtain ⟨G⟩:=hx
  have hB:Δ v≤Δ':=by
    have h:=Finset.single_le_sum (f:=Δ) (fun x _=>(show 0≤Δ x from zero_le_one.trans (hΔ x))) hv
    dsimp[Δ'];linarith
  exact ⟨G.weaken hB⟩
end GeneralMultibrot.ActualGRThreeStageUniformTubing
