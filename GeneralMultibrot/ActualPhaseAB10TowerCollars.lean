/- Two-sided actual physical funnel collar comparison, uniformly over
ALL (variable-period) tower phases. The first finite level has its
own harmless fixed nearby-complement constant; positive levels use
true sibling diameter comparison. -/
module
public import GeneralMultibrot.ActualPhaseAB10MarkedStripData
public import GeneralMultibrot.ActualB10PhysicalBridgeBundle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualGRAllPhasePeripheralWidth GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 3800000

end GeneralMultibrot.ActualPhaseAB10

namespace GeneralMultibrot.ActualPhaseABoundedMetricTower.Tower
variable {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)

lemma all_width (hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n)):
    (T.h n (T.idx n i))⁻¹≤B:=by
  have H:=actual_PhaseA_all_widths_le_last hd (T.qBound n).1 hc (T.yPeriod n)
    (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1)) (T.cell n) (T.cell (n+1)) (T.nest n) (T.endMark n)
  exact (H i).trans (T.width n)

lemma height_lower (hB:0<B)(hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n)):
    1/B≤T.h n (T.idx n i):=by
  have hh:0<T.h n (T.idx n i):=(T.endMark n i).af.h_pos
  have H:=T.all_width hc n i
  rw[←one_div] at H
  exact (div_le_iff₀ hB).2 (by have H':1≤B*T.h n (T.idx n i):=(div_le_iff₀ hh).1 H;nlinarith)

lemma domain_off (n:ℕ)(i:Fin (T.p n)):
    flowerComplement (p:=T.p n) (q:=T.q n) (T.L (n+1)) 1⊆(T.K n i)ᶜ:=by
  intro z hz hk
  exact hz.2 (mem_iUnion.2 ⟨i,hk⟩)

lemma physical_half_fibers (n:ℕ)(i:Fin (T.p n)):
    ∀z∈S (T.h n (T.idx n i)/2),∀w∈S (T.h n (T.idx n i)/2),
      T.P n (T.idx n i) z=T.P n (T.idx n i) w→∃m:ℤ,w=z+m:=
  fun _ hz _ hw he=>actual_sys_half_fibers (T.sys n) (T.idx n i) hz hw he

/-- Every fixed cutoff below the uniform half-height contains one
uniform ordinary collar, directly via the actual physical energy
bound, in the SAME original funnel map. -/
theorem low_contains_ordinary (hB:0<B)(hc:c∈RepellingInfinite d)
    {s L:ℝ}(hs:0<s)(hsB:s<1/(2*B))(hL0:0≤L)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let a:=1+Real.exp (-(32*π*L^2/s+1))
    ∀n i,roundInside (T.K n i) (T.θ n i) a⊆Lower (T.K n i) (T.P n (T.idx n i)) s:=by
  intro a n i
  have H:=T.flower_geometry hc n i
  have hsH:s<T.h n (T.idx n i)/2:=by
    have HH:=T.height_lower hB hc n i
    have hEq:(1/(2*B):ℝ)=1/B/2:=by ring
    rw[hEq] at hsB
    linarith
  obtain ⟨D,hD,hDe,hSub,_⟩:=actual_sys_uniform_physical_collar (T.sys n) (T.idx n i)
    H.1 H.2.1 H.2.2.1 H.2.2.2 (T.domain_off n i) (T.exterior n i) (T.endMark n i)
    hs hsH hL0 hL
  rw[actual_round_inside_eq (T.exterior n i),←show D=Lower (T.K n i) (T.P n (T.idx n i)) s from hDe]
  exact hSub

/-- A uniform finite upper height for positive levels; the finitely
many original first phase heights may be absorbed in H. -/
theorem exists_all_height_upper (hB:0<B)(hc:c∈RepellingInfinite d)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃H:ℝ,0<H∧∀n i,T.h n (T.idx n i)≤H:=by
  obtain ⟨H,hH,hLaw⟩:=actual_PhaseA_uniform_upper_end_heights (bnd:=b) hd hB hL0 hL
  classical
  let H':=H+∑i:Fin (T.p 0),T.h 0 (T.idx 0 i)
  have hSum:0≤∑i:Fin (T.p 0),T.h 0 (T.idx 0 i):=Finset.sum_nonneg fun i _=>(T.endMark 0 i).af.h_pos.le
  refine ⟨H',by dsimp[H'];linarith,?_⟩
  intro n i
  cases n with
  | zero =>
    exact (Finset.single_le_sum (fun j _=>(T.endMark 0 j).af.h_pos.le)
      (Finset.mem_univ i)).trans (by dsimp[H'];linarith)
  | succ n =>
    have HH:=hLaw (T.qBound n).1 (T.qBound n).2 (T.qBound (n+1)).1 hc (T.yPeriod n)
      (T.L n) (T.L (n+1)) (T.L (n+2)) (T.G n) (T.G (n+1)) (T.G (n+2))
      (T.cell n) (T.cell (n+1)) (T.nest n) (T.yPeriod (n+1)) (T.cell (n+2)) (T.nest (n+1))
      (T.sys n) (T.idx n) (T.idxInj n) (T.exterior n) (T.endMark n) (T.width n)
      (T.sys (n+1)) (T.idx (n+1)) (T.exterior (n+1)) (T.endMark (n+1)) i
    exact HH.trans (by dsimp[H'];linarith)

end GeneralMultibrot.ActualPhaseABoundedMetricTower.Tower

namespace GeneralMultibrot.ActualPhaseAB10

/-- Every genuine parent low funnel has a nearby excluded point of
relative distance bounded uniformly over depth (first-level constant
allowed to depend on the actual first finite state). -/
theorem actual_tower_funnel_near_complement {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R γ)(hc:c∈RepellingInfinite d)(hδ:0<δ):
    ∃C:ℝ,0<C∧∀n i,∃x∈T.K n i,∃w∉M.D n i,dist x w≤C*Metric.diam (T.K n i):=by
  classical
  have H0:∀i:Fin (T.p 0),∃C:ℝ,0≤C∧∃x∈T.K 0 i,∃w∉M.D 0 i,dist x w≤C*Metric.diam (T.K 0 i):=by
    intro i
    have H:=T.flower_geometry hc 0 i
    obtain ⟨x,hx⟩:=H.2.2.2.nonempty
    obtain ⟨r,hSub⟩:=Metric.isBounded_iff_subset_closedBall (0:ℂ) |>.1 (M.jordan 0 i).1.isBounded
    let w:ℂ:=((|r|+1:ℝ):ℂ)
    have hw:w∉M.D 0 i:=by
      intro H
      have H':‖w‖≤r:=mem_closedBall_zero_iff.1 (hSub H)
      dsimp[w] at H'
      rw[Complex.norm_real,Real.norm_of_nonneg (by positivity)] at H'
      linarith [le_abs_self r]
    have hD:=Metric.diam_pos H.2.2.2 H.1.isBounded
    refine ⟨dist x w/Metric.diam (T.K 0 i),by positivity,x,hx,w,hw,?_⟩
    rw[div_mul_cancel₀ _ hD.ne']
  choose C0 hC0 x hx w hw hdist using H0
  let C:=1+1/δ+∑i:Fin (T.p 0),C0 i
  have hCsum:0≤∑i:Fin (T.p 0),C0 i:=Finset.sum_nonneg fun i _=>hC0 i
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro n i
  cases n with
  | zero =>
    have HH:C0 i≤∑j:Fin (T.p 0),C0 j:=Finset.single_le_sum (fun j _=>hC0 j) (Finset.mem_univ i)
    exact ⟨x i,hx i,w i,hw i,(hdist i).trans (mul_le_mul_of_nonneg_right (by dsimp[C];linarith [show 0≤1/δ by positivity]) Metric.diam_nonneg)⟩
  | succ n =>
    obtain ⟨j,k,rfl⟩:=childPhase_surjective_pair (p:=T.p n) (q:=T.q n) i
    let q:=T.q n
    have hq:2≤q:=(T.qBound n).1
    let k₀:Fin q:=⟨0,by omega⟩
    let k₁:Fin q:=⟨1,by omega⟩
    let k':Fin q:=if k=k₀ then k₁ else k₀
    have hk':k'≠k:=by
      dsimp[k'];split_ifs with he
      · rw[he];intro H;have H':=congrArg Fin.val H;change 1=0 at H';omega
      · exact Ne.symm he
    obtain ⟨u,hu⟩:=(T.flower_geometry hc (n+1) (T.child n j k)).2.2.2.nonempty
    obtain ⟨v,hv⟩:=(T.flower_geometry hc (n+1) (T.child n j k')).2.2.2.nonempty
    have hvOff:v∉M.D (n+1) (T.child n j k):=by
      intro h
      have hvD:v∈M.D (n+1) (T.child n j k'):=by rw[(M.jordan _ _).2];exact Or.inl hv
      have hi:T.child n j k≠T.child n j k':=fun he=>hk' ((childPhase_injective j he).symm)
      exact disjoint_left.1 (M.disjoint _ hi) h hvD
    have hD:dist u v≤Metric.diam (T.K n j):=Metric.dist_le_diam_of_mem
      (T.flower_geometry hc n j).1.isBounded (M.nest _ _ _ hu) (M.nest _ _ _ hv)
    refine ⟨u,hu,v,hvOff,?_⟩
    have hn:Metric.diam (T.K n j)≤Metric.diam (T.K (n+1) (T.child n j k))/δ:=
      (le_div_iff₀ hδ).2 (by rw[mul_comm];exact M.diamLower _ _ _)
    exact hD.trans (hn.trans (by
      rw[show Metric.diam (T.K (n+1) (T.child n j k))/δ=1/δ*Metric.diam (T.K (n+1) (T.child n j k)) by ring]
      exact mul_le_mul_of_nonneg_right (by dsimp[C];linarith) Metric.diam_nonneg))


/-- An arbitrarily prescribed small ordinary parent collar contains
one fixed original physical funnel cutoff uniformly in depth. -/
theorem actual_tower_uniform_funnel_thin {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B δ R γ:ℝ}
    (T:Tower hd c b B)(M:Metrics T δ R γ)(hB:0<B)(hc:c∈RepellingInfinite d)(hδ:0<δ)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    {r:ℝ}(hr:1<r):
    ∃s:ℝ,0<s∧s<1/(16*B)∧∀n i,Lower (T.K n i) (T.P n (T.idx n i)) s⊆
      roundInside (T.K n i) (T.θ n i) r:=by
  obtain ⟨C,hC,hNear⟩:=actual_tower_funnel_near_complement T M hc hδ
  let h:=1/(4*B)
  have hh:0<h:=by positivity
  obtain ⟨s,hs,hsh,hThin⟩:=actual_uniform_physical_funnel_thin hh hC hL0 hL hr
  refine ⟨s,hs,by dsimp[h] at hsh;convert hsh using 1 <;> ring,?_⟩
  intro n i
  have hGeo:=T.flower_geometry hc n i
  have hH:=T.height_lower hB hc n i
  have hhH:h<T.h n (T.idx n i)/2:=by
    dsimp[h]
    rw[show (1/(4*B):ℝ)=1/B/4 by ring]
    linarith [show 0<1/B by positivity]
  have hIm:T.P n (T.idx n i) '' S h=M.D n i\T.K n i:=by
    rw[(M.jordan n i).2]
    ext z;constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨Or.inr (mem_image_of_mem _ hu),
        T.domain_off n i ((T.endMark n i).af.maps (S_mono (by linarith) hu))⟩
    · rintro ⟨H,hz⟩
      exact H.resolve_left hz
  obtain ⟨A,hA,hP,hθ⟩:=actual_prescribed_physical_funnel_ring hGeo.1 (T.exterior n i)
    (T.endMark n i) hh (by linarith) (M.jordan n i).1.isOpen hIm
    (fun z hz w hw he=>T.physical_half_fibers n i z (S_mono hhH.le hz) w (S_mono hhH.le hw) he)
  obtain ⟨x,hx,w,hw,hD⟩:=hNear n i
  have hKD:T.K n i⊆M.D n i:=by rw[(M.jordan n i).2];exact subset_union_left
  have H:=hThin (M.jordan n i).1.isOpen (M.jordan n i).1.isBounded hGeo.1 hGeo.2.2.2
    hKD A hA hx hw hD
  simpa[hP,hθ] using H

end GeneralMultibrot.ActualPhaseAB10
