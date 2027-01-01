/- Consolidated unbuilt actual source-end integration drafts. Namespaces
unchanged; exact original source and SHA256 archived. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
public import GeneralMultibrot.CanonicalActualMarkedSmoothCoordinate
public import GeneralMultibrot.ActualPrimitivePeripheralMetricChain
public import GeneralMultibrot.ActualPrimitiveTrimmedEndGeometryChain
@[expose] public section
noncomputable section

/- Finite simultaneous smoothing of the actual original source
inverse compact cores. Smaller genuine marked contours yield
nested physical inverse disks with exact intersection equal to the
original core; their complete closures eventually lie in ANY chosen
open core neighborhood. This is the true SOURCE low-lift cutoff,
not a target-only height condition. -/
section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualDiskFibers
open GeneralMultibrot.PrimitiveActualMarkedCover GeneralMultibrot.PrimitiveActualBaseMonodromy
open GeneralMultibrot.ActualPrimitiveOriginalCoreComponents GeneralMultibrot.ActualPrimitiveMarkedRefinement GeneralMultibrot.ActualPrimitiveThinLiftCount
namespace GeneralMultibrot.ActualPrimitiveUniformCoreCutoff
set_option maxHeartbeats 4000000

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}(R:RefiningMarks M)(hd:2≤d)
local notation "N₀"=>τ*p
local notation "F"=>(criticalIter d c)^[N₀]

def refinedDisk (Y:(M 0).level N₀)(x:ℂ)(hx:x∈originalCore Y)(m:ℕ): (M m).level N₀:=
  ⟨connectedComponentIn ((M m).pre N₀ (ov Y)) x,⟨ov Y,x,core_mem R m (ov Y) hx.2,rfl⟩⟩

include hd in
/-- The actual nested inverse disks from any given point of the
original compact core converge in the strong upper Hausdorff sense. -/
theorem actual_refined_disk_eventually_inside (Y:(M 0).level N₀)(x:ℂ)(hx:x∈originalCore Y)
    {O:Set ℂ}(hO:IsOpen O)(hKO:originalCore Y⊆O):
    ∃m₀,∀m≥m₀,closure (refinedDisk R Y x hx m).val⊆O:=by
  let j:=ov Y
  let A:ℕ→Set ℂ:=fun m=>closure (refinedDisk R Y x hx m).val
  have hxM(m:ℕ):x∈(M m).pre N₀ j:=core_mem R m j hx.2
  have hC0:(refinedDisk R Y x hx 0).val=Y.val:=by
    obtain ⟨i,z,hz,hY⟩:=Y.property
    have hOv:ov Y=i:=(over_iff hd Y i).2 (by rw [hY];exact actual_marked_iterate_component_onto (M 0) hd N₀ i z hz)
    change connectedComponentIn ((M 0).pre N₀ (ov Y)) x=Y.val
    rw [hOv,hY]
    exact (connectedComponentIn_eq (hY ▸ hx.1)).symm
  have hN(m:ℕ):A (m+1)⊆(refinedDisk R Y x hx m).val:=actual_refinement_closed_component hd (R.refine_closed m) j (hxM (m+1))
  have hNest:Antitone A:=antitone_nat_of_succ_le (fun m=>(hN m).trans subset_closure)
  have hAc(m:ℕ):IsCompact (A m):=((M m).level_geometry hd N₀ (refinedDisk R Y x hx m)).2.1.isCompact_closure
  have hQ:(⋂m,A m)=originalCore Y:=by
    ext z;constructor
    · intro hz
      have hY:z∈Y.val:=hC0 ▸ hN 0 (mem_iInter.1 hz 1)
      have hK:F z∈(M 0).K j:=by
        rw [←R.exact_core j]
        exact mem_iInter.2 fun m=>(show MapsTo F (refinedDisk R Y x hx m).val ((M m).B j) from connectedComponentIn_subset _ _).closure
          (Marked.iterate_proper (c:=c) hd N₀).continuous (mem_iInter.1 hz m)
      exact ⟨hY,hK⟩
    · intro hz;apply mem_iInter.2;intro m
      have hSub:∀i,(M m).B i⊆(M 0).B i:=fun i=>B_antitone R i (Nat.zero_le m)
      have hEq:(refinedDisk R Y x hx 0).val∩(M m).pre N₀ j=(refinedDisk R Y x hx m).val:=
        actual_refinement_component_intersection hd hSub N₀ j (hxM m)
      exact subset_closure (hEq ▸ ⟨hC0.symm ▸ hz.1,core_mem R m j hz.2⟩)
  have hExist:∃m,A m⊆O:=by
    by_contra! hn
    let B:ℕ→Set ℂ:=fun m=>A m\O
    have hBnon(m:ℕ):(B m).Nonempty:=by
      by_contra he
      apply hn m
      intro z hz
      by_contra hnz
      exact he ⟨z,hz,hnz⟩
    have hBc(m:ℕ):IsCompact (B m):=(hAc m).diff hO
    have hBN(m:ℕ):B (m+1)⊆B m:=fun z hz=>⟨hNest (Nat.le_succ m) hz.1,hz.2⟩
    obtain ⟨z,hz⟩:=IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B hBN hBnon (hBc 0) (fun m=>(hBc m).isClosed)
    have hzQ:z∈originalCore Y:=hQ ▸ mem_iInter.2 (fun m=>(mem_iInter.1 hz m).1)
    exact (mem_iInter.1 hz 0).2 (hKO hzQ)
  obtain ⟨m₀,hm₀⟩:=hExist
  exact ⟨m₀,fun m hm=>(hNest hm).trans hm₀⟩

include hd in
/-- Every genuine refined inverse disk is precisely the corresponding
component of the OLD actual disk intersected with the smaller
preimage. The old compact core is contained in the refined component,
so the same core's selected anchor can always be used. -/
theorem actual_refined_disk_has_old_core (m:ℕ)(W:(M m).level N₀):
    ∃Y:(M 0).level N₀,ov Y=ov W∧(∀x (hx:x∈originalCore Y),refinedDisk R Y x hx m=W):=by
  obtain ⟨i,z,hz,hW⟩:=W.property
  have hOv:ov W=i:=(over_iff hd W i).2 (by rw [hW];exact actual_marked_iterate_component_onto (M m) hd N₀ i z hz)
  have hSub:∀j,(M m).B j⊆(M 0).B j:=fun j=>B_antitone R j (Nat.zero_le m)
  let Y:(M 0).level N₀:=⟨connectedComponentIn ((M 0).pre N₀ i) z,⟨i,z,hSub i hz,rfl⟩⟩
  have hYov:ov Y=i:=(over_iff hd Y i).2 (actual_marked_iterate_component_onto (M 0) hd N₀ i z (hSub i hz))
  refine ⟨Y,hYov.trans hOv.symm,?_⟩
  intro x hx
  have hxW:x∈W.val:=by
    have he:=actual_refinement_component_intersection hd hSub N₀ i hz
    rw [hW,←he]
    exact ⟨hx.1,core_mem R m i (hYov ▸ hx.2)⟩
  apply Subtype.ext
  change connectedComponentIn ((M m).pre N₀ (ov Y)) x=W.val
  rw [hYov,hW]
  exact (connectedComponentIn_eq (hW ▸ hxW)).symm

include R hd in
/-- Uniform genuine source cutoff over ALL original finite inverse
disks. No uniform constant in period is asserted or needed: the
physical contours can be chosen after this finite configuration is
fixed. The actual preimage partition has no omitted components. -/
theorem actual_uniform_refined_source_cutoff [Fintype ((M 0).level N₀)]
    (O:(M 0).level N₀→Set ℂ)(hO:∀Y,IsOpen (O Y))(hKO:∀Y,originalCore Y⊆O Y):
    ∃m₀,∀m≥m₀,∀W:(M m).level N₀,∃Y:(M 0).level N₀,ov Y=ov W∧closure W.val⊆O Y:=by
  have hNon(Y:(M 0).level N₀):(originalCore Y).Nonempty:=(actual_original_inverse_core R hd Y).2.2.2.1.nonempty
  choose x hx using hNon
  choose m₀ hm₀ using fun Y:(M 0).level N₀=>actual_refined_disk_eventually_inside R hd Y (x Y) (hx Y) (hO Y) (hKO Y)
  let n:=∑Y,m₀ Y
  refine ⟨n,?_⟩
  intro m hm W
  obtain ⟨Y,hY,hW⟩:=actual_refined_disk_has_old_core R hd m W
  have hn:m₀ Y≤n:=Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ Y)
  exact ⟨Y,hY,(hW (x Y) (hx Y)) ▸ hm₀ Y m (hn.trans hm)⟩

end GeneralMultibrot.ActualPrimitiveUniformCoreCutoff
end

/- Actual local inverse derivative of a prescribed continuous lift
of a genuine C¹ physical curve. The entire arbitrary open time
interval is retained; the lift is not changed by choosing another
branch. This supplies smooth finite normalized strip segments on
literal Flow time intervals without a hidden arclength assumption. -/
section
open Set Filter Topology Complex Function
namespace GeneralMultibrot.ActualPrimitiveSmoothLiftVelocity
set_option maxHeartbeats 1800000

/-- Exact physical inverse velocity and continuity on any actual open
parameter interval, at the existing selected analytic cover lift. -/
theorem actual_selected_lift_velocity {U:Set ℂ}{P:ℂ→ℂ}{J:Set ℝ}{f g v:ℝ→ℂ}
    (hU:IsOpen U)(hJ:IsOpen J)(hP:DifferentiableOn ℂ P U)(hPn:∀z∈U,deriv P z≠0)
    (hV:∀t∈J,HasDerivAt g (v t) t)(hVc:ContinuousOn v J)
    (hFc:ContinuousOn f J)(hFm:MapsTo f J U)(hEq:∀t∈J,P (f t)=g t):
    (∀t∈J,HasDerivAt f (v t/deriv P (f t)) t)∧ContinuousOn (fun t=>v t/deriv P (f t)) J:=by
  have hD:ContinuousOn (fun t=>deriv P (f t)) J:=((hP.analyticOnNhd hU).deriv.continuousOn.comp hFc hFm)
  refine ⟨?_,hVc.div hD (fun t ht=>hPn _ (hFm ht))⟩
  intro t ht
  have hStrict:HasStrictDerivAt P (deriv P (f t)) (f t):=(hP.analyticAt (hU.mem_nhds (hFm ht))).hasStrictDerivAt
  have hn:=hPn _ (hFm ht)
  have hLoc:=hStrict.to_localInverse hn
  rw [hEq t ht] at hLoc
  have hComp:=hLoc.hasDerivAt.scomp t (hV t ht)
  have hInv:=(hStrict.hasStrictFDerivAt_equiv hn).eventually_left_inverse
  have hN:(fun u=>hStrict.localInverse P (deriv P (f t)) (f t) hn (g u))=ᶠ[𝓝 t] f:=by
    filter_upwards [(hFc.continuousAt (hJ.mem_nhds ht)).eventually hInv,hJ.mem_nhds ht] with u hu huJ
    rw [hEq u huJ] at hu
    exact hu
  have hRes:=hComp.congr_of_eventuallyEq hN.symm
  simpa [smul_eq_mul,div_eq_mul_inv] using hRes

end GeneralMultibrot.ActualPrimitiveSmoothLiftVelocity
end

/- Apply the actual original-source annular test to the literal
TARGET strip lift of a smooth physical source curve. The genuine
e-fold inverse-cover relation and the vertical rotation are written
explicitly, so the metric energy and physical velocity refer to the
same source geometry. -/
section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualPrimitivePeripheralMetricCover GeneralMultibrot.ActualPrimitiveSourceEndLength
open GeneralMultibrot.PrimitiveActualEndMetric
namespace GeneralMultibrot.ActualPrimitiveEndMetricPhysicalCoordinate
set_option maxHeartbeats 2500000

/-- One metric on the ORIGINAL source physical plane, with exact
local degree e and the prescribed selected gap area L. Every smooth
physical path with its genuine target universal lift and the finite
low/far endpoint conditions has length at least one. -/
theorem actual_end_metric_for_target_lifts {X:Set ℂ}{N:Filter ℂ}{P T R:ℂ→ℂ}{h k:ℝ}{e:ℕ}
    (A:AF X N P h)(hX:IsOpen X)(hk:0<k)(he:0<e)
    (Td:DifferentiableOn ℂ T (S h))(Rd:DifferentiableOn ℂ R (S k))
    (Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (hRT:∀z∈S h,R (T z)=z)(hTR:∀z∈S k,T (R z)=z)
    (Tp:∀z∈S h,T (z+1)=T z+(e:ℂ))
    {C:Set ℝ}(hPer:∀x:ℝ,∀n:ℤ,infDist (x+(1/k)*(n:ℝ)) C≤1↔infDist x C≤1)
    {L ε:ℝ}(hL:0≤L)(hε:0≤ε)(hε8:ε≤1/8)(hSmall:8*ε*(L+1)≤1)
    (hEnergy:(∫⁻w,(density (1/k) {x|infDist x C≤1} w)^2)≤ENNReal.ofReal L):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻w,ρ w^2)≤ENNReal.ofReal ((e:ℝ)*(L+1))∧
    ∀{s t:ℝ}{ζ ζ' γ v:ℝ→ℂ},s<t→
      (∀u∈Icc s t,HasDerivAt ζ (ζ' u) u)→ContinuousOn ζ' (Icc s t)→
      (∀u∈Icc s t,ζ u∈S k)→(ζ s).im≤ε*k→(1-ε)*k≤(ζ t).im→infDist (-(ζ t).re/k) C≤ε→
      (∀u∈Icc s t,γ u=P (R (ζ u)))→(∀u∈Icc s t,HasDerivAt γ (v u) u)→
      1≤∫⁻u in Ioc s t,ρ (γ u)*‖v u‖ₑ:=by
  have hCov:=actual_source_annular_metric_cover A hX hk (show 0<(e:ℤ) by exact_mod_cast he)
    Td Rd Tm Rm hRT hTR (by simpa using Tp)
  have hCov':GeneralMultibrot.AnnularTurnLift.AnnularStripCover (k/(e:ℝ)) X (fun z=>P (R (I*((e:ℂ)*z)))):=by simpa using hCov
  obtain ⟨ρ,hρ,hρA,hρL⟩:=actual_source_end_metric_lengths hk he hCov' hPer hL hε hε8 hSmall hEnergy
  refine ⟨ρ,hρ,hρA,?_⟩
  intro s t ζ ζ' γ v hst hζ hζc hZm hLo hHi hFar hPhys hV
  let x:ℝ→ℝ:=fun u=>-(ζ u).re/k
  let y:ℝ→ℝ:=fun u=>(ζ u).im/k
  let x':ℝ→ℝ:=fun u=>-(ζ' u).re/k
  let y':ℝ→ℝ:=fun u=>(ζ' u).im/k
  have hx(u:ℝ)(hu:u∈Icc s t):HasDerivAt x (x' u) u:=(reCLM.hasFDerivAt.comp_hasDerivAt u (hζ u hu)).neg.div_const k
  have hy(u:ℝ)(hu:u∈Icc s t):HasDerivAt y (y' u) u:=(imCLM.hasFDerivAt.comp_hasDerivAt u (hζ u hu)).div_const k
  have hxc:ContinuousOn x' (Icc s t):=(continuous_re.comp_continuousOn hζc).neg.div_const k
  have hyc:ContinuousOn y' (Icc s t):=(continuous_im.comp_continuousOn hζc).div_const k
  have hStrip(u:ℝ)(hu:u∈Icc s t):y u∈Ioo 0 1:=⟨div_pos (hZm u hu).1 hk,(div_lt_one hk).2 (hZm u hu).2⟩
  have h0:y s≤ε:=(div_le_iff₀ hk).2 hLo
  have h1:1-ε≤y t:=(le_div_iff₀ hk).2 hHi
  have hMap(u:ℝ)(hu:u∈Icc s t):γ u=(fun z=>P (R (I*((e:ℂ)*z))))
      (((y u:ℂ)+x u*I)/(((e:ℝ)/k:ℝ):ℂ)):=by
    rw [hPhys u hu]
    have hkC:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
    have heC:(e:ℂ)≠0:=by exact_mod_cast he.ne'
    have hZeq:(y u:ℂ)+x u*I=(-I*ζ u)/(k:ℂ):=by
      dsimp [x,y];push_cast
      apply Complex.ext <;> simp [Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.mul_re,Complex.mul_im]
    have hE:I*((e:ℂ)*(((y u:ℂ)+x u*I)/(((e:ℝ)/k:ℝ):ℂ)))=ζ u:=by
      rw [hZeq];push_cast
      field_simp [hkC,heC]
      linear_combination (-ζ u)*I_sq
    exact congrArg (fun z=>P (R z)) hE.symm
  exact hρL hst hx hy hxc hyc hStrip h0 h1 hFar hMap hV

end GeneralMultibrot.ActualPrimitiveEndMetricPhysicalCoordinate
end

/- All end tests and all selected finite arc subsets can use ONE
true physical smoothing. A common small height is chosen only after
the finite family is known, and every prescribed compact ideal
far interval has its actual analytic terminal map low. Together
with true middle-band avoidance this is the exact finite cutoff
needed in the source retained-walk metric. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinSystem
open GeneralMultibrot.ActualPrimitiveTerminalFarCut
namespace GeneralMultibrot.ActualPrimitiveFiniteFarCutoff
set_option maxHeartbeats 2400000

/-- A finite collection of positive physical heights has a common
positive lower threshold, even if the collection is empty. -/
theorem actual_common_positive_height {α:Type}[Fintype α](u:α→ℝ)(hu:∀i,0<u i):∃δ>0,∀i,δ≤u i:=by
  classical
  have hf(S:Finset α):∃δ>0,∀i∈S,δ≤u i:=by
    induction S using Finset.induction_on with
    |empty=>exact ⟨1,one_pos,by simp⟩
    |insert x S hx ih=>
      obtain ⟨δ,hδ,hD⟩:=ih
      refine ⟨min δ (u x),lt_min hδ (hu x),fun i hi=>?_⟩
      rcases Finset.mem_insert.1 hi with rfl|hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hD i hi)
  obtain ⟨δ,hδ,hU⟩:=hf Finset.univ
  exact ⟨δ,hδ,fun i=>hU i (Finset.mem_univ _)⟩

/-- Finite simultaneous far-rectangle and middle-band cutoff.
Each test may involve its own set of selected orientations and
metric trim epsilon. The same actual `Lsmall` works for every
such test and for every original endpoint. -/
theorem actual_finite_uniform_end_cutoffs {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (D:PhysicalHoles U K){P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (E:EndExhaustion (U:=U) (K:=K) P h)
    {ξ:Type}[Fintype ξ](e:ξ→Option (Fin p))(ε:ξ→ℝ)(hε:∀j,0<ε j)
    {κ:ξ→Type}[∀j,Fintype (κ j)](b:∀j,κ j→Arc P h)(l r:∀j,κ j→ℝ)
    (hBE:∀j i,(b j i).e=e j)(hJ:∀j i,Icc (l j i) (r j i)⊆(b j i).J):
    ∃δ:ℝ,0<δ∧(∀i,δ<h i/2∧δ≤L.k i)∧(∀j,δ≤ε j*h (e j))∧
      (∀j i,∀w∈S (h (b j i).e),w.re∈Icc (l j i) (r j i)→h (b j i).e-δ<w.im→
        (b j i).T w∈S (L.k (b j i).f))∧
      ∃Lsmall:LowSystem H,(∀i,Lsmall.k i<δ)∧
      ∀i j z w,z∈S (h i)→w∈S (Lsmall.k j)→P i z=P j w→z.im<δ∨h i-δ<z.im:=by
  classical
  choose far hfar hFar using fun (j:ξ) (i:κ j)=>actual_far_rectangle_low H (b j i) (hJ j i) (L.pos _)
  obtain ⟨δ₁,hδ₁,hD₁⟩:=actual_common_positive_height (fun i:Option (Fin p)=>min (h i/4) (L.k i)) (fun i=>lt_min (div_pos (H.pos _) (by norm_num)) (L.pos _))
  obtain ⟨δ₂,hδ₂,hD₂⟩:=actual_common_positive_height (fun j=>ε j*h (e j)) (fun j=>mul_pos (hε _) (H.pos _))
  obtain ⟨δ₃,hδ₃,hD₃⟩:=actual_common_positive_height (fun j:Sigma κ=>far j.1 j.2) (fun j=>hfar _ _)
  let δ:=min δ₁ (min δ₂ δ₃)
  have hδ:0<δ:=lt_min hδ₁ (lt_min hδ₂ hδ₃)
  have hδA:∀i,δ<h i/2∧δ≤L.k i:=fun i=>⟨((min_le_left _ _).trans ((hD₁ i).trans (min_le_left _ _))).trans_lt (by linarith [H.pos i]),
    (min_le_left _ _).trans ((hD₁ i).trans (min_le_right _ _))⟩
  have hδE:∀j,δ≤ε j*h (e j):=fun j=>((min_le_right _ _).trans (min_le_left _ _)).trans (hD₂ j)
  have hδF:∀j i,δ≤far j i:=fun j i=>((min_le_right _ _).trans (min_le_right _ _)).trans (hD₃ ⟨j,i⟩)
  refine ⟨δ,hδ,hδA,hδE,?_,?_⟩
  · intro j i w hw hx hy
    exact ⟨((b j i).L.m hw).1,hFar j i w hw hx (by linarith [hδF j i])⟩
  · obtain ⟨Lsmall,hS,hSmall⟩:=actual_thin_ends_avoid_all_middle D H E (fun _=>δ) (fun i=>⟨hδ,(hδA i).1⟩)
    exact ⟨Lsmall,hS,hSmall⟩

end GeneralMultibrot.ActualPrimitiveFiniteFarCutoff
end

/- Actual essential unselected gap from its literal source lift.
Anchor the ORIGINAL source universal cover at one genuinely low
point of the refined physical source disk, then use the actual
peripheral polynomial lift T to obtain the whole target strip
path. The terminal exclusion is forced by the actual marked proper
class, not by choosing an unrelated convenient target lift. -/
section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveTrimmedTailSeeds GeneralMultibrot.ActualPrimitiveSelectedFarExclusion
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.RouteArcCount
open GeneralMultibrot.CanonicalPeriodicGapArea
namespace GeneralMultibrot.ActualPrimitiveSourceMarkedGapLift
set_option maxHeartbeats 3500000

/-- The true source gap, projected to its genuine finite trimmed
target path, admits one source-based target lift on the entire open
interval and actual low/far intermediate cut times. For an essential
unselected class the normalized far coordinate belongs to the exact
complement of the reflected compact selected intervals. -/
theorem actual_source_based_gap_ends {ι:Type}[Fintype ι]{Y X:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L Lsmall:LowSystem H)(a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
    (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)
    {P₀ T R F:ℂ→ℂ}{h₀:ℝ}{N₀:Filter ℂ}(A₀:AF X N₀ P₀ h₀)(hX:IsOpen X)
    (e f:ι)(Td:DifferentiableOn ℂ T (S h₀))(Tm:MapsTo T (S h₀) (S (h e)))
    (hRT:∀z∈S h₀,R (T z)=z)(hT:∀z∈S h₀,P e (T z)=F (P₀ z))
    {κ:Type}[Fintype κ](b:κ→Arc P h)(l r:κ→ℝ)(hBE:∀i,(b i).e=e)(hJ:∀i,Icc (l i) (r i)⊆(b i).J)
    {δ ε:ℝ}(hδ:0<δ)(hδL:δ≤L.k e)(hδE:δ≤ε*h e)
    (hFar:∀i,∀w∈S (h (b i).e),w.re∈Icc (l i) (r i)→h (b i).e-δ<w.im→(b i).T w∈S (L.k (b i).f))
    (hMiddle:∀i j z w,z∈S (h i)→w∈S (Lsmall.k j)→P i z=P j w→z.im<δ∨h i-δ<z.im)
    (γ:C(J,ℂ))(hγ:∀t,γ t∈X)(β:J→trimmed H L a)(hβ:Continuous β)
    (hProj:∀t,F (γ t)=(β t:ℂ))
    (hNon:¬PTriv (pulledPath H L a (E:=E) β))
    (hNoSel:∀i,¬∃B:MarkedPath (Y:=Y) (b i),B.path=pulledPath H L a (E:=E) β)
    {s₀:ℝ}(hs₀:0<s₀)(hStartTail:∀t:J,(t:ℝ)<s₀→(β t:ℂ)∈P e '' S (L.k e))
    (hPullStart:∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(pulledPath H L a (E:=E) β t:ℂ)∈P e '' S ε)
    (t₀:J)(ht₀:(t₀:ℝ)<s₀)(ht₀':(t₀:ℝ)<1/4)(u₀:ℂ)(hu₀:u₀∈S h₀)(huP:P₀ u₀=γ t₀)
    (huT:T u₀∈S (L.k e))(huLow:(T u₀).im≤ε*h e)
    (hFinishTail:∃s>0,∀t:J,1-s<(t:ℝ)→(β t:ℂ)∈P f '' S (L.k f))
    (hFinishTiny:∃s>0,∀t:J,1-s<(t:ℝ)→(β t:ℂ)∈P f '' S (Lsmall.k f))
    (hPullFinish:∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(pulledPath H L a (E:=E) β t:ℂ)∈P f '' S ε):
    ∃z:C(J,ℂ),∃t₁:J,(t₀:ℝ)<(t₁:ℝ)∧(∀t,z t∈S (h e))∧
      (∀t,P e (z t)=(β t:ℂ))∧(∀t,γ t=P₀ (R (z t)))∧
      (z t₀).im≤ε*h e∧(1-ε)*h e≤(z t₁).im∧
      -(z t₁).re∈Cm (fun i=> -r i) (fun i=> -l i):=by
  let q:C(J,X):=⟨fun t=>⟨γ t,hγ t⟩,γ.continuous.subtype_mk _⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨G,⟨hG0,hG⟩,_⟩:=A₀.actual_cover hX |>.existsUnique_continuousMap_lifts q t₀ ⟨u₀,hu₀⟩ (Subtype.ext huP)
  let v:C(J,ℂ):=⟨fun t=>G t,G.continuous.subtype_val⟩
  have hv(t:J):v t∈S h₀:=(G t).2
  have hVP(t:J):P₀ (v t)=γ t:=congrArg Subtype.val (congrFun hG t)
  have hV0:v t₀=u₀:=congrArg Subtype.val hG0
  let z:C(J,ℂ):=⟨fun t=>T (v t),Td.continuousOn.comp_continuous v.continuous hv⟩
  have hz(t:J):z t∈S (h e):=Tm (hv t)
  have hZP(t:J):P e (z t)=(β t:ℂ):=by rw [show z t=T (v t) from rfl,hT _ (hv t),hVP,hProj]
  have hPhysical(t:J):γ t=P₀ (R (z t)):=by rw [show z t=T (v t) from rfl,hRT _ (hv t),hVP]
  have hZ0:z t₀=T u₀:=by change T (v t₀)=T u₀;rw [hV0]
  have hStart:=actual_trim_start_from_seed H L a ha hEi β e z hz hZP hs₀ t₀ ht₀ (hZ0.symm ▸ huT) hStartTail hPullStart
  obtain ⟨s,hs,hTail⟩:=hFinishTail
  obtain ⟨q, hq,hTiny⟩:=hFinishTiny
  obtain ⟨t₁,ht₁,ht₁'⟩:=choose_high_time (lt_min hs hq) (show 0<(1:ℝ)/4 by norm_num)
  have hts:1-s<(t₁:ℝ):=by linarith [min_le_left s q]
  have htq:1-q<(t₁:ℝ):=by linarith [min_le_right s q]
  obtain ⟨w,hw,hWP⟩:=hTiny t₁ htq
  have hAlt:=hMiddle e f (z t₁) w (hz _) hw ((hZP _).trans hWP.symm)
  have hExit:=actual_projected_terminal_exclusion H L a ha hEi hY hCompact b l r e f hBE hJ δ hδ hδL hFar
    β hβ z hz hZP hStart hNon hNoSel hs hTail hPullFinish t₁ hts hAlt
  refine ⟨z,t₁,by linarith,hz,hZP,hPhysical,hZ0.symm ▸ huLow,?_,hExit.2⟩
  linarith [hExit.1,hδE]

end GeneralMultibrot.ActualPrimitiveSourceMarkedGapLift
end

/- Endpoint-to-length integration for a genuine source-anchored
projected gap. The actual terminal omitted ideal coordinate and the
actual low starting point are used in one physical metric; the
smooth target lift is obtained from the polynomial projection,
not from an abstract piece-speed assumption. -/
section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSmoothLiftVelocity GeneralMultibrot.CanonicalPeriodicGapArea
namespace GeneralMultibrot.ActualPrimitiveMarkedGapLength
set_option maxHeartbeats 3200000

/-- Exact finite length control already supplied by the checked
physical e-turn metric theorem. Naming its hypothesis once allows
use of the SAME density for every actual gap. -/
def TargetLiftMetricControl (P R:ℂ→ℂ)(k ε:ℝ)(C:Set ℝ)(ρ:ℂ→ℝ≥0∞):Prop:=
    ∀{s t:ℝ}{ζ ζ' γ v:ℝ→ℂ},s<t→
      (∀u∈Icc s t,HasDerivAt ζ (ζ' u) u)→ContinuousOn ζ' (Icc s t)→
      (∀u∈Icc s t,ζ u∈S k)→(ζ s).im≤ε*k→(1-ε)*k≤(ζ t).im→infDist (-(ζ t).re/k) C≤ε→
      (∀u∈Icc s t,γ u=P (R (ζ u)))→(∀u∈Icc s t,HasDerivAt γ (v u) u)→
      1≤∫⁻u in Ioc s t,ρ (γ u)*‖v u‖ₑ

/-- Every genuinely source-anchored omitted class, with the literal
finite low and far points and the exact projected path, has unit
physical metric length over its actual normalized free interval.
This uses only the genuine polynomial derivative along that path. -/
theorem actual_source_based_gap_unit_length {Y:Set ℂ}{N:Filter ℂ}{Q P R F:ℂ→ℂ}{k ε:ℝ}{C:Set ℝ}{ρ:ℂ→ℝ≥0∞}
    (A:AF Y N Q k)(hF:Differentiable ℂ F)(hε:0≤ε)
    (hMetric:TargetLiftMetricControl P R k ε C ρ)
    {g v:ℝ→ℂ}(hV:∀t∈Ioo 0 1,HasDerivAt g (v t) t)(hVc:ContinuousOn v (Ioo 0 1))
    (z:C(J,ℂ))(s t:J)(hst:(s:ℝ)<(t:ℝ))(hZ:∀u,z u∈S k)
    (hPath:∀u:J,Q (z u)=F (g u))(hPhys:∀u:J,g u=P (R (z u)))
    (h0:(z s).im≤ε*k)(h1:(1-ε)*k≤(z t).im)(hC:-(z t).re/k∈C):
    1≤∫⁻u in Ioo (0:ℝ) 1,ρ (g u)*‖v u‖ₑ:=by
  classical
  let ζ:ℝ→ℂ:=fun u=>if hu:u∈J then z ⟨u,hu⟩ else 0
  have hzEq(u:J):ζ (u:ℝ)=z u:=by
    unfold ζ
    rw [dif_pos u.property]
  have hζc:ContinuousOn ζ J:=by
    rw [continuousOn_iff_continuous_restrict]
    convert z.continuous using 1
    funext u;exact hzEq u
  have hζm:MapsTo ζ J (S k):=fun u hu=>(hzEq ⟨u,hu⟩).symm ▸ hZ ⟨u,hu⟩
  have hZP(u:ℝ)(hu:u∈J):Q (ζ u)=F (g u):=by rw [hzEq ⟨u,hu⟩];exact hPath ⟨u,hu⟩
  let w:ℝ→ℂ:=fun u=>v u*deriv F (g u)
  have hW(u:ℝ)(hu:u∈J):HasDerivAt (F∘g) (w u) u:=by
    simpa [w,smul_eq_mul] using (hF (g u)).hasDerivAt.scomp u (hV u hu)
  have hgC:ContinuousOn g J:=fun u hu=>(hV u hu).continuousAt.continuousWithinAt
  have hwc:ContinuousOn w J:=hVc.mul (((hF.differentiableOn.analyticOnNhd isOpen_univ).deriv.continuousOn).comp hgC (mapsTo_univ _ _))
  have hζV:=actual_selected_lift_velocity (isOpen_S _) isOpen_Ioo A.diff A.deriv_ne hW hwc hζc hζm hZP
  have hSub:Icc (s:ℝ) (t:ℝ)⊆J:=fun u hu=>⟨s.2.1.trans_le hu.1,hu.2.trans_lt t.2.2⟩
  have hTest:=hMetric (ζ:=ζ) (ζ':=fun u=>w u/deriv Q (ζ u)) (γ:=g) (v:=v) hst
    (fun u hu=>hζV.1 u (hSub hu)) (hζV.2.mono hSub) (fun u hu=>hζm (hSub hu))
    (by rw [hzEq s];exact h0) (by rw [hzEq t];exact h1)
    (by rw [hzEq t,infDist_zero_of_mem hC];exact hε)
    (fun u hu=>by rw [hzEq ⟨u,hSub hu⟩];exact hPhys ⟨u,hSub hu⟩) (fun u hu=>hV u (hSub hu))
  exact hTest.trans (lintegral_mono_set (fun u hu=>hSub (Ioc_subset_Icc_self hu)))

end GeneralMultibrot.ActualPrimitiveMarkedGapLength
end
