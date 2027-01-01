/- Actual fine source labels, finite lift count and simultaneous physical source cutoff/test choices. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalBaseFeatures
public import GeneralMultibrot.ActualPrimitiveSegmentLiftCard
public import GeneralMultibrot.ActualPrimitiveThinSourceHoles
public import GeneralMultibrot.ActualPrimitiveUniformEndChain
public import GeneralMultibrot.ActualPrimitiveAllEndTests
@[expose] public section
/- Exact original draft ActualPrimitiveFineProjectionMarks.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProperLiftClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveTrimmedClassLowSystem GeneralMultibrot.ActualPrimitiveSegmentLiftCard
open GeneralMultibrot.ActualPrimitiveTrimmedLowNear GeneralMultibrot.ActualPrimitiveSegmentMarkTransport
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitiveActualDiskFibers
open GeneralMultibrot.PrimitivePhysicalCyclicScale
namespace GeneralMultibrot.ActualPrimitiveFineProjectionMarks
set_option maxHeartbeats 3500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}(hd:2≤d)
variable {U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain U K
local notation "F₀"=>(criticalIter d c)^[(τ*p)]
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L.k e/2)
    (hrPos:∀i:Fin p,0<r (some i))
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)
local notation "V"=>trimmed H L r
local notation "X"=>physicalSource (d:=d) (c:=c) (n:=(τ*p)) V
variable (hV:trimmed H L r=U\⋃i:ZMod p,closure (M.B i))
    (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*I)) '' Icc 0 1)
variable {q₀:ℕ}(e:Fin q₀≃M.level (τ*p))
variable {Ps:Option (Fin q₀)→ℂ→ℂ}{hs:Option (Fin q₀)→ℝ}
variable (Hs:Sys (physicalSource (d:=d) (c:=c) (n:=(τ*p)) (trimmed H L r))
          (fun j=>j.elim (outerF (((criticalIter d c)^[(τ*p)]) ⁻¹' U)) (fun i=>𝓝ˢ (closure (e i).val))) Ps hs)
    (Ls:LowSystem Hs)

include e in
def label (j:Fin q₀):Fin p:=phase (ov (e j))

include hd hr hrPos hV hFr in
/-- Actual initial source components project into their literal
phase collar, based on the true finite contour. -/
theorem actual_fine_raw_start (s:GenuineSegment Hs Ls):
    ∃δ>0,∀t:J,(t:ℝ)<δ→F₀ (s.path t)∈P (some (label e s.src)) '' S (L.k (some (label e s.src))):=by
  let i:=ov (e s.src)
  have hDis:Disjoint (M.B i) (trimmed H L r):=by
    apply disjoint_left.2
    intro z hz hz'
    rw [hV] at hz'
    exact hz'.2 (mem_iUnion.2 ⟨i,subset_closure hz⟩)
  obtain ⟨O,hOo,hBO,hRaw⟩:=actual_thin_phase_low_neighborhood H L (some (phase i)) (M.Bopen i) hDis
    (hrPos _) ((hr _).2.trans (half_lt_self (L.pos _))) (hFr i)
  have hMap:MapsTo F₀ (e s.src).val (M.B i):=by
    intro z hz
    rw [←(over_iff hd (e s.src) i).1 rfl]
    exact mem_image_of_mem _ hz
  exact actual_low_projection_of_source_end Hs Ls (iterate_holo d c (τ*p)).continuous hOo hBO hRaw
    (hMap.closure (iterate_holo d c (τ*p)).continuous) (fun _ hz=>hz) s rfl

include hd hr hrPos hV hFr Ex in
/-- Same exact true phase at a terminal inner end; the outer end
has its own actual low raw collar by polynomial properness. -/
theorem actual_fine_raw_finish (s:GenuineSegment Hs Ls):
    ∃δ>0,∀t:J,1-δ<(t:ℝ)→F₀ (s.path t)∈P (s.tgt.map (label e)) '' S (L.k (s.tgt.map (label e))):=by
  classical
  cases hEnd:s.tgt with
  |none=>
    obtain ⟨B,hBU,hB,hRaw⟩:=Ex.outer (L.k none) (L.pos none)
    have hRaw':trimmed H L r\B⊆P none '' S (L.k none):=fun z hz=>hRaw ⟨hz.1.1,hz.2⟩
    simpa only [Option.map_none] using actual_outer_source_finish Hs Ls (Marked.iterate_proper (c:=c) hd (τ*p))
      (show MapsTo F₀ X V from fun _ hz=>hz) hB hBU hRaw' s hEnd rfl
  |some j=>
    let i:=ov (e j)
    have hDis:Disjoint (M.B i) V:=by
      apply disjoint_left.2
      intro z hz hz'
      rw [hV] at hz'
      exact hz'.2 (mem_iUnion.2 ⟨i,subset_closure hz⟩)
    obtain ⟨O,hOo,hBO,hRaw⟩:=actual_thin_phase_low_neighborhood H L (some (phase i)) (M.Bopen i) hDis
      (hrPos _) ((hr _).2.trans (half_lt_self (L.pos _))) (hFr i)
    have hMap:MapsTo F₀ (e j).val (M.B i):=by
      intro z hz
      rw [←(over_iff hd (e j) i).1 rfl]
      exact mem_image_of_mem _ hz
    simpa only [Option.map_some,label,i] using actual_low_projection_of_source_finish Hs Ls (iterate_holo d c (τ*p)).continuous hOo hBO hRaw
      (hMap.closure (iterate_holo d c (τ*p)).continuous) (fun _ hz=>hz) s
      (by rw [hEnd];rfl)

variable {A:Type}(b:A→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hY:IsOpen (physicalDomain U K))

include hr hEi hrPos hV hFr Ex in
/-- Selected orientation of every Seg class has the exact physical
start and terminal marks, even for a class not visited by measured
leaves. Applying this to an inner support automatically excludes
an outer terminal end. -/
theorem actual_fine_quotient_marks (s:Seg Hs Ls)(α:A)
    (hSel:proj Hs Ls H L (q H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd)
      (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd) b hneq hY s=some α):
    (b α).e=some (label e (src Hs Ls s))∧(b α).f=(tgt Hs Ls s).map (label e):=by
  let g:GenuineSegment Hs Ls:=Quotient.out s
  have hg:mk Hs Ls g=s:=Quotient.out_eq s
  rw [←hg] at hSel ⊢
  exact actual_projected_seg_labels H L r hr hEi Hs Ls b hneq hd hY g α hSel _ _
    (actual_fine_raw_start hd H L r hr hrPos hV hFr e Hs Ls g)
    (actual_fine_raw_finish hd H L Ex r hr hrPos hV hFr e Hs Ls g)

variable {M':Marked d p c}(hSub:∀i:ZMod p,closure (M.B i)⊆M'.B i)
    (hNon:∀i,(M.K i).Nontrivial)
    (hVreg:trimmed H L r⊆(criticalValueSet d c (τ*p))ᶜ)
    (hCompact:∀C:Set (physicalDomain U K),IsCompact C→∀j,(Subtype.val '' C)ᶜ∈physicalF U K j)
    (hLowOld:∀i:ZMod p,P (some (phase i)) '' S (L.k (some (phase i)))⊆M'.B i)
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r e) (L.k e/2)) x)

include hr hEi hrPos hV hFr Ex hSub hNon hVreg hCompact hLowOld hE in
/-- Actual physical lift count for EVERY fine inverse component
and EVERY selected orientation, with no hidden factor from a larger
original contour. The impossible marked-end case has empty class
fiber; otherwise the genuine finite-cover lift count applies. -/
theorem actual_fine_quotient_lift_card (j:Fin q₀)(α:A):
    {s:Seg Hs Ls|src Hs Ls s=j∧
      proj Hs Ls H L (q H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd)
      (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd) b hneq hY s=some α}.encard≤
      (M.actualTower hd).deg d (τ*p) (e j):=by
  classical
  let Q:=q H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd
  let hQ:=q_proper H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd
  let Z:=e j
  by_cases hMark:(b α).e=some (label e j)
  · obtain ⟨i,x,hx,hZ⟩:=Z.property
    have hi:ov Z=i:=(over_iff hd Z i).2 (by rw [hZ];exact actual_marked_iterate_component_onto M hd (τ*p) i x hx)
    have hEnd:(b α).e=some (phase i):=hMark.trans (by change some (phase (ov Z))=some (phase i);rw [hi])
    let C:=Ocut H L r
    obtain ⟨hOpen,hSep,hK⟩:=actual_trimmed_low_system H L r
    have hCover:((⋃i,C i)ᶜ:Set V)ᶜ⊆⋃i,C i:=by simp
    have hN:(fun j=>j.elim (outerF (F₀ ⁻¹' U)) (fun i=>𝓝ˢ (closure (e i).val))) (some j)=𝓝ˢ (closure (connectedComponentIn (M.pre (τ*p) i) x)):=by
      change 𝓝ˢ (closure Z.val)=_
      rw [hZ]
    have hCV:(criticalValueSet d c (τ*p)).Finite:=(Set.finite_Icc 1 (τ*p)).image _
    obtain ⟨y,hy,hReg⟩:=(M.Kconn i).isPreconnected.infinite_of_nontrivial (hNon i) |>.exists_notMem_finite hCV
    have hSrc(s:GenuineSegment Hs Ls)(hs:s.src=j):∃δ>0,∀t:J,(t:ℝ)<δ→
        physicalProjection (d:=d) (c:=c) (n:=(τ*p)) V (s.path t)∈C (some (phase i)):=by
      obtain ⟨δ,hδ,hD⟩:=actual_fine_raw_start hd H L r hr hrPos hV hFr e Hs Ls s
      refine ⟨δ,hδ,fun t ht=>?_⟩
      have he:=hD t ht
      rw [hs,show label e j=phase i by unfold label;rw [hi]] at he
      exact he
    have hCanon(B:MarkedPath (Y:=Y₀) (b α)):∃δ>0,∀t:J,(t:ℝ)<δ→
        (originalTrimHomeomorph H L r (E:=E)).symm (B.path t)∈C (some (phase i)):=by
      obtain ⟨δ,hδ,hD⟩:=B.start (L.k (b α).e) (L.pos _)
      refine ⟨δ,hδ,fun t ht=>?_⟩
      let z:trimmed H L (fun _=>0):=⟨B.path t,(B.path t).property,fun _ _ hw _=>hw.1⟩
      have hz:(z:ℂ)∈P (b α).e '' S (L.k (b α).e):=
        ⟨B.lift t,⟨(B.maps t).1,hD t ht⟩,B.projects t⟩
      have hh:=actual_forward_trim_low H L r hr hE (b α).e (z:=z) hz
      rw [hEnd] at hh
      exact hh
    have hEold:∀z∈C (some (phase i)),(z:ℂ)∈M'.B i:=fun z hz=>hLowOld i hz
    have hCard:=actual_segment_lift_card (M:=M) (M':=M') hd hSub V hVreg Hs Ls H L hY hCompact
      (originalTrimHomeomorph H L r (E:=E)) b hneq j i x hx hN (M.Ksub i hy) hReg
      C hOpen hSep ((⋃i,C i)ᶜ) hK hCover (some (phase i)) hEold α hSrc hCanon
    have he:(⟨connectedComponentIn (M.pre (τ*p) i) x,⟨i,x,hx,rfl⟩⟩:M.level (τ*p))=Z:=Subtype.ext hZ.symm
    change _≤((M.actualTower hd).deg d (τ*p) Z:ℕ∞)
    rw [←he]
    exact hCard
  · have hEmpty:{s:Seg Hs Ls|src Hs Ls s=j∧proj Hs Ls H L Q hQ b hneq hY s=some α}=∅:=by
      apply eq_empty_iff_forall_notMem.2
      intro s hs
      exact hMark ((actual_fine_quotient_marks hd H L Ex r hr hrPos hEi hV hFr e Hs Ls b hneq hY s α hs.2).1.trans (congrArg (fun j=>some (label e j)) hs.1))
    change {s:Seg Hs Ls|src Hs Ls s=j∧proj Hs Ls H L Q hQ b hneq hY s=some α}.encard≤_
    rw [hEmpty,encard_empty];exact bot_le

end GeneralMultibrot.ActualPrimitiveFineProjectionMarks
end

/- Exact original draft ActualPrimitiveUniformFineSetup.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveOriginalEndModels
open GeneralMultibrot.ActualPrimitiveUniformEndChoices GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
open GeneralMultibrot.ActualPrimitiveAllEndTests GeneralMultibrot.ActualPrimitiveFiniteFarCutoff
open GeneralMultibrot.ActualPrimitiveMarkedGapLength GeneralMultibrot.ActualPrimitiveTrimmedLowNear
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.PrimitiveActualEndMetric
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveThinSystem
namespace GeneralMultibrot.ActualPrimitiveUniformFineSetup
set_option maxHeartbeats 3500000

/-- A single genuine index makes all original positive phase
contour heights smaller than their specified finite thresholds. -/
theorem actual_uniform_contour_below {p:ℕ}(y t:Fin p→ℝ)(hy:∀i,0<y i)(ht:∀i,0<t i)
    (m₀:ℕ):∃m≥m₀,∀i,y i/(m+1:ℝ)<t i:=by
  classical
  let v:Fin p→ℝ:=fun i=>t i/y i
  obtain ⟨ε,hε,hV⟩:=actual_common_positive_height v (fun i=>div_pos (ht i) (hy i))
  obtain ⟨N,hN⟩:=exists_nat_one_div_lt hε
  let m:=max N m₀
  refine ⟨m,le_max_right _ _,fun i=>?_⟩
  have hPos:0<(m+1:ℝ):=by positivity
  have hNPos:0<(N+1:ℝ):=by positivity
  have hInv:(1:ℝ)/(m+1)≤1/(N+1):=one_div_le_one_div_of_le hNPos (by exact_mod_cast Nat.succ_le_succ (le_max_left N m₀))
  have hI:=((hInv.trans_lt hN).trans_le (hV i))
  have h:=mul_lt_mul_of_pos_right hI (hy i)
  dsimp [v] at h
  rw [div_mul_cancel₀ _ (hy i).ne'] at h
  simpa only [one_div,div_eq_mul_inv,one_mul,mul_comm] using h

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:ℕ→Marked d p c}
variable (R:RefiningMarks M)(hd:2≤d)[Fintype ((M 0).level (τ*p))]
variable {U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain U K
local notation "n"=>τ*p
local notation "F₀"=>(criticalIter d c)^[n]
variable (C:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {w Wout Cerr:ℝ}(A:Arcs p 1 w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))
    (hWt:∀α,A.X α=(b α).wid-2)(hB:∀α,(b α).e=some (phase (A.asrc α)))
    (hLw:∀i,A.lw i=1/h (some (phase i)))
variable (DModel:∀Y:(M 0).level (τ*p),
    EndModel (((criticalIter d c)^[τ*p]) ⁻¹' physicalDomain U K) (originalCore Y)
      (P (some (phase (ov Y)))) ((criticalIter d c)^[τ*p]) (h (some (phase (ov Y))))
      (((M 0).actualTower hd).deg d (τ*p) Y))
variable (y:Fin p→ℝ)(hy:∀i,0<y i)

include R C Ex hneq hWt hB hLw hy in
/-- The actual tests and original-source seeds work simultaneously
on one true fine contour, with positive common selected-class
cutoff margin. This packages the exact constants and physical
neighborhood conditions needed by the actual Base geometry. -/
theorem actual_uniform_final_fine_setup:
    ∃L Lsmall:LowSystem H,
    (∀i:Fin p,L.k (some i)<y i)∧
    ∃l r:∀j:EndTest A,j.val.2→ℝ,∃ε:EndTest A→ℝ,∃δ>0,
      (∀i,δ<h i/2∧δ≤L.k i)∧(∀j,δ≤ε j*h (e A j))∧
      (∀j u,Icc (l j u) (r j u)⊆(b u.val).J)∧
      (∀j u,∀z∈S (h (b u.val).e),z.re∈Icc (l j u) (r j u)→h (b u.val).e-δ<z.im→
        (b u.val).T z∈S (L.k (b u.val).f))∧
      (∀i j z v,z∈S (h i)→v∈S (Lsmall.k j)→P i z=P j v→z.im<δ∨h i-δ<z.im)∧
      ∃η:ℝ,0<η∧η+η<1∧(∀α,2*(η+η)*((b α).wid+1)≤1)∧
      ∃O:(M 0).level n→Set ℂ,(∀Y,IsOpen (O Y)∧originalCore Y⊆O Y)∧
      (∀Y j,∀z∈O Y∩(F₀ ⁻¹' Y₀),∃u∈S (DModel Y).h,(DModel Y).P u=z∧
        (DModel Y).T u∈S (min (ε j*h (some (phase (ov Y)))) (L.k (some (phase (ov Y))))))∧
      ∃m:ℕ,0<m∧(∀i:Fin p,y i/(m+1:ℝ)<min (L.k (some i)/2) (min (Lsmall.k (some i)) (η*h (some i))))∧
      ∀W:(M m).level n,∃Y:(M 0).level n,ov Y=ov W∧closure W.val⊆O Y∧
        ((M m).actualTower hd).deg d n W=((M 0).actualTower hd).deg d n Y∧
        ∀j:EndTest A,j.val.1=ov W→
          ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
          (∫⁻z,ρ z^2)≤ENNReal.ofReal (((M m).actualTower hd).deg d n W*(budget A j+1))∧
          TargetLiftMetricControl (DModel Y).P (DModel Y).R (h (some (phase (ov Y)))) (ε j)
            ((·/(h (some (phase (ov Y))))) '' Cm (fun u=> -r j u) (fun u=> -l j u)) ρ:=by
  classical
  let η₀:Option (Fin p)→ℝ:=fun e=>e.elim 1 y
  have hη₀:∀e,0<η₀ e:=by rintro (_|i);exact one_pos;exact hy i
  obtain ⟨L,hL⟩:=actual_low_system_below C H Ex η₀ hη₀
  obtain ⟨l,r,ε,hTest,hLR,hEner,δ,hδ,hδH,hδE,hFar,Lsmall,hSmall,hMid⟩:=
    actual_all_selected_end_tests A C H L Ex b hneq hWt hB hLw
  have hWid(α:A.Arc):0<(b α).wid+1:=by
    obtain ⟨Q⟩:=exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap (b α)
    rw [Q.wid];linarith [Q.q.pos]
  obtain ⟨a,ha,hA⟩:=actual_common_positive_height (fun α:A.Arc=>1/(8*((b α).wid+1))) (fun α=>one_div_pos.mpr (mul_pos (by norm_num) (hWid α)))
  let η:=min a (1:ℝ)/8
  have hη:0<η:=by positivity
  have hη1:η+η<1:=by dsimp [η];linarith [min_le_right a (1:ℝ)]
  have hηCost(α:A.Arc):2*(η+η)*((b α).wid+1)≤1:=by
    have h1:η≤1/(8*((b α).wid+1)):=by
      have h2:min a 1≤a:=min_le_left _ _
      dsimp [η];linarith [hA α]
    have h2:=mul_le_mul_of_nonneg_right h1 (hWid α).le
    have hd0:8*((b α).wid+1)≠0:=mul_ne_zero (by norm_num) (ne_of_gt (hWid α))
    have he:(1/(8*((b α).wid+1)))*((b α).wid+1)=1/8:=by field_simp [ne_of_gt (hWid α)]
    rw [he] at h2
    nlinarith
  obtain ⟨O,hO,hSeeds,m₀,hRef⟩:=actual_uniform_refined_end_choices (τ:=τ) R hd
    (C.openDomain.preimage (iterate_holo d c n).continuous) (H.pos) A DModel (L.k) L.pos l r ε hTest hEner
  let t:Fin p→ℝ:=fun i=>min (L.k (some i)/2) (min (Lsmall.k (some i)) (η*h (some i)))
  have ht:∀i,0<t i:=fun i=>lt_min (half_pos (L.pos _)) (lt_min (Lsmall.pos _) (mul_pos hη (H.pos _)))
  obtain ⟨m,hm,hmSmall⟩:=actual_uniform_contour_below y t hy ht (max m₀ 1)
  refine ⟨L,Lsmall,fun i=>hL (some i),l,r,ε,δ,hδ,hδH,hδE,fun j u=>(hLR j u).2,hFar,hMid,
    η,hη,hη1,hηCost,O,hO,hSeeds,m,by omega,hmSmall,?_⟩
  exact hRef m ((le_max_left m₀ 1).trans hm)
end GeneralMultibrot.ActualPrimitiveUniformFineSetup
end
