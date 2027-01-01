/- Genuine fine quotient labels and actual local degree budget for corrected finite return. All maps are the literal real corrected map and the same radial trim, no surrogate polynomial. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalBaseFeatures
public import GeneralMultibrot.ActualPrimitivePseudoSegmentLiftCard
public import GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveTrimmedClassLowSystem GeneralMultibrot.ActualPrimitivePseudoSegmentLiftCard
open GeneralMultibrot.ActualPrimitiveTrimmedLowNear GeneralMultibrot.ActualPrimitiveSegmentMarkTransport
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.ActualPrimitivePseudoDiskFibers GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.PrimitivePhysicalCyclicScale
namespace GeneralMultibrot.ActualPrimitivePseudoFineProjectionMarks
set_option maxHeartbeats 4000000
set_option autoImplicit false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{M:PseudoMarked d p c φ}(hd:2≤d)
variable {U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain U K
local notation "F₀"=>(criticalIter d c∘φ)^[(τ*p)]
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L.k e/2)
    (hrPos:∀i:Fin p,0<r (some i))
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)
local notation "V"=>trimmed H L r
local notation "X"=>pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) V
variable (hV:trimmed H L r=U\⋃i:ZMod p,closure (M.B i))
    (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*I)) '' Icc 0 1)
variable {q₀:ℕ}(e:Fin q₀≃M.level (τ*p))
variable {Ps:Option (Fin q₀)→ℂ→ℂ}{hs:Option (Fin q₀)→ℝ}
variable (Hs:Sys (pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) (trimmed H L r))
          (fun j=>j.elim (outerF (((criticalIter d c∘φ)^[(τ*p)]) ⁻¹' U)) (fun i=>𝓝ˢ (closure (e i).val))) Ps hs)
    (Ls:LowSystem Hs)

/-- Same actual trim map and actual corrected iterate, no polynomial surrogate. -/
def pseudo_q (hd:2≤d):X→Y₀:=(originalTrimHomeomorph H L r (E:=E))∘pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) V

theorem pseudo_q_proper (hd:2≤d):IsProperMap (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd):=
    (originalTrimHomeomorph H L r (E:=E)).isProperMap.comp (actual_pseudo_projection_proper hd V)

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
  exact actual_low_projection_of_source_end Hs Ls (PseudoMarked.iterate_proper (c:=c) (φ:=φ) hd (τ*p)).continuous hOo hBO hRaw
    (hMap.closure (PseudoMarked.iterate_proper (c:=c) (φ:=φ) hd (τ*p)).continuous) (fun _ hz=>hz) s rfl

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
    simpa only [Option.map_none] using actual_outer_source_finish Hs Ls (PseudoMarked.iterate_proper (c:=c) (φ:=φ) hd (τ*p))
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
    simpa only [Option.map_some,label,i] using actual_low_projection_of_source_finish Hs Ls (PseudoMarked.iterate_proper (c:=c) (φ:=φ) hd (τ*p)).continuous hOo hBO hRaw
      (hMap.closure (PseudoMarked.iterate_proper (c:=c) (φ:=φ) hd (τ*p)).continuous) (fun _ hz=>hz) s
      (by rw [hEnd];rfl)

variable {A:Type}(b:A→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hY:IsOpen (physicalDomain U K))

include hr hEi hrPos hV hFr Ex in
/-- Selected orientation of every Seg class has the exact physical
start and terminal marks, even for a class not visited by measured
leaves. Applying this to an inner support automatically excludes
an outer terminal end. -/
theorem actual_fine_quotient_marks (s:Seg Hs Ls)(α:A)
    (hSel:proj Hs Ls H L (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd)
      (pseudo_q_proper H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) b hneq hY s=some α):
    (b α).e=some (label e (src Hs Ls s))∧(b α).f=(tgt Hs Ls s).map (label e):=by
  let g:GenuineSegment Hs Ls:=Quotient.out s
  have hg:mk Hs Ls g=s:=Quotient.out_eq s
  rw [←hg] at hSel ⊢
  refine actual_segment_projection_marks Hs Ls H L _ _ b hneq hY g α hSel _ _ ?_ ?_
  · obtain ⟨δ,hδ,hD⟩:=actual_fine_raw_start hd H L r hr hrPos hV hFr e Hs Ls g
    refine ⟨δ,hδ,fun t ht=>?_⟩
    let Q:=pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) V
    change (E.symm (Q (g.path t)):ℂ)∈P (some (label e g.src)) '' S (L.k (some (label e g.src)))
    exact actual_inverse_trim_preserves_low H L r hr hEi _ (Q (g.path t)) (hD t ht)
  · obtain ⟨δ,hδ,hD⟩:=actual_fine_raw_finish hd H L Ex r hr hrPos hV hFr e Hs Ls g
    refine ⟨δ,hδ,fun t ht=>?_⟩
    let Q:=pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) V
    change (E.symm (Q (g.path t)):ℂ)∈P (g.tgt.map (label e)) '' S (L.k (g.tgt.map (label e)))
    exact actual_inverse_trim_preserves_low H L r hr hEi _ (Q (g.path t)) (hD t ht)

variable {M':PseudoMarked d p c φ}{β₀:NoWanderingDomains.BeltramiCoeff}(hQC:NoWanderingDomains.IsQCAnalytic φ β₀)(hSub:∀i:ZMod p,closure (M.B i)⊆M'.B i)
    (hNon:∀i,(M.K i).Nontrivial)
    (hVreg:trimmed H L r⊆(actualPseudoValues (criticalIter d c∘φ) (τ*p))ᶜ)
    (hCompact:∀C:Set (physicalDomain U K),IsCompact C→∀j,(Subtype.val '' C)ᶜ∈physicalF U K j)
    (hLowOld:∀i:ZMod p,P (some (phase i)) '' S (L.k (some (phase i)))⊆M'.B i)
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r e) (L.k e/2)) x)

include hQC hr hEi hrPos hV hFr Ex hSub hNon hVreg hCompact hLowOld hE in
/-- Actual physical lift count for EVERY fine inverse component
and EVERY selected orientation, with no hidden factor from a larger
original contour. The impossible marked-end case has empty class
fiber; otherwise the genuine finite-cover lift count applies. -/
theorem actual_fine_quotient_lift_card (j:Fin q₀)(α:A):
    {s:Seg Hs Ls|src Hs Ls s=j∧
      proj Hs Ls H L (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd)
      (pseudo_q_proper H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd) b hneq hY s=some α}.encard≤
      (M.actualTower hd).deg d (τ*p) (e j):=by
  classical
  let Q:=pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd
  let hQ:=pseudo_q_proper H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (τ:=τ) hd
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
    have hCV:(actualPseudoValues (criticalIter d c∘φ) (τ*p)).Finite:=(Set.finite_Icc 1 (τ*p)).image _
    obtain ⟨y,hy,hReg⟩:=(M.Kconn i).isPreconnected.infinite_of_nontrivial (hNon i) |>.exists_notMem_finite hCV
    have hSrc(s:GenuineSegment Hs Ls)(hs:s.src=j):∃δ>0,∀t:J,(t:ℝ)<δ→
        pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) V (s.path t)∈C (some (phase i)):=by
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
    have hCard:=actual_pseudo_segment_lift_card (M:=M) (M':=M') hd hQC hSub V hVreg Hs Ls H L hY hCompact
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


end GeneralMultibrot.ActualPrimitivePseudoFineProjectionMarks
