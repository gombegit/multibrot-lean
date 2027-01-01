/- Genuine selected corrected fine source Seg class, calibrated by its actual original physical inverse-core sheet. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoSelectedSourceImmersion
public import GeneralMultibrot.ActualPrimitivePseudoSelectedClassMetric
public import GeneralMultibrot.ActualPrimitivePseudoSegmentLiftCard
public import GeneralMultibrot.ActualPrimitiveGapCompressionChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveProperClassEquiv GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses
open GeneralMultibrot.ActualPrimitivePseudoOriginalEndModels GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveRadialJoint GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift GeneralMultibrot.ActualPrimitivePseudoSelectedSourceImmersion
open GeneralMultibrot.ActualPrimitivePseudoSelectedClassMetric GeneralMultibrot.ActualPrimitivePseudoSegmentLiftCard
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
namespace GeneralMultibrot.ActualPrimitivePseudoSelectedSegMetric
set_option autoImplicit false
set_option maxHeartbeats 4200000
variable {d n p:ℕ}{c:ℂ}{φ:ℂ≃ₜℂ}(hd:2≤d){Λ:ℝ}(hΛ:0<Λ)
variable {U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain U K
local notation "F"=> (criticalIter d c∘φ)^[n]
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (C:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L.k e/2)
    (hY:IsOpen (physicalDomain U K))(hC:∀B:Set ℂ,IsCompact B→B⊆physicalDomain U K→∀i,Bᶜ∈physicalF U K i)
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r}
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r e) (L.k e/2)) x)
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)
local notation "V"=>trimmed H L r
local notation "X"=>pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) V
def pseudo_q (hd:2≤d):X→Y₀:=(originalTrimHomeomorph H L r (E:=E))∘pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V

theorem pseudo_q_proper (hd:2≤d):IsProperMap (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd):=
  (originalTrimHomeomorph H L r (E:=E)).isProperMap.comp (actual_pseudo_projection_proper hd V)

variable {D A:Type}{Ns:Option D→Filter ℂ}{Ps:Option D→ℂ→ℂ}{hs:Option D→ℝ}
variable (Hs:Sys (pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=n) (trimmed H L r)) Ns Ps hs)(Ls:LowSystem Hs)
    (b:A→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))

include hΛ C Ex hr hC hE hEi in
theorem actual_pseudo_selected_seg_metric (s:Seg Hs Ls)(α:A)
    (hSel:proj Hs Ls H L (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd)
       (pseudo_q_proper H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd) b hneq hY s=some α)
    (R:Rec (b α)){K₀:Set ℂ}{e₀:ℕ}
    (M:PseudoEndModel (F ⁻¹' Y₀) K₀ (P (b α).e) F (h (b α).e) Λ e₀)
    (O:Set ℂ)(hO:O∈Ns (some (src Hs Ls s)))
    (hSeeds:∀z∈O∩(F ⁻¹' Y₀),∃u∈S M.h,M.P u=z∧M.T u∈S (L.k (b α).e))
    (δ₀ δ₁:ℝ)(h0:r (b α).e<δ₀*h (b α).e)(h1:r (b α).f<δ₁*h (b α).f)
    (hδ:δ₀+δ₁<1)(hCost:2*(δ₀+δ₁)*((b α).wid+1)≤1):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal ((b α).wid+1)∧
      ∀(s':GenuineSegment Hs Ls)(hSame:mk Hs Ls s'=s)(f v:ℝ→ℂ),
        (∀t:J,f t=(s'.path t:ℂ))→(∀t∈Ioo (0:ℝ) 1,HasDerivAt f (v t) t)→
        1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ:=by
  let g:GenuineSegment Hs Ls:=Quotient.out s
  have hg:mk Hs Ls g=s:=Quotient.out_eq s
  have hSrc:g.src=src Hs Ls s:=by rw [←hg,mk_src]
  have hSel':rawProj Hs Ls (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd) b g=some α:=by
    rw [←hg] at hSel;exact hSel
  obtain ⟨B,hB⟩:=(rawProj_some_iff Hs Ls H L
    (pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd) b hneq hY g α).1 hSel'
  let Q:=pseudoProjection (d:=d) (c:=c) (φ:=φ) (n:=n) V
  have hQ:IsProperMap Q:=actual_pseudo_projection_proper hd V
  have hPath:pulledPath H L r (E:=E) (Q∘g.path)=
      pseudo_q H L r (E:=E) (d:=d) (c:=c) (φ:=φ) (n:=n) hd∘g.path:=by funext t;exact Subtype.ext rfl
  obtain ⟨B',hB'⟩:=actual_marked_path_in_class H L C Ex hY (b α) B
    (pulledPath H L r (E:=E) (Q∘g.path)) (by rw [hPath];exact phom_symm hB)
  have hSub:X⊆F ⁻¹' Y₀:=fun z hz=>hz.1
  have hOpen:IsOpen (F ⁻¹' Y₀):=hY.preimage (PseudoMarked.iterate_proper (c:=c) (φ:=φ) hd n).continuous
  have hSeed:∃δ>0,∀t:J,(t:ℝ)<δ→∃u∈S M.h,M.P u=(g.path t:ℂ)∧M.T u∈S (L.k (b α).e):=by
    obtain ⟨ε,hε,hLow⟩:=(Hs.af (some g.src)).low O (hSrc.symm ▸ hO)
    obtain ⟨δ,hδ,hD⟩:=g.start (min ε (hs (some g.src))) (lt_min hε (Hs.pos _))
    refine ⟨δ,hδ,fun t ht=>?_⟩
    obtain ⟨u,hu,hEq⟩:=hD t ht
    have huM:u∈S (hs (some g.src)):=S_mono (min_le_right _ _) hu
    have hMem:(g.path t:ℂ)∈O:=hEq ▸ hLow u huM (hu.2.trans_le (min_le_left _ _))
    exact hSeeds _ ⟨hMem,hSub (g.path t).property⟩
  obtain ⟨G,hG,hGn,hLift⟩:=actual_pseudo_selected_source_immersion H L C Ex r hr hY hC hE hEi hOpen hSub Q hQ
    (fun z=>rfl) (b α) M g.path g.proper B' hB' hSeed
  obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_pseudo_selected_source_class_metric H (b α) R G hG hΛ hGn
    (r (b α).e) (r (b α).f) δ₀ δ₁ h0 h1 hδ hCost g.path hLift
  refine ⟨ρ,hρ,hArea,fun s' hSame f v hf hD=>?_⟩
  have he:mk Hs Ls g=mk Hs Ls s':=hg.trans hSame.symm
  have hHom:PHom g.path s'.path:=Quotient.exact he
  exact hTest s'.path hHom f v hf hD

end GeneralMultibrot.ActualPrimitivePseudoSelectedSegMetric
