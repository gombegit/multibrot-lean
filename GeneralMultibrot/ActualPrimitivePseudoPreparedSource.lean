/- Exact corrected prepared source record for subsequent actual Galois and upper Kahn packing. All chosen finite class, Borel, real metric, and original compact core data retained. Source-only until full dependencies rechecked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredMetrics
public import GeneralMultibrot.ActualPrimitiveGaloisTargetChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal Classical Finset
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitivePseudoProperLiftClasses GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.ActualPrimitivePseudoOriginalCoreComponents GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.ActualPrimitivePseudoLiteralProjection GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly GeneralMultibrot.ActualPrimitiveNormalizedActualFlow
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitivePseudoFullBaseAssembly
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric
namespace GeneralMultibrot.ActualPrimitivePseudoPreparedSource
set_option autoImplicit false
set_option maxHeartbeats 5500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c∘φ)^[N₀]
structure PseudoFixedOuter (M:PseudoMarked d p c φ)(U:Set ℂ) where
  β:NoWanderingDomains.BeltramiCoeff
  qc:NoWanderingDomains.IsQCAnalytic φ β
  openU:IsOpen U
  bounded:IsBounded U
  connected:IsConnected U
  full:IsPreconnected Uᶜ
  inside:∀i,M.B i⊆U

def PseudoFixedOuter.outer {M:PseudoMarked d p c φ}{U:Set ℂ}(Q:PseudoFixedOuter M U):Outer M:=
  ⟨Q.β,Q.qc,U,Q.openU,Q.bounded,Q.connected,Q.full,Q.inside⟩

variable (hd:2≤d){U:Set ℂ}{K:Fin p→Set ℂ}(C:PhysicalHoles U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable {κ Λ w Wout Cerr:ℝ}(A:Arcs p κ w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))

/-- All actual choices that enter the source proof are retained.
The fine physical source atlas always excludes the entire finite
preimage of the actual critical-value set, for later regular lifting. -/
structure PseudoPrepared where
  M:PseudoMarked d p c φ
  O:PseudoFixedOuter M U
  regularOuter:interior (closure U)=U
  preOuter:((criticalIter d c∘φ)^[τ*p])⁻¹'U⊆U
  smoothF:ContDiff ℝ 1 ((criticalIter d c∘φ)^[τ*p])
  Λpos:0<Λ
  Λle:Λ≤κ
  QRder:∀z,((criticalIter d c∘φ)^[τ*p]) z∉actualPseudoValues (criticalIter d c∘φ) (τ*p)→∃E:ℂ≃L[ℝ]ℂ,HasFDerivAt ((criticalIter d c∘φ)^[τ*p]) (E:ℂ→L[ℝ]ℂ) z∧QR Λ (E:ℂ→L[ℝ]ℂ)
  T:ℕ→PseudoMarked d p c φ
  refinement:RefiningPseudoMarks T
  chosen:ℕ
  sameFine:M=T chosen
  fineJordan:∀i,TauCeti.IsJordanDomain (M.B i)
  fineDisj:Pairwise (Disjoint on fun i=>closure (M.B i))
  fineSub:∀i,closure (M.B i)⊆U
  fineCore:∀i:ZMod p,M.K i=K (phase i)
  L:LowSystem H
  r:Option (Fin p)→ℝ
  hr:∀i,0≤r i∧r i<L.k i/2
  hrPos:∀i:Fin p,0<r (some i)
  hrZero:r none=0
  E:trimmed H L (fun _=>0)≃ₜtrimmed H L r
  hV:trimmed H L r=U\⋃i:ZMod p,closure (M.B i)
  hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*I)) '' Icc 0 1
  q₀:ℕ
  e:Fin q₀≃M.level (τ*p)
  Cs:PhysicalHoles (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)
  Ps:Option (Fin q₀)→ℂ→ℂ
  hs:Option (Fin q₀)→ℝ
  Hs:Sys (physicalDomain (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val))
    (physicalF (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)) Ps hs
  Ls:LowSystem Hs
  Es:EndExhaustion (U:=((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (K:=fun i:Fin q₀=>closure (e i).val) Ps hs
  he:physicalDomain (((criticalIter d c∘φ)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)=pseudoSource (d:=d) (c:=c) (φ:=φ) (n:=(τ*p)) (trimmed H L r)
  W:PseudoCertifiedMeasuredData O.outer hd H D e (((criticalIter d c∘φ)^[τ*p]) ⁻¹' actualPseudoValues (criticalIter d c∘φ) (τ*p))
  src:∀s α,literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain s=some α→A.asrc α=ov (ActualPrimitiveWalkBaseData.sourceOf Hs Ls e s)
  tgt:∀s α,literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain s=some α→∃Y,ActualPrimitiveWalkBaseData.targetOf Hs Ls e s=some Y∧ov Y=A.atgt α
  card:∀Y α,{s|ActualPrimitiveWalkBaseData.sourceOf Hs Ls e s=Y∧literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain s=some α}.encard≤(M.actualTower hd).deg d (τ*p) Y
  mass:A.horiz-1≤W.data.μ.real univ
  width:∀i,w/((d:ℝ)*κ)≤A.lw i
  end_metric:∀(Y:M.level (τ*p))(J:Finset A.Arc),(∀α∈J,A.asrc α=ov Y)→
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal ((M.actualTower hd).deg d (τ*p) Y*(A.lw (ov Y)-(∑α∈J,A.X α)+2*#J+2))∧
    ∀ℓ:W.data.Leaf,∀j:Fin ((W.data.W ℓ).n),e ((W.data.W ℓ).src j)=Y→
      (∀α∈J,literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain
        (actualSeg Hs Ls Es e (primaryIndex (τ:=τ) hd e W.data.start) W.data.g W.data.W ℓ j)≠some α)→
      1≤normalizedLen (hd:=hd) (e:=e) (start:=W.data.start) (g:=W.data.g) (W:=W.data.W) ρ ℓ j
  selected_metric:∀s α,literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain s=some α→
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂((ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ)))≤ENNReal.ofReal (A.X α+3)∧
    ∀ℓ:W.data.Leaf,∀j:Fin ((W.data.W ℓ).n),actualSeg Hs Ls Es e (primaryIndex (τ:=τ) hd e W.data.start) W.data.g W.data.W ℓ j=s→
      1≤normalizedLen (hd:=hd) (e:=e) (start:=W.data.start) (g:=W.data.g) (W:=W.data.W) ρ ℓ j
  target_metric:∀α,∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (A.X α+3)∧
      ∀β:J→trimmed H L r,AdmissibleTarget H L r (E:=E) (b α) β→∀f v:ℝ→ℂ,(∀t:J,f t=(β t:ℂ))→
        (∀u∈Ioo (0:ℝ) 1,HasDerivAt f (v u) u)→1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ

variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
namespace PseudoPrepared

def projection : Seg Q.Hs Q.Ls→Option A.Arc:=
  literalProj hd H Q.L Q.r (E:=Q.E) Q.e Q.Hs Q.Ls Q.he A b hneq C.openDomain

/-- Literal physical retained leaf geometry, preserving the true
PseudoCertifiedMeasuredData leaf type and all exact source proper classes. -/
def geometry : ActualLeafGeometry (τ:=τ) (M:=Q.M) hd A:=by
  let W:=Q.W.data
  letI:MeasurableSpace W.Leaf:=W.mLeaf
  letI:IsFiniteMeasure W.μ:=W.finμ
  have hΛ0:ENNReal.ofReal Λ≠0:=(ENNReal.ofReal_pos.2 Q.Λpos).ne'
  let flow:=enlarge (normalize W.flow hΛ0 ENNReal.ofReal_ne_top)
    (show ENNReal.ofReal 1*ENNReal.ofReal Λ≤ENNReal.ofReal κ from by simp only[ENNReal.ofReal_one,one_mul];exact ENNReal.ofReal_le_ofReal Q.Λle)
  exact actual_walk_leaf_geometry hd A Q.Hs Q.Ls Q.Es Q.e W.μ W.noatom W.start W.g W.W Q.projection
    Q.src Q.tgt Q.card W.smooth flow W.pos W.vel Q.end_metric

def base {D₀:ℕ}(hD:d^τ≤D₀):Base p τ D₀ κ w Wout Cerr:=actual_full_base Q.O.outer hd A hD Q.geometry

/-- This Base is genuinely derived from the same atlas, and its
primitive leaf extra uses the checked actual physical densities. -/
theorem actual_extra {D₀:ℕ}(hD:d^τ≤D₀):Nonempty (PrimitiveLeafExtra d (base hd C H D A b hneq Q hD)):=by
  let W:=Q.W.data
  letI:MeasurableSpace W.Leaf:=W.mLeaf
  letI:IsFiniteMeasure W.μ:=W.finμ
  refine ⟨⟨?_,Q.mass,?_,?_⟩⟩
  · exact Q.width
  · intro ℓ Y hY
    obtain ⟨i,hi⟩:=actual_terminal Q.Hs Q.Ls Q.Es Q.e (primaryIndex (τ:=τ) hd Q.e W.start) W.g W.W ℓ Y hY
    exact ⟨i,hi.symm⟩
  · intro s α hSel
    obtain ⟨ρ,hρ,hArea,hTest⟩:=Q.selected_metric s α hSel
    refine ⟨ρ,hρ,(lintegral_mono' (show (ENNReal.ofReal Λ)⁻¹ • (volume:Measure ℂ).restrict (F₀⁻¹'U)≤(ENNReal.ofReal Λ)⁻¹ • volume from by
      rw [Measure.le_iff']
      intro S
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (Measure.le_iff'.mp Measure.restrict_le_self S) (by positivity)) le_rfl).trans hArea,?_⟩
    intro ℓ j hj hEq
    exact actual_normalized_walk_len (hd:=hd) (e:=Q.e) (μ:=W.μ) (start:=W.start) (g:=W.g) (W:=W.W) (hSmooth:=W.smooth)
      (F:=Q.geometry.flow) (hFpos:=W.pos) (hFvel:=W.vel) ℓ ⟨j,hj⟩ ρ hρ (hTest ℓ ⟨j,hj⟩ hEq)
end PseudoPrepared

end GeneralMultibrot.ActualPrimitivePseudoPreparedSource
