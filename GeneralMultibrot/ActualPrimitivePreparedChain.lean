/- Entire actual Galois-ready prepared primitive source and definitional Base. -/
module
public import GeneralMultibrot.ActualPrimitiveBaseSetup
public import GeneralMultibrot.ActualPrimitiveCertifiedMeasuredChain
public import GeneralMultibrot.ActualPrimitiveGaloisTargetChain
public import GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
@[expose] public section
section
/- Exact source draft ActualPrimitivePreparedSource.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal Classical Finset
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveActualBaseMonodromy
open GeneralMultibrot.ActualPrimitiveMeasuredWalkProvider GeneralMultibrot.ActualPrimitiveCertifiedMeasuredSource
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveLiteralProjection
open GeneralMultibrot.ActualPrimitiveWalkBaseAssembly GeneralMultibrot.ActualPrimitiveWalkBaseData
open GeneralMultibrot.ActualPrimitiveFullBaseAssembly GeneralMultibrot.ActualPrimitiveProperLiftClasses
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.ActualPrimitiveGapFlowLength
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
namespace GeneralMultibrot.ActualPrimitivePreparedSource
set_option maxHeartbeats 4000000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c)^[N₀]

/-- Keep the genuine ambient region literally equal to the common
physical set, not only propositionally equal after an erased choice. -/
structure FixedOuter (M:Marked d p c)(U:Set ℂ):Prop where
  openU:IsOpen U
  bounded:IsBounded U
  connected:IsConnected U
  full:IsPreconnected Uᶜ
  inside:∀i,M.B i⊆U

def FixedOuter.outer {M:Marked d p c}{U:Set ℂ}(Q:FixedOuter M U):Outer M:=
  ⟨U,Q.openU,Q.bounded,Q.connected,Q.full,Q.inside⟩

variable (hd:2≤d){U:Set ℂ}{K:Fin p→Set ℂ}(C:PhysicalHoles U K)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable {w Wout Cerr:ℝ}(A:Arcs p 1 w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))

/-- All actual choices that enter the source proof are retained.
The fine physical source atlas always excludes the entire finite
preimage of the actual critical-value set, for later regular lifting. -/
structure Prepared where
  M:Marked d p c
  O:FixedOuter M U
  green:U={z:ℂ|greenPotential d c z<1}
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
  e:Fin q₀≃M.level N₀
  Cs:PhysicalHoles (F₀ ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)
  Ps:Option (Fin q₀)→ℂ→ℂ
  hs:Option (Fin q₀)→ℝ
  Hs:Sys (physicalDomain (F₀ ⁻¹' U) (fun i:Fin q₀=>closure (e i).val))
    (physicalF (F₀ ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)) Ps hs
  Ls:LowSystem Hs
  Es:EndExhaustion (U:=F₀ ⁻¹' U) (K:=fun i:Fin q₀=>closure (e i).val) Ps hs
  he:physicalDomain (F₀ ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)=physicalSource (d:=d) (c:=c) (n:=(τ*p)) (trimmed H L r)
  W:CertifiedMeasuredData O.outer hd H D e (F₀ ⁻¹' criticalValueSet d c N₀)
  src:∀s α,literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain s=some α→A.asrc α=ov (sourceOf Hs Ls e s)
  tgt:∀s α,literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain s=some α→∃Y,targetOf Hs Ls e s=some Y∧ov Y=A.atgt α
  card:∀Y α,{s|sourceOf Hs Ls e s=Y∧literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain s=some α}.encard≤(M.actualTower hd).deg d N₀ Y
  mass:A.horiz-1≤W.data.μ.real univ
  width:∀i,w/(d:ℝ)≤A.lw i
  end_metric:∀(Y:M.level N₀)(J:Finset A.Arc),(∀α∈J,A.asrc α=ov Y)→
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal ((M.actualTower hd).deg d N₀ Y*(A.lw (ov Y)-(∑α∈J,A.X α)+2*#J+2))∧
    ∀ℓ:W.data.Leaf,∀j:Fin ((W.data.W ℓ).n),e ((W.data.W ℓ).src j)=Y→
      (∀α∈J,literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain
        (actualSeg Hs Ls Es e (primaryIndex (τ:=τ) hd e W.data.start) W.data.g W.data.W ℓ j)≠some α)→
      1≤normalizedLen (hd:=hd) (e:=e) (start:=W.data.start) (g:=W.data.g) (W:=W.data.W) ρ ℓ j
  selected_metric:∀s α,literalProj hd H L r (E:=E) e Hs Ls he A b hneq C.openDomain s=some α→
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (A.X α+3)∧
    ∀ℓ:W.data.Leaf,∀j:Fin ((W.data.W ℓ).n),actualSeg Hs Ls Es e (primaryIndex (τ:=τ) hd e W.data.start) W.data.g W.data.W ℓ j=s→
      1≤normalizedLen (hd:=hd) (e:=e) (start:=W.data.start) (g:=W.data.g) (W:=W.data.W) ρ ℓ j
  target_metric:∀α,∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (A.X α+3)∧
      ∀β:J→trimmed H L r,AdmissibleTarget H L r (E:=E) (b α) β→∀f v:ℝ→ℂ,(∀t:J,f t=(β t:ℂ))→
        (∀u∈Ioo (0:ℝ) 1,HasDerivAt f (v u) u)→1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ

variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)
namespace Prepared

def projection : Seg Q.Hs Q.Ls→Option A.Arc:=
  literalProj hd H Q.L Q.r (E:=Q.E) Q.e Q.Hs Q.Ls Q.he A b hneq C.openDomain

/-- Literal physical retained leaf geometry, preserving the true
CertifiedMeasuredData leaf type and all exact source proper classes. -/
def geometry : ActualLeafGeometry (τ:=τ) (M:=Q.M) hd A:=by
  let W:=Q.W.data
  letI:MeasurableSpace W.Leaf:=W.mLeaf
  letI:IsFiniteMeasure W.μ:=W.finμ
  exact actual_walk_leaf_geometry hd A Q.Hs Q.Ls Q.Es Q.e W.μ W.noatom W.start W.g W.W Q.projection
    Q.src Q.tgt Q.card W.smooth W.flow W.pos W.vel Q.end_metric

def base {D₀:ℕ}(hD:d^τ≤D₀):Base p τ D₀ 1 w Wout Cerr:=actual_full_base Q.O.outer hd A hD Q.geometry

/-- This Base is genuinely derived from the same atlas, and its
primitive leaf extra uses the checked actual physical densities. -/
theorem actual_extra {D₀:ℕ}(hD:d^τ≤D₀):Nonempty (PrimitiveLeafExtra d (base hd C H D A b hneq Q hD)):=by
  let W:=Q.W.data
  letI:MeasurableSpace W.Leaf:=W.mLeaf
  letI:IsFiniteMeasure W.μ:=W.finμ
  refine ⟨⟨?_,Q.mass,?_,?_⟩⟩
  · intro i
    change w/((d:ℝ)*1)≤A.lw i
    simpa using Q.width i
  · intro ℓ Y hY
    obtain ⟨i,hi⟩:=actual_terminal Q.Hs Q.Ls Q.Es Q.e (primaryIndex (τ:=τ) hd Q.e W.start) W.g W.W ℓ Y hY
    exact ⟨i,hi.symm⟩
  · intro s α hSel
    obtain ⟨ρ,hρ,hArea,hTest⟩:=Q.selected_metric s α hSel
    refine ⟨ρ,hρ,(lintegral_mono' Measure.restrict_le_self le_rfl).trans hArea,?_⟩
    intro ℓ j hj hEq
    exact actual_normalized_walk_len (hd:=hd) (e:=Q.e) (μ:=W.μ) (start:=W.start) (g:=W.g) (W:=W.W) (hSmooth:=W.smooth)
      (F:=W.flow) (hFpos:=W.pos) (hFvel:=W.vel) ℓ ⟨j,hj⟩ ρ hρ (hTest ℓ ⟨j,hj⟩ hEq)
end Prepared
end GeneralMultibrot.ActualPrimitivePreparedSource
end

section
/- Exact source draft ActualPrimitivePreparedSetup.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped ENNReal Classical Finset
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveOriginalCoreComponents
open GeneralMultibrot.ActualPrimitiveRefiningAllContours GeneralMultibrot.ActualPrimitiveOriginalEndModelAssembly
open GeneralMultibrot.ActualPrimitiveOriginalEndModels GeneralMultibrot.ActualPrimitiveUniformFineSetup
open GeneralMultibrot.ActualPrimitiveThinSourceHoles GeneralMultibrot.ActualPrimitiveClosedSourceArch
open GeneralMultibrot.ActualPrimitiveEndCompactness GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses GeneralMultibrot.ActualPrimitiveSourceContours
open GeneralMultibrot.ActualPrimitiveMeasuredWalkProvider GeneralMultibrot.ActualPrimitiveMeasuredMetrics
open GeneralMultibrot.ActualPrimitiveLiteralProjection GeneralMultibrot.ActualPrimitiveWalkBaseAssembly
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitiveFullBaseAssembly
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveGapFlowLength GeneralMultibrot.PrimitiveActualBaseMonodromy
open GeneralMultibrot.ActualPrimitiveProperLiftClasses GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveAllEndTests GeneralMultibrot.ActualPrimitiveMarkedGapLength
open GeneralMultibrot.ActualPrimitiveBaseSetup GeneralMultibrot.ActualPrimitivePreparedSource
open GeneralMultibrot.ActualPrimitiveCertifiedMeasuredSource GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
namespace GeneralMultibrot.ActualPrimitivePreparedSetup
set_option maxHeartbeats 6500000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c)^[N₀]

variable (hd:2≤d)(hp:2≤p)(hc:c∈multibrotSet d){U:Set ℂ}{K:Fin p→Set ℂ}
variable (hU:U={z:ℂ|greenPotential d c z<1})
variable (M:PolynomialPhaseNeighborhoods d p c U K)(C:PhysicalHoles U K)(hUb:IsBounded U)(hUs:IsSimplyConnected U)
variable (hConn:∀i,IsPreconnected (K i))(hFull:∀i,IsPreconnected (K i)ᶜ)(hNon:∀i,(K i).Nontrivial)
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys (physicalDomain U K) (physicalF U K) P h)
variable {φ θ:Fin p→ℂ→ℂ}(hExt:∀i,ExteriorPair (K i) (φ i) (θ i))
variable (hUEnd:∀i,UniversalEnd (physicalDomain U K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {m:ℕ}{a:Fin m→Arc P h}(D:MeasuredCanonicalFamily H a)
variable {w Wout Cerr:ℝ}(A:Arcs p 1 w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hWt:∀α,A.X α=(b α).wid-2)
    (hB:∀α,(b α).e=some (phase (A.asrc α)))(hB1:∀α,(b α).f=some (phase (A.atgt α)))
    (hLw:∀i,A.lw i=1/h (some (phase i)))(hWidth:∀i,w/(d:ℝ)≤A.lw i)
    (hMass:A.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j)

include M C hd hp hc hU hUb hUs hConn hFull hNon hExt hUEnd Ex hneq hWt hB hB1 hLw hWidth hMass in
/-- Actual diagram produces a durable prepared source geometry,
including the true Galois-ready certified measurable raw atlas and
uniform target densities. The Base is then its definition. -/
theorem actual_prepared_from_physical_diagram:
    Nonempty (Prepared (τ:=τ) (c:=c) hd C H D A b hneq):=by
  classical
  let y:Fin p→ℝ:=fun i=>h (some i)/4
  have hy(i:Fin p):0<y i∧y i<h (some i)/2:=by dsimp [y];constructor<;>linarith [H.pos (some i)]
  obtain ⟨Tm,Out,hOut,R,hTm,hCsub,hCdis⟩:=actual_refining_all_marked_contours M C hUb hUs hConn hFull hNon H hExt hUEnd y hy
  let Om:∀k,Outer (Tm k):=fun k=>outerFixed (Out k) U (hOut k)
  letI:Finite ((Tm 0).level N₀):=actual_level_finite (τ:=τ) (Om 0) hd
  letI:Fintype ((Tm 0).level N₀):=Fintype.ofFinite _
  have hOriginal:=actual_all_original_end_models (τ:=τ) R hd hc hp (Om 0) hU
    (fun i=>(hTm 0 i).2.1) (hCdis 0) (hCsub 0) (fun i=>(hTm 0 i).1) H C hUEnd
  let DM:∀Y:(Tm 0).level N₀,EndModel (F₀ ⁻¹' physicalDomain U K) (originalCore (M:=Tm) (τ:=τ) Y)
    (P (some (phase (ov Y)))) F₀ (h (some (phase (ov Y)))) (((Tm 0).actualTower hd).deg d N₀ Y):=fun Y=>(hOriginal Y).some
  obtain ⟨L,Lsmall,hL,l,r,ε,δ,hδ,hδH,hδE,hJ,hFar,hMid,η,hη,hη1,hηCost,O,hO,hSeeds,k,hk,hkSmall,hRef⟩:=
    actual_uniform_final_fine_setup (τ:=τ) R hd C H Ex A b hneq hWt hB hLw DM y (fun i=>(hy i).1)
  let z:Fin p→ℝ:=fun i=>y i/((k:ℝ)+1)
  have hz(i:Fin p):0<z i:=div_pos (hy i).1 (by positivity)
  have hzL(i:Fin p):z i<L.k (some i)/2:=(hkSmall i).trans_le (min_le_left _ _)
  have hzS(i:Fin p):z i<Lsmall.k (some i):=(hkSmall i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hzη(i:Fin p):z i<η*h (some i):=(hkSmall i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let r₀:Option (Fin p)→ℝ:=cut z
  have hr₀(i:Option (Fin p)):0≤r₀ i∧r₀ i<L.k i/2:=by cases i with|none=>exact ⟨le_rfl,half_pos (L.pos _)⟩|some i=>exact ⟨(hz i).le,hzL i⟩
  have hrSmall(i:Option (Fin p)):r₀ i<Lsmall.k i:=by cases i with|none=>exact Lsmall.pos _|some i=>exact hzS i
  have hCompact:∀C₀:Set ℂ,IsCompact C₀→C₀⊆physicalDomain U K→∀i,C₀ᶜ∈physicalF U K i:=
    fun _ hC hSub=>actual_compact_avoids_ends hC hSub
  obtain ⟨E,hE,hEi⟩:=actual_low_trim_homeomorph H L C.openDomain hCompact r₀ hr₀
  have hPhase(i:ZMod p):(Tm k).K i=K (phase i)∧(Tm k).B i=(Tm k).K i∪P (some (phase i)) '' S (z (phase i))∧
      frontier ((Tm k).B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(z (phase i):ℂ)*I)) '' Icc 0 1:=
    ⟨(hTm k i).1,(hTm k i).2.2.1,by simpa [z] using (hTm k i).2.2.2⟩
  have hV:trimmed H L r₀=U\⋃i:ZMod p,closure ((Tm k).B i):=actual_trimmed_target_eq H L (Tm k) z (fun i=>⟨hz i,hzL i⟩) hPhase
  have hFr(i:ZMod p):frontier ((Tm k).B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r₀ (some (phase i)):ℂ)*I)) '' Icc 0 1:=(hPhase i).2.2
  have hVreg:trimmed H L r₀⊆(criticalValueSet d c N₀)ᶜ:=by rw [hV];exact actual_thin_target_regular (τ:=τ) (Om k)
  have hCloseOld(i:ZMod p):closure ((Tm k).B i)⊆(Tm 0).B i:=by
    have hk':k-1+1=k:=by omega
    rw [←hk']
    exact (R.refine_closed (k-1) i).trans (B_antitone R i (Nat.zero_le _))
  have hLowOld(i:ZMod p):P (some (phase i)) '' S (L.k (some (phase i)))⊆(Tm 0).B i:=by
    have hB0:(Tm 0).B i=(Tm 0).K i∪P (some (phase i)) '' S (y (phase i)):=by simpa using (hTm 0 i).2.2.1
    rw [hB0]
    exact (image_mono (S_mono (hL _).le)).trans subset_union_right
  obtain ⟨q₀,e₀,⟨Cs⟩,hUbS,hUsS,hCS,hFS,hNS⟩:=actual_thin_source_physical_holes (τ:=τ) (Om k) hd hc hp hU
    (fun i=>(hTm k i).2.1) (hCdis k) (hCsub k)
  obtain ⟨Ps,hs,Hs,hConnS,Es,_,_⟩:=actual_physical_end_system Cs hUbS hUsS hCS hFS hNS
  obtain ⟨Ls,⟨Buf⟩,hXY⟩:=actual_primary_buffer_provider (τ:=τ) (O:=Om k) (hd:=hd) (K:=K) (e:=e₀) (Hₛ:=Hs) (Ex:=Es)
    (O':=Om 0) (Cₛ:=Cs) (hO:=hU) (hK:=fun i=>(hTm k i).1) (hOeq:=rfl) (hOldK:=R.cores k) (hOldB:=hCloseOld)
  let co:ZMod p→ℝ→ℂ:=fun i x=>P (some (phase i)) ((x:ℂ)+(r₀ (some (phase i)):ℂ)*I)
  have hCod(i:ZMod p)(x:ℝ):DifferentiableAt ℝ (co i) x:=by
    let q:ℝ→ℂ:=fun x=>(x:ℂ)+(r₀ (some (phase i)):ℂ)*I
    have hq:DifferentiableAt ℝ q x:=by unfold q;fun_prop
    have hHeight:r₀ (some (phase i))<h (some (phase i)):=(hzL _).trans ((half_lt_self (L.pos _)).trans_le ((L.half _).trans (half_le_self (H.pos _).le)))
    have hMem:q x∈S (h (some (phase i))):=by
      have hIm:(q x).im=r₀ (some (phase i)):=by simp [q]
      change 0<(q x).im∧(q x).im<h (some (phase i))
      rw [hIm]
      exact ⟨hz _,hHeight⟩
    exact (((H.af _).diff.differentiableAt ((isOpen_S _).mem_nhds hMem)).restrictScalars ℝ).comp x hq
  have hCom(i:ZMod p)(x:ℝ):co i x∈frontier ((Tm k).B i):=by
    rw [hFr]
    let j:ℤ:=⌊x⌋
    have hj:x-(j:ℝ)∈Icc (0:ℝ) 1:=⟨sub_nonneg.2 (Int.floor_le _),(Int.fract_lt_one _).le⟩
    refine ⟨x-(j:ℝ),hj,?_⟩
    let u:ℂ:=((x-(j:ℝ):ℝ):ℂ)+(r₀ (some (phase i)):ℂ)*I
    have hS:u∈S (h (some (phase i))):=by
      have hu:u.im=r₀ (some (phase i)):=by simp [u]
      change 0<u.im∧u.im<h (some (phase i))
      rw [hu]
      exact ⟨hz _,(hzL _).trans ((half_lt_self (L.pos _)).trans_le ((L.half _).trans (half_le_self (H.pos _).le)))⟩
    have he:((x-(j:ℝ):ℝ):ℂ)+(r₀ (some (phase i)):ℂ)*I+(j:ℂ)=(x:ℂ)+(r₀ (some (phase i)):ℂ)*I:=by push_cast;ring
    change P (some (phase i)) u=P (some (phase i)) ((x:ℂ)+(r₀ (some (phase i)):ℂ)*I)
    exact ((H.af _).per hS j).symm.trans (congrArg (P (some (phase i))) he)
  obtain ⟨nQ,Q,hQd,hQsrc,hQout⟩:=actual_source_frontiers_finite_contours (τ:=τ) (Om k) hd hc hU
    (hCdis k) co hCod hCom (fun i=>(hFr i).symm)
  obtain ⟨CW⟩:=actual_certified_measured_walk_data (τ:=τ) (O:=Om k) (hd:=hd) (H:=H) (L:=L) (C:=C) (D:=D) (e:=e₀) (Hₛ:=Hs) (Ex:=Es) (Lₛ:=Ls)
    (hc:=hc) (hO:=hU) (hJ:=fun i=>(hTm k i).2.1) (hClosed:=hCdis k) (hSub:=hCsub k) (hK:=fun i=>(hTm k i).1)
    (hKconn:=hConn) (hKfull:=hFull) (hKnon:=hNon) (Q:=Q) (hQd:=hQd) (hQsrc:=hQsrc) (hQout:=hQout) Buf (actual_all_branch_preimages_finite hd c N₀) hXY
  let W:=CW.data
  have he:physicalDomain (F₀ ⁻¹' U) (fun i:Fin q₀=>closure (e₀ i).val)=physicalSource (d:=d) (c:=c) (n:=N₀) (trimmed H L r₀):=by
    calc
      _ = F₀ ⁻¹' (U\⋃i:ZMod p,closure ((Tm k).B i)):=actual_thin_source_preimage (τ:=τ) (Om k) hd e₀
      _ = _:=congrArg (fun X:Set ℂ=>F₀ ⁻¹' X) hV.symm
  let Pr:=literalProj hd H L r₀ (E:=E) e₀ Hs Ls he A b hneq C.openDomain
  have hMarks:=actual_literal_projection_marks hd H L Ex r₀ hr₀ hz hEi hV hFr e₀ Hs Ls he A b hneq C.openDomain hB hB1
  have hCard:=actual_literal_projection_card hd H L Ex r₀ hr₀ hz hEi hV hFr e₀ Hs Ls he A b hneq C.openDomain
    hCloseOld (fun i=>by rw [(hTm k i).1];exact hNon _) hVreg (fun C' hC' i=>hCompact _ (hC'.image continuous_subtype_val) (by rintro _ ⟨x,_,rfl⟩;exact x.property) i) hLowOld hE
  have hSelMetric:=actual_measured_selected_metric (τ:=τ) (O₀:=Om k) (hd:=hd) (C:=C) (H:=H) (L:=L) (Ex:=Ex)
    (r₀:=r₀) (hr₀:=hr₀) (hrPos:=hz) (E:=E) (hE:=hE) (hEi:=hEi) (hV:=hV) (hFr:=hFr) (e₀:=e₀)
    (Hs:=Hs) (Ls:=Ls) (Es:=Es) (he:=he) (A:=A) (b:=b) (hneq:=hneq) (hY:=C.openDomain) (hWt:=hWt)
    (hB1:=hB1) (hCompact:=hCompact) (η:=η) (hη1:=hη1) (hηCost:=hηCost) (hηr:=hzη) (D:=D) (W:=W) (DM:=DM)
    (O:=O) (hO:=fun Y=>(hO Y).1) (ε:=ε) (hSeeds:=hSeeds) (hRef:=hRef)
  have hEndMetric:=actual_measured_end_metric (τ:=τ) (O₀:=Om k) (hd:=hd) (C:=C) (H:=H) (L:=L) (Lsmall:=Lsmall) (Ex:=Ex)
    (r₀:=r₀) (hr₀:=hr₀) (hrSmall:=hrSmall) (hrZero:=rfl) (hrPos:=hz) (E:=E) (hEi:=hEi) (hFr:=hFr)
    (e₀:=e₀) (Hs:=Hs) (Ls:=Ls) (Es:=Es) (he:=he) (A:=A) (b:=b) (hneq:=hneq) (hY:=C.openDomain)
    (hB:=hB) (hVreg:=hVreg) (hCompact:=hCompact) (D:=D) (W:=W) (DM:=DM) (O:=O) (hO:=fun Y=>(hO Y).1)
    (l:=l) (r:=r) (ε:=ε) (δ:=δ) (hδ:=hδ) (hδH:=hδH) (hδE:=hδE) (hJ:=hJ) (hFar:=hFar) (hMiddle:=hMid)
    (hSeeds:=hSeeds) (hRef:=hRef)
  letI:MeasurableSpace W.Leaf:=W.mLeaf
  letI:IsFiniteMeasure W.μ:=W.finμ
  have hMass':A.horiz-1≤W.μ.real univ:=by rw [hMass,←W.mass];linarith
  have hTarget:∀α,∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (A.X α+3)∧
      ∀β:J→trimmed H L r₀,AdmissibleTarget H L r₀ (E:=E) (b α) β→∀f v:ℝ→ℂ,(∀t:J,f t=(β t:ℂ))→
        (∀u∈Ioo (0:ℝ) 1,HasDerivAt f (v u) u)→1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ:=by
    intro α
    obtain ⟨Rα⟩:=exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap (b α)
    obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_uniform_target_class_metric H L C Ex r₀ hr₀ C.openDomain hCompact hE hEi (b α) Rα η
      (by rw [hB];exact hzη _) (by rw [hB1];exact hzη _) hη1 (hηCost α)
    have heq:A.X α+3=(b α).wid+1:=by rw [hWt];ring
    exact ⟨ρ,hρ,heq.symm ▸ hArea,hTest⟩
  let Oproof:FixedOuter (Tm k) U:=⟨(Om k).Uopen,(Om k).Ubounded,(Om k).Uconn,(Om k).Ufull,(Om k).inside⟩
  refine ⟨{
    M := Tm k
    O := Oproof
    green := hU
    fineJordan := fun i=>(hTm k i).2.1
    fineDisj := hCdis k
    fineSub := hCsub k
    fineCore := fun i=>(hTm k i).1
    L := L
    r := r₀
    hr := hr₀
    hrPos := hz
    hrZero := rfl
    E := E
    hV := hV
    hFr := hFr
    q₀ := q₀
    e := e₀
    Cs := Cs
    Ps := Ps
    hs := hs
    Hs := Hs
    Ls := Ls
    Es := Es
    he := he
    W := CW
    src := fun s α hSel=>(hMarks s α hSel).1
    tgt := fun s α hSel=>(hMarks s α hSel).2
    card := hCard
    mass := hMass'
    width := hWidth
    end_metric := hEndMetric
    selected_metric := hSelMetric
    target_metric := hTarget }⟩

end GeneralMultibrot.ActualPrimitivePreparedSetup
end
