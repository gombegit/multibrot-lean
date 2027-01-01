/-
SPDX-License-Identifier: Apache-2.0
Additive same actual primitive physical diagram, with the canonical
measured family re-chosen once by explicit joint boundary limits.
Its intrinsic transverse X and all support/card/incidence/deficit
data are unchanged. The actual positive oriented arc carrier and
joint end limits are retained BEFORE any fine contour refinement.
Source-only under disk guard.
-/
module
public import GeneralMultibrot.ActualPrimitiveDiagramSetupChain
public import GeneralMultibrot.ActualPrimitivePrimaryBandPreselection
public import GeneralMultibrot.PrimitiveActualCompleteArcsPositive
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open scoped Classical BigOperators
open GeneralMultibrot GeneralMultibrot.PrimitiveActualCycleDiagram
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveCommonHoleCharts GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitivePhysicalLocalDegreeWidth GeneralMultibrot.PrimitivePeripheralWidth
open GeneralMultibrot.PrimitiveCanonicalFullDiagram GeneralMultibrot.PrimitiveCanonicalLeafRealization
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalExteriorRank
open GeneralMultibrot.PrimitiveFullPuncturedPreimage GeneralMultibrot.PrimitiveActualCompleteArcsDistinct
open GeneralMultibrot.ActualPrimitivePhysicalDiagram
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.ActualPrimitiveOuterWidth
open GeneralMultibrot.ActualPrimitiveCycleNeighborhoods GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitivePrimaryBandPreselection
open GeneralMultibrot.ActualPrimitiveCanonicalQuadJointEnds
open GeneralMultibrot.PrimitiveActualCompleteArcsPositive
namespace GeneralMultibrot.ActualPrimitivePhysicalDiagramJointPositive
set_option maxHeartbeats 4500000

variable {d p:ℕ}[NeZero p]{c:ℂ}

theorem actual_primitive_physical_diagram_joint_positive (hd:2≤d)(hp:2≤p)(hc:c∈multibrotSet d)
    (R:MarkedReturnData d p c)
    (hDis:∀i j:Fin p,i≠j→Disjoint ((criticalIter d c)^[i.val] ''littleFill R.L)
      ((criticalIter d c)^[j.val] ''littleFill R.L)):
    let O:={z:ℂ|greenPotential d c z<1}
    let K:=fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L
    ∃ M:PolynomialPhaseNeighborhoods d p c O K,∃ L:PhysicalHoles O K,
    ∃(P:Option (Fin p)→ℂ→ℂ)(h:Option (Fin p)→ℝ)
      (H:Sys (physicalDomain O K) (physicalF O K) P h)
      (φ θ:Fin p→ℂ→ℂ)(m:ℕ)(a:Fin m→Arc P h)(D:MeasuredCanonicalFamily H a)
      (A:Arcs p 1 (1/h (some (phase 0))) (1/h none) 53)
      (b:A.Arc→Arc P h)(idx:A.Arc→Fin m)(forward:A.Arc→Bool),
      IsBounded O∧IsSimplyConnected O∧(∀i,IsPreconnected (K i))∧(∀i,IsPreconnected (K i)ᶜ)∧(∀i,(K i).Nontrivial)∧
      (∀i,ExteriorPair (K i) (φ i) (θ i))∧
      (∀i,UniversalEnd (physicalDomain O K) (𝓝ˢ (K i)) (θ i) (P (some i)) (h (some i)))∧
      EndExhaustion (U:=O) (K:=K) P h∧(1/h none≤4*Real.pi)∧
      (∀ i,(1/h (some (phase 0)))/(d:ℝ)≤A.lw i) ∧
      (∀ α,b α=if forward α then a (idx α) else (a (idx α)).rev H.pos) ∧
      (∀ α,idx (A.rev α)=idx α ∧ forward (A.rev α)= !(forward α)) ∧
      (∀ α,A.X α=D.X (idx α) ∧ A.X α=(b α).wid-2) ∧
      (∀ α,0<D.X (idx α)∧0<A.X α) ∧
      (∀j,JointEnds (h (a j).e) (D.R j).lo (D.R j).hi (D.R j).W (D.R j).Φ)∧
      (∀i j,i≠j→¬(a i).Rel H.pos (a j)) ∧
      (∀ α,(b α).e=some (phase (A.asrc α))) ∧
      (∀ α,(b α).f=some (phase (A.atgt α))) ∧
      (∀ i,A.lw i=1/h (some (phase i))) ∧
      (∀ c : Arc P h,c.e≠none→c.f≠none→2<c.wid→∃ α,c.Eqv (b α) ∧ A.X α=c.wid-2)∧
      (∀α β,α≠β→¬(b α).Eqv (b β))∧
      A.horiz=∑j,if (a j).e=none∨(a j).f=none then 0 else D.X j:=by
  let O:={z:ℂ|greenPotential d c z<1}
  let K:=fun i:Fin p=>(criticalIter d c)^[i.val] ''littleFill R.L
  obtain ⟨⟨M⟩,L,hOb,hOs,hC,hF,hN⟩:=actual_primitive_cycle_neighborhoods hd hp hc R.L R.component
    R.connected R.bounded R.full R.skip R.zero hDis
  obtain ⟨P,h,H,_,φ,θ,_,m,a,D₀,Ex,E,_,V,hsc,hcard₀,hneq,hcomplete₀,hinc₀,herr₀⟩:=
    actual_cycle_complete_with_ends M hd L hOb hOs hC hF hN
  obtain ⟨D,hD,hJoint⟩:=actual_joint_family_replacement H D₀ hneq
  have hcard:Fintype.card {i:Fin m//0<D.X i}+3≤3*p:=by simpa only[hD] using hcard₀
  have hcomplete:∀ b:Arc P h,2<b.wid→∃i,b.Rel H.pos (a i)∧0<D.X i:=by simpa only[hD] using hcomplete₀
  have hinc:∀e,∑k,incid a k e*D.X k≤1/h e:=by simpa only[hD] using hinc₀
  have herr:∑e,(1/h e-∑k,incid a k e*D.X k)≤53*p:=by simpa only[hD] using herr₀
  have hKfill(i:Fin p):K i⊆filledJuliaSet d c:=by
    rintro z ⟨w,hw,rfl⟩
    exact littleCycle_subset_filled (by omega) R.L (mem_littleCycle.2 ⟨i.val,i.isLt,w,hw,rfl⟩)
  have hOnto:∀t:ℝ,0<t→∃Z∈outerF O,Z∩physicalDomain O K⊆P none ''S (min t (h none)):=by
    intro t ht
    obtain ⟨C,hCO,hCc,hCsub⟩:=Ex.outer (min t (h none)) (lt_min ht (H.pos none))
    exact ⟨Cᶜ,⟨C,hCO,hCc,subset_rfl⟩,fun z hz=>hCsub ⟨hz.2,hz.1⟩⟩
  have hOut:=actual_primitive_outer_height hd hc hKfill (H.af none) hOnto
  have hOutW:1/h none≤4*Real.pi:=by
    have hm:0<1/(4*Real.pi):=by positivity
    have he:=one_div_le_one_div_of_le hm hOut
    simpa using he
  have hW:0<1/h (some (phase 0)):=one_div_pos.mpr (H.pos _)
  have hSc:∀i,1/h (some i)≤1*(1/h (some (phase 0))):=fun i=>by simpa only [one_mul] using (hsc i).2
  obtain ⟨A,b,idx,forward,hrep,hrev,hwt,hpos,hsrc,htgt,hlw,hall,hDistinct,hMass⟩:=actual_complete_arcs_with_positive_and_distinctness H a D hW
    (show (1:ℝ)≤1 by norm_num) (show (1:ℝ)≤1.05 by norm_num) hSc hcard hneq hcomplete hinc herr
  refine ⟨M,L,P,h,H,φ,θ,m,a,D,A,b,idx,forward,hOb,hOs,hC,hF,hN,E,V,Ex,hOutW,?_,hrep,hrev,hwt,hpos,hJoint,hneq,hsrc,htgt,hlw,hall,hDistinct,hMass⟩
  intro i
  rw [hlw i]
  exact (hsc (phase i)).1

end GeneralMultibrot.ActualPrimitivePhysicalDiagramJointPositive
